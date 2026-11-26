use std::ops::{AddAssign, Mul, MulAssign, SubAssign};

use rand::SeedableRng;
use smallvec::smallvec;
use subtle::{Choice, ConditionallySelectable, ConstantTimeEq};
use vectoreyes::U64x2;

use crate::{ring::{FiniteRing, IsSubRingOf}, serialization::CanonicalSerialize, AesRng, Block};

use super::{convolve::Convolve, polynomial::Polynomial, FiniteField, IsSubFieldOf, F2};

/// Binary field element of size 384 bits, reduced modulo X^384 + X^12 + X^3 + X^2 + 1.
#[derive(Debug, Clone, Copy, Hash, Eq)]
pub struct F384b {
    /// Coefficients in little-endian order: bit `j` of `limbs[i]` is the coefficient of
    /// X^(128*i + j).
    pub limbs: [u128; 3],
}

/// Exponents of the reduction polynomial below X^384.
const TAIL: [u32; 3] = [2, 3, 12];

impl ConstantTimeEq for F384b {
    fn ct_eq(&self, other: &Self) -> Choice {
        self.limbs[0].ct_eq(&other.limbs[0])
            & self.limbs[1].ct_eq(&other.limbs[1])
            & self.limbs[2].ct_eq(&other.limbs[2])
    }
}

impl ConditionallySelectable for F384b {
    fn conditional_select(a: &Self, b: &Self, choice: Choice) -> Self {
        let mut limbs = [0u128; 3];
        for i in 0..3 {
            limbs[i] = u128::conditional_select(&a.limbs[i], &b.limbs[i], choice);
        }
        F384b { limbs }
    }
}

impl<'a> AddAssign<&'a F384b> for F384b {
    fn add_assign(&mut self, other: &'a F384b) {
        for i in 0..3 {
            self.limbs[i] ^= other.limbs[i];
        }
    }
}

impl<'a> SubAssign<&'a F384b> for F384b {
    fn sub_assign(&mut self, other: &'a F384b) {
        // In characteristic 2, subtraction is the same as addition.
        *self += other;
    }
}

/// Multiplies `h` (at most 384 bits) by X^12 + X^3 + X^2 + 1, returning up to 396 bits.
fn mul_by_tail(h: [u128; 3]) -> [u128; 4] {
    let mut out = [h[0], h[1], h[2], 0];
    for k in TAIL {
        out[0] ^= h[0] << k;
        out[1] ^= h[1] << k | h[0] >> (128 - k);
        out[2] ^= h[2] << k | h[1] >> (128 - k);
        out[3] ^= h[2] >> (128 - k);
    }
    out
}

/// Reduces a product of up to 768 bits, given as six little-endian limbs.
fn reduce(c: [u128; 6]) -> F384b {
    // X^384 = X^12 + X^3 + X^2 + 1, so fold the top three limbs onto the bottom three.
    let folded = mul_by_tail([c[3], c[4], c[5]]);
    let mut limbs = [c[0] ^ folded[0], c[1] ^ folded[1], c[2] ^ folded[2]];
    // The fold overflows by at most 12 bits; fold those once more (they land in limbs[0]).
    let overflow = mul_by_tail([folded[3], 0, 0]);
    limbs[0] ^= overflow[0];
    F384b { limbs }
}

/// Carryless product of two 128-bit polynomials as (low, high) 128-bit halves.
#[inline]
fn clmul128(a: u128, b: u128) -> (u128, u128) {
    let a: U64x2 = bytemuck::cast(a);
    let b: U64x2 = bytemuck::cast(b);
    let ll: u128 = bytemuck::cast(a.carryless_mul::<false, false>(b));
    let hl: u128 = bytemuck::cast(a.carryless_mul::<true, false>(b));
    let lh: u128 = bytemuck::cast(a.carryless_mul::<false, true>(b));
    let hh: u128 = bytemuck::cast(a.carryless_mul::<true, true>(b));
    let mid = hl ^ lh;
    (ll ^ (mid << 64), hh ^ (mid >> 64))
}

/// Moves bit `i` of `x` to bit `2*i`; see `spread64_to_128` in `f256b.rs`.
const fn spread64_to_128(x: u64) -> u128 {
    const fn mask(shift: u32) -> u128 {
        let mut m = (1u128 << shift) - 1;
        let mut width = 2 * shift;
        while width < 128 {
            m |= m << width;
            width *= 2;
        }
        m
    }
    let mut v = x as u128;
    v = (v | (v << 32)) & mask(32);
    v = (v | (v << 16)) & mask(16);
    v = (v | (v << 8)) & mask(8);
    v = (v | (v << 4)) & mask(4);
    v = (v | (v << 2)) & mask(2);
    v = (v | (v << 1)) & mask(1);
    v
}

impl F384b {
    /// Multiplies by X, i.e. shifts left by one bit and reduces.
    pub fn shift_left_once(&mut self) {
        let carry = self.limbs[2] >> 127;
        self.limbs[2] = self.limbs[2] << 1 | self.limbs[1] >> 127;
        self.limbs[1] = self.limbs[1] << 1 | self.limbs[0] >> 127;
        self.limbs[0] <<= 1;
        if carry == 1 {
            for k in TAIL {
                self.limbs[0] ^= 1 << k;
            }
            self.limbs[0] ^= 1;
        }
    }

    /// Returns `self * X^pow` for `pow < 384`.
    pub fn pow_mul(&self, pow: usize) -> F384b {
        assert!(pow < 384);
        let (words, bits) = (pow / 128, (pow % 128) as u32);
        let mut c = [0u128; 6];
        for i in 0..3 {
            c[i + words] ^= self.limbs[i] << bits;
            if bits > 0 {
                c[i + words + 1] ^= self.limbs[i] >> (128 - bits);
            }
        }
        reduce(c)
    }

    /// Squares the element. In characteristic 2 this spreads the coefficients apart,
    /// which is much cheaper than a full multiplication.
    pub fn square(&self) -> F384b {
        let mut c = [0u128; 6];
        for i in 0..3 {
            c[2 * i] = spread64_to_128(self.limbs[i] as u64);
            c[2 * i + 1] = spread64_to_128((self.limbs[i] >> 64) as u64);
        }
        reduce(c)
    }
}

impl<'a> MulAssign<&'a F384b> for F384b {
    fn mul_assign(&mut self, rhs: &'a F384b) {
        let mut c = [0u128; 6];
        for i in 0..3 {
            for j in 0..3 {
                let (lo, hi) = clmul128(self.limbs[i], rhs.limbs[j]);
                c[i + j] ^= lo;
                c[i + j + 1] ^= hi;
            }
        }
        *self = reduce(c);
    }
}

impl FiniteRing for F384b {
    fn from_uniform_bytes(x: &[u8; 16]) -> Self {
        let mut rng = AesRng::from_seed(Block::from(*x));
        Self::random(&mut rng)
    }

    fn random<R: rand::Rng + ?Sized>(rng: &mut R) -> Self {
        let mut bytes = [0u8; 48];
        rng.fill_bytes(&mut bytes);
        let mut limbs = [0u128; 3];
        for i in 0..3 {
            limbs[i] = u128::from_le_bytes(bytes[16 * i..16 * (i + 1)].try_into().unwrap());
        }
        F384b { limbs }
    }

    const ZERO: Self = F384b { limbs: [0, 0, 0] };
    const ONE: Self = F384b { limbs: [1, 0, 0] };
}

impl Convolve for F384b {}

impl CanonicalSerialize for F384b {
    type Serializer = crate::serialization::ByteElementSerializer<Self>;
    type Deserializer = crate::serialization::ByteElementDeserializer<Self>;
    type ByteReprLen = generic_array::typenum::U48;
    type FromBytesError = crate::serialization::BytesDeserializationCannotFail;

    fn from_bytes(
        bytes: &generic_array::GenericArray<u8, Self::ByteReprLen>,
    ) -> Result<Self, Self::FromBytesError> {
        let mut limbs = [0u128; 3];
        for i in 0..3 {
            limbs[i] = u128::from_le_bytes(bytes[16 * i..16 * (i + 1)].try_into().unwrap());
        }
        Ok(F384b { limbs })
    }

    fn to_bytes(&self) -> generic_array::GenericArray<u8, Self::ByteReprLen> {
        let mut bytes = generic_array::GenericArray::<u8, Self::ByteReprLen>::default();
        for i in 0..3 {
            bytes[16 * i..16 * (i + 1)].copy_from_slice(&self.limbs[i].to_le_bytes());
        }
        bytes
    }
}

impl FiniteField for F384b {
    type PrimeField = F2;

    fn polynomial_modulus() -> Polynomial<Self::PrimeField> {
        // `coefficients[i]` is the coefficient of X^(i+1).
        let mut coefficients = smallvec![F2::ZERO; 384];
        coefficients[384 - 1] = F2::ONE;
        for k in TAIL {
            coefficients[k as usize - 1] = F2::ONE;
        }
        Polynomial { constant: F2::ONE, coefficients }
    }

    const GENERATOR: Self = F384b { limbs: [2, 0, 0] };

    type NumberOfBitsInBitDecomposition = generic_array::typenum::U384;

    fn bit_decomposition(
        &self,
    ) -> generic_array::GenericArray<bool, Self::NumberOfBitsInBitDecomposition> {
        let mut out = generic_array::GenericArray::default();
        for i in 0..384 {
            out[i] = (self.limbs[i / 128] >> (i % 128)) & 1 == 1;
        }
        out
    }

    fn inverse(&self) -> Self {
        // a^(-1) = a^(2^384 - 2) = (a^(2^383 - 1))^2. With x_k = a^(2^k - 1),
        //   x_{2k}   = x_k^(2^k) * x_k   (k squarings, 1 multiplication)
        //   x_{k+1}  = x_k^2 * a         (1 squaring, 1 multiplication)
        // walk the bits of 383 = 0b1_0111_1111 from the top: 383 squarings, 15 multiplications.
        assert!(*self != F384b::ZERO, "inverse of zero");
        let a = *self;
        let mut x = a;
        let mut k = 1u32;
        for bit in (0..8).rev() {
            let mut y = x;
            for _ in 0..k {
                y = y.square();
            }
            x = y * x;
            k *= 2;
            if (383 >> bit) & 1 == 1 {
                x = x.square() * a;
                k += 1;
            }
        }
        debug_assert_eq!(k, 383);
        x.square()
    }
}

impl Mul<F384b> for F2 {
    type Output = F384b;

    fn mul(self, rhs: F384b) -> Self::Output {
        F384b::conditional_select(&F384b::ZERO, &rhs, self.ct_eq(&F2::ONE))
    }
}

impl From<F2> for F384b {
    fn from(value: F2) -> Self {
        F384b::conditional_select(&F384b::ZERO, &F384b::ONE, value.ct_eq(&F2::ONE))
    }
}

impl IsSubRingOf<F384b> for F2 {}
impl IsSubFieldOf<F384b> for F2 {
    type DegreeModulo = generic_array::typenum::U384;

    fn decompose_superfield(
        fe: &F384b,
    ) -> generic_array::GenericArray<Self, Self::DegreeModulo> {
        let mut components = generic_array::GenericArray::<Self, Self::DegreeModulo>::default();
        for i in 0..384 {
            components[i] = if (fe.limbs[i / 128] >> (i % 128)) & 1 == 1 { F2::ONE } else { F2::ZERO };
        }
        components
    }

    fn form_superfield(components: &generic_array::GenericArray<Self, Self::DegreeModulo>) -> F384b {
        let mut limbs = [0u128; 3];
        for i in 0..384 {
            if components[i] == F2::ONE {
                limbs[i / 128] |= 1 << (i % 128);
            }
        }
        F384b { limbs }
    }
}
field_ops!(F384b);

#[cfg(test)]
mod tests {
    use super::F384b;
    use crate::field::FiniteField;
    use crate::ring::FiniteRing;
    use rand::SeedableRng;

    /// (a, b, a * b, a^-1), computed with Sage in GF(2)[X]/(X^384 + X^12 + X^3 + X^2 + 1).
    const SAGE_VECTORS: [[[u128; 3]; 4]; 3] = [
        [[0xfc6b26c72cfc4c60ed90f477d1a1ae62, 0xda64ca4581dd63173096aef22ac5c820, 0xde43e35f858b9547c432e8a0a7e0f40e], [0xe4a243c14ad13f7da2277f26c50ba248, 0x7c4adacc7f049ca798bb3ec6d147f8ff, 0x4f6aa48793e23c4686a02e086f8bc192], [0x88f825dc4101f8f2e2a94a075c61a443, 0x98e2836ba9d09f0bf05af88ac4c50a80, 0xc8b6d1b589f8f43f3323eb8f3aadd210], [0x36596594c1199d9a5aa0e1d3c994c21f, 0x32fb308613e9bf51489f2f7ef1263367, 0x913e907798b7a6ab09d73a234a772e34]],
        [[0x1b2a1a886c61d8e23df0b3c9bdc8fd24, 0x411c7dfac79b412081928a3decc25b2f, 0x39cfbda8f818461105bc1d98d102a31b], [0xc1bb38a430a33df6a2ac2a037a2c16ba, 0x3b6c92471df68501e16b946bcc4df47e, 0x162bea17f335b9237c0ad9cd5c5ad982], [0x961583237f1d04648f42b3983ad96b22, 0xfa7ed3e70918a3bda1e2fcfaf5c735d9, 0x8ce6db74772282679424f384eadd02bc], [0x48f4794a30ae4715bd0fbe74fea6f463, 0xb8311a3462c7376c1d2e99b5e323fac5, 0xf2f978b5d6165f6d13e90ef97754e8bc]],
        [[0x527a8a0a27c82b4fe55efd7fa4c4e015, 0x93cca5771326381d3e6e8864627818d0, 0xe2b4916256b27990cea5ae58170b1b5e], [0x7dca42657d5c7d8fbd29f9fa2b85dde2, 0x42bd2c3c02618e1004c459b83b3a8c09, 0x5927b3c5cec013c3ba4f54f1d8531bdc], [0x46f2dc35b355fee9f37977a58d293ee5, 0x9b9d74dffaf512e4af851bebc2eaa587, 0x7c9df855c50af1be48d30685a8aa2d30], [0xf26e25efee5334cde5267da5d540d667, 0xda23567640cb9301da910daf6d87af81, 0x5a09f9567eb543f15c42dc5f1851ed5d]],
    ];

    #[test]
    fn sage_vectors() {
        for [a, b, ab, a_inv] in SAGE_VECTORS {
            let (a, b) = (F384b { limbs: a }, F384b { limbs: b });
            assert_eq!(a * b, F384b { limbs: ab });
            assert_eq!(a.inverse(), F384b { limbs: a_inv });
        }
    }

    test_field!(test_field, crate::field::F384b);

    fn x_pow(k: usize) -> F384b {
        let mut limbs = [0u128; 3];
        limbs[k / 128] = 1 << (k % 128);
        F384b { limbs }
    }

    #[test]
    fn modulus_relation() {
        // X^384 = X^12 + X^3 + X^2 + 1
        let x383 = x_pow(383);
        let x = x_pow(1);
        assert_eq!(x383 * x, x_pow(12) + x_pow(3) + x_pow(2) + F384b::ONE);
    }

    #[test]
    fn shift_and_pow_mul_match_multiplication() {
        let mut rng = crate::AesRng::from_seed(Default::default());
        for _ in 0..50 {
            let a = F384b::random(&mut rng);
            let mut b = a;
            b.shift_left_once();
            assert_eq!(b, a * x_pow(1));
            for pow in [0, 1, 63, 64, 127, 128, 129, 255, 256, 383] {
                assert_eq!(a.pow_mul(pow), a * x_pow(pow));
            }
        }
    }

    #[test]
    fn square_matches_multiplication() {
        let mut rng = crate::AesRng::from_seed(Default::default());
        for _ in 0..50 {
            let a = F384b::random(&mut rng);
            assert_eq!(a.square(), a * a);
        }
    }
}
