use scuttlebutt::{field::{F256b, F384b, FiniteField, F2}, ring::FiniteRing};

/// A binary extension field F_{2^n} = F_2[alpha] in which the weak PRF is
/// evaluated. Entry k of a bit string is the coefficient of alpha^k.
// The prime field is F2, but bounding `PrimeField = F2` here would make the
// compiler forget that it is a subfield of `Self` in generic code.
pub trait OprfField: FiniteField + From<F2> {
    /// Number of bits n.
    const BITS: usize;

    /// Coefficient of alpha^k, as 0 or 1.
    fn bit(&self, k: usize) -> u8;

    /// The element with coefficient `bits[k]` at alpha^k, for `bits.len() <= BITS`.
    fn from_bits(bits: &[F2]) -> Self;

    /// Returns `bit * self`, for a bit of type F2 rather than `Self::PrimeField`.
    fn mul_bit(&self, bit: F2) -> Self;

    /// Returns `self * alpha^k`, for `k < BITS`.
    fn mul_alpha_pow(&self, k: usize) -> Self;

    /// Multiplies `self` by alpha.
    fn mul_alpha(&mut self);
}

impl OprfField for F256b {
    const BITS: usize = 256;

    #[inline]
    fn bit(&self, k: usize) -> u8 {
        let word = if k < 128 { self.low >> k } else { self.high >> (k - 128) };
        (word & 1) as u8
    }

    fn from_bits(bits: &[F2]) -> Self {
        assert!(bits.len() <= Self::BITS);
        let mut y = F256b::ZERO;
        for (k, bit) in bits.iter().enumerate() {
            let bit = u8::from(*bit) as u128;
            if k < 128 { y.low |= bit << k; } else { y.high |= bit << (k - 128); }
        }
        y
    }

    #[inline]
    fn mul_bit(&self, bit: F2) -> Self {
        bit * *self
    }

    #[inline]
    fn mul_alpha_pow(&self, k: usize) -> Self {
        // pow_mul does not handle k = 0
        let mut x = *self;
        if k == 0 { x } else { x.pow_mul(k) }
    }

    #[inline]
    fn mul_alpha(&mut self) {
        // shift_left_once does not reduce: add X^10 + X^5 + X^2 + 1 for X^256
        let carry = self.high >> 127;
        self.shift_left_once();
        self.low ^= carry * 0x425;
    }
}

impl OprfField for F384b {
    const BITS: usize = 384;

    #[inline]
    fn bit(&self, k: usize) -> u8 {
        ((self.limbs[k / 128] >> (k % 128)) & 1) as u8
    }

    fn from_bits(bits: &[F2]) -> Self {
        assert!(bits.len() <= Self::BITS);
        let mut y = F384b::ZERO;
        for (k, bit) in bits.iter().enumerate() {
            y.limbs[k / 128] |= (u8::from(*bit) as u128) << (k % 128);
        }
        y
    }

    #[inline]
    fn mul_bit(&self, bit: F2) -> Self {
        bit * *self
    }

    #[inline]
    fn mul_alpha_pow(&self, k: usize) -> Self {
        self.pow_mul(k)
    }

    #[inline]
    fn mul_alpha(&mut self) {
        self.shift_left_once();
    }
}

#[cfg(test)]
mod test {
    use rand::SeedableRng;
    use scuttlebutt::{field::{F256b, F384b, F2}, AesRng, Block};

    use super::OprfField;

    fn check_field<F: OprfField>() {
        let mut rng = AesRng::from_seed(Block::from([0; 16]));
        let mut alpha_k = F::ONE;
        for k in 0..F::BITS {
            let x = F::random(&mut rng);
            assert_eq!(x.mul_alpha_pow(k), x * alpha_k, "alpha^{}", k);
            let bits: Vec<F2> = (0..F::BITS).map(|i| F2::try_from(x.bit(i)).unwrap()).collect();
            assert_eq!(F::from_bits(&bits), x);
            alpha_k.mul_alpha();
        }
        // wraps around: alpha^n reduces by the modulus
        assert_eq!(alpha_k, F::ONE.mul_alpha_pow(F::BITS - 1) * F::GENERATOR);
    }

    #[test]
    fn test_f256b() {
        check_field::<F256b>();
    }

    #[test]
    fn test_f384b() {
        check_field::<F384b>();
    }
}
