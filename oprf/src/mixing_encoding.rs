//! Input mixing (option B against the two-query key recovery of Shin et al.,
//! ePrint 2026/2928), on top of the field-inversion countermeasure.
//!
//! An input x is encoded with the systematic encoding E of `encode_input` and
//! mixed by a public random invertible matrix P over F2:
//!     w = elt(P vec(E(x))),
//! and `MixingInversionEncoding256` evaluates the weak PRF on u = w^-1. Mixing
//! removes the near-shift relations between encodings that the two-query
//! attack needs; the inversion removes the affine structure that the integral
//! attack sums over, which mixing alone preserves since P is linear. About one
//! related pair per multiplier is still expected to exist, as for a random
//! set; that finding one is hard is an assumption, not a proven bound.
//!
//! The input check of the mixed encoding commits to w and opens it masked by
//! elt(P zeta) for the laBits zeta of the client, so that P^-1 applied to the
//! opened value is E(x) XOR zeta and the systematic check runs unchanged on
//! the bits of E(x).

use hd_quicksilver::homcom::{FComProver, FComVerifier, MacProver, MacVerifier};
use rand::{CryptoRng, Rng, SeedableRng};
use scuttlebutt::{field::{F128b, F256b, F82t, F2}, ring::FiniteRing, AbstractChannel, AesRng, Block};

use crate::{full_wPRF::{w_prf_client_commit_to_input, w_prf_server_commit_to_input}, input_encoding::{check_systematic_bits_client, check_systematic_bits_server, encode_input, linear_code, InputEncoding}, inversion_encoding::InvertedEncoding, oprf_field::OprfField, vole_util::{open_extension_mac_prover, open_extension_mac_verifier}};

const N: usize = 256;

/// The public mixing matrix P, through the field elements p_j = elt(P e_j) of
/// its columns, and the rows of P^-1 as bit vectors.
pub struct Mixing {
    pub columns: Vec<F256b>,
    pub inverse_rows: Vec<F256b>,
}

fn dot(a: &F256b, b: &F256b) -> u8 {
    (((a.low & b.low).count_ones() + (a.high & b.high).count_ones()) & 1) as u8
}

impl Mixing {
    /// Samples P from a fixed seed, until it is invertible.
    fn generate() -> Mixing {
        let mut rng = AesRng::from_seed(Block::from(*b"input mixing P  "));
        loop {
            let rows: Vec<F256b> = (0..N).map(|_| F256b::random(&mut rng)).collect();
            if let Some(inverse_rows) = invert(&rows) {
                let columns = (0..N).map(|j| F256b::from_bits(&(0..N).map(|i| F2::try_from(rows[i].bit(j)).unwrap()).collect::<Vec<_>>())).collect();
                return Mixing { columns, inverse_rows };
            }
        }
    }

    /// elt(P vec(y)) = sum of the columns p_j for the set bits y_j.
    pub fn mix(&self, y: &F256b) -> F256b {
        (0..N).filter(|&j| y.bit(j) == 1).fold(F256b::ZERO, |acc, j| acc + self.columns[j])
    }

    /// elt(P^-1 vec(w)).
    pub fn unmix(&self, w: &F256b) -> F256b {
        F256b::from_bits(&(0..N).map(|i| F2::try_from(dot(&self.inverse_rows[i], w)).unwrap()).collect::<Vec<_>>())
    }
}

/// Inverse of the matrix with the given rows over F2, by Gauss-Jordan elimination.
fn invert(rows: &[F256b]) -> Option<Vec<F256b>> {
    let mut a = rows.to_vec();
    let mut inv: Vec<F256b> = (0..N).map(|i| F256b::from_bits(&(0..N).map(|j| if i == j { F2::ONE } else { F2::ZERO }).collect::<Vec<_>>())).collect();
    for col in 0..N {
        let pivot = (col..N).find(|&r| a[r].bit(col) == 1)?;
        a.swap(col, pivot);
        inv.swap(col, pivot);
        for r in 0..N {
            if r != col && a[r].bit(col) == 1 {
                let (ac, ic) = (a[col], inv[col]);
                a[r] += ac;
                inv[r] += ic;
            }
        }
    }
    Some(inv)
}

/// The public mixing matrix, generated once.
pub fn mixing() -> &'static Mixing {
    static MIXING: std::sync::OnceLock<Mixing> = std::sync::OnceLock::new();
    MIXING.get_or_init(Mixing::generate)
}

/// w = elt(P vec(E(x))) for the systematic encoding E.
pub fn mixed_encoding(input: F128b) -> F256b {
    let (g, _, _) = *linear_code();
    mixing().mix(&encode_input(input, g))
}

/// The systematic encoding mixed by P, without inversion: not a
/// countermeasure on its own, since P is absorbed into an F2-linear key layer.
pub struct MixedEncoding256;

/// Input mixing followed by the field inversion: option B.
pub type MixingInversionEncoding256 = InvertedEncoding<MixedEncoding256>;

impl InputEncoding for MixedEncoding256 {
    type Field = F256b;
    type Input = F128b;
    const LA_BITS_PER_INPUT: usize = N;

    /// P and its inverse
    fn precompute() {
        mixing();
    }

    fn encode(inputs: &[F128b]) -> Vec<F256b> {
        inputs.iter().map(|x| mixed_encoding(*x)).collect()
    }

    fn prove_encoded_input<C: AbstractChannel, RNG: CryptoRng + Rng>(
        _inputs: &[F128b],
        encoded_inputs: &[F256b],
        la_bits: &(Vec<MacProver<F256b>>, Vec<MacProver<F82t>>),
        f2_p: &mut FComProver<F256b>,
        f3_p: &mut FComProver<F82t>,
        fk: &mut FComProver<F256b>,
        channel: &mut C,
        rng: &mut RNG,
    ) -> Vec<F256b> {
        let p = mixing();
        let batch_size = encoded_inputs.len();
        let (dabits_2, _) = la_bits;

        let coms_w = w_prf_client_commit_to_input(encoded_inputs, batch_size, channel, rng, fk);
        let diff = channel.read_serializable::<F256b>().unwrap();

        // open w masked by elt(P zeta): value sum_j zeta_j p_j, MAC sum_j M_j p_j
        let mut c_to_open = Vec::with_capacity(batch_size);
        let mut c_macs = Vec::with_capacity(batch_size);
        for j in 0..batch_size {
            let (mut value, mut mac) = (F256b::ZERO, coms_w[j]);
            for i in 0..N {
                let bit = dabits_2[i + j*N].value();
                value += bit * p.columns[i];
                mac += (dabits_2[i + j*N].mac() + bit * diff) * p.columns[i];
            }
            c_to_open.push(value + encoded_inputs[j]);
            c_macs.push(mac);
        }
        open_extension_mac_prover(channel, &c_to_open, &c_macs).unwrap();
        drop(c_macs);

        // P^-1 of the opened value is E(x) XOR zeta: run the systematic check on it
        let unmixed: Vec<F256b> = c_to_open.iter().map(|c| p.unmix(c)).collect();
        check_systematic_bits_client(&unmixed, la_bits, N, f2_p, f3_p, channel, rng);
        coms_w
    }

    fn check_encoded_input<C: AbstractChannel, RNG: CryptoRng + Rng>(
        batch_size: usize,
        la_bits: &(Vec<MacVerifier<F256b>>, Vec<MacVerifier<F82t>>),
        f2_v: &mut FComVerifier<F256b>,
        f3_v: &mut FComVerifier<F82t>,
        fk: &mut FComVerifier<F256b>,
        channel: &mut C,
        rng: &mut RNG,
    ) -> Vec<F256b> {
        let p = mixing();
        let (dabits_2, _) = la_bits;

        let coms_w = w_prf_server_commit_to_input(batch_size, channel, rng, fk);

        // Change Delta of commitment
        let diff = f2_v.get_delta() - fk.get_delta();
        channel.write_serializable(&diff).unwrap();
        channel.flush().unwrap();

        let mut c_keys = Vec::with_capacity(batch_size);
        for j in 0..batch_size {
            let mut key = coms_w[j];
            for i in 0..N {
                key += dabits_2[i + j*N].mac() * p.columns[i];
            }
            c_keys.push(key);
        }
        let mut c_values = Vec::with_capacity(batch_size);
        open_extension_mac_verifier(channel, &c_keys, fk.get_delta(), &mut c_values).unwrap();

        let unmixed: Vec<F256b> = c_values.iter().map(|c| p.unmix(c)).collect();
        check_systematic_bits_server(&unmixed, la_bits, N, f2_v, f3_v, channel, rng);
        coms_w
    }
}

#[cfg(test)]
mod test {
    use rand::SeedableRng;
    use scuttlebutt::{field::{F128b, F256b, F2, FiniteField}, ring::FiniteRing, AesRng, Block};

    use super::*;
    use crate::input_encoding::{coefficient_bit, parity_cell, D, N_PRIME};
    use crate::inversion_encoding::tests::{check_half_malicious_oprf, check_input_check, check_oprf, server_rejection};

    type E = MixingInversionEncoding256;

    #[test]
    fn test_mixing_roundtrip() {
        let mut rng = AesRng::from_seed(Block::from([2; 16]));
        for _ in 0..25 {
            let y = F256b::random(&mut rng);
            assert_eq!(mixing().unmix(&mixing().mix(&y)), y);
        }
    }

    #[test]
    fn test_oprf_mixing() {
        let mut rng = AesRng::from_seed(Block::from([0; 16]));
        check_oprf::<E>(vec![F128b::random(&mut rng), F128b::random(&mut rng)]);
    }

    #[test]
    fn test_half_malicious_oprf_mixing() {
        check_half_malicious_oprf::<E>();
    }

    #[test]
    fn test_input_check_mixing() {
        check_input_check::<MixedEncoding256>();
    }

    fn flip(y: &mut F256b, k: usize) {
        if k < 128 { y.low ^= 1 << k; } else { y.high ^= 1 << (k - 128); }
    }

    #[test]
    fn test_reject_invalid_cell() {
        let input = F128b::random(&mut AesRng::from_seed(Block::from([1; 16])));
        let mut y = encode_input(input, linear_code().0);
        let (b0, b1) = (0..N_PRIME - D).map(parity_cell)
            .find(|&(b0, b1)| coefficient_bit(&y, b0) == F2::ZERO && coefficient_bit(&y, b1) == F2::ZERO)
            .expect("no zero cell");
        flip(&mut y, b0);
        flip(&mut y, b1);
        let w = mixing().mix(&y);
        let err = server_rejection::<MixedEncoding256>(w.inverse(), input, w).expect("server accepted an invalid (1, 1) cell");
        assert!(err.contains("checkMultiply fails"), "unexpected rejection: {}", err);
    }

    #[test]
    fn test_reject_wrong_tail() {
        let input = F128b::random(&mut AesRng::from_seed(Block::from([1; 16])));
        let mut y = encode_input(input, linear_code().0);
        flip(&mut y, N - 1);
        let w = mixing().mix(&y);
        let err = server_rejection::<MixedEncoding256>(w.inverse(), input, w).expect("server accepted a wrong tail");
        assert!(err.contains("check_zero failed"), "unexpected rejection: {}", err);
    }

    #[test]
    fn test_no_vole_extensions_online() {
        for batch_size in [1, 2, 8, 64] {
            assert_eq!(crate::OPRF::test::online_vole_extensions::<E>(batch_size), [0; 12], "batch {}", batch_size);
        }
    }
}
