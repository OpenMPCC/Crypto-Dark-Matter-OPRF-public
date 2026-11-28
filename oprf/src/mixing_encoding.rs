//! Input mixing composed with inversion over F256b (option B against the
//! two-query key recovery of Shin et al., ePrint 2026/2928).
//!
//! An input x is encoded with the systematic encoding E of `encode_input`, mixed
//! by a public random invertible matrix P over F2 and inverted:
//!     u = w^-1,  w = elt(P vec(E(x))),
//! and the weak PRF is evaluated on u. Mixing removes the near-shift relations
//! between encodings that the two-query attack needs; inversion removes the
//! affine structure that the integral attack sums over, which mixing alone
//! preserves since P is linear. Unlike the non-systematic encoding, about one
//! related pair per multiplier is still expected to exist; that finding one
//! is hard is an assumption, not a proven bound.
//!
//! The client commits to u and to w. It opens w masked by elt(P zeta) for its
//! laBits zeta, so that P^-1 applied to the opened value is E(x) XOR zeta and
//! the systematic check runs unchanged on the bits of E(x). It then proves
//! u * w = 1 with a degree-2 QuickSilver check over the key VOLEs.

use hd_quicksilver::{hd_quicksilver::{HDMacProver, HDMacVerifier, QSStateProver, QSStateVerifier}, homcom::{FComProver, FComVerifier, MacProver, MacVerifier}};
use rand::{CryptoRng, Rng, SeedableRng};
use scuttlebutt::{field::{polynomial::GeneralPolynomial, F128b, F256b, F82t, F2, FiniteField}, ring::FiniteRing, AbstractChannel, AesRng, Block};
use smallvec::smallvec;

use crate::{full_wPRF::{w_prf_client_commit_to_input, w_prf_server_commit_to_input}, input_encoding::{check_systematic_bits_client, check_systematic_bits_server, encode_input, linear_code, InputEncoding}, oprf_field::OprfField, vole_util::{open_extension_mac_prover, open_extension_mac_verifier}};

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

pub struct MixingInversionEncoding256;

impl MixingInversionEncoding256 {
    /// Client side of the input check for PRF inputs `encoded_inputs` = u and
    /// mixed encodings `w`. An honest client has u = w^-1; tests pass others.
    pub(crate) fn prove_with_w<C: AbstractChannel, RNG: CryptoRng + Rng>(
        encoded_inputs: &[F256b],
        w: &[F256b],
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

        // commit to the PRF inputs u and to w
        let coms_u = w_prf_client_commit_to_input(encoded_inputs, batch_size, channel, rng, fk);
        let coms_w = w_prf_client_commit_to_input(w, batch_size, channel, rng, fk);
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
            c_to_open.push(value + w[j]);
            c_macs.push(mac);
        }
        open_extension_mac_prover(channel, &c_to_open, &c_macs).unwrap();
        drop(c_macs);

        // P^-1 of the opened value is E(x) XOR zeta: run the systematic check on it
        let unmixed: Vec<F256b> = c_to_open.iter().map(|c| p.unmix(c)).collect();
        check_systematic_bits_client(&unmixed, la_bits, N, f2_p, f3_p, channel, rng);

        // u * w = 1, with the challenge from the server
        let chi: F256b = channel.read_serializable().unwrap();
        let mut qs_prover = QSStateProver::<F256b, 2>::init_with_chi(chi);
        for j in 0..batch_size {
            let mut hu: HDMacProver<F256b, 2> = HDMacProver{poly: GeneralPolynomial{constant: -coms_u[j], coefficients: smallvec![encoded_inputs[j]]}, qs_degree: 1};
            let hw: HDMacProver<F256b, 2> = HDMacProver{poly: GeneralPolynomial{constant: -coms_w[j], coefficients: smallvec![w[j]]}, qs_degree: 1};
            hu.mul_assign(&hw);
            hu.sub_assign_constant(F256b::ONE);
            // A cheating client (in tests) commits to u != w^-1 and sends the
            // polynomial without its nonzero leading term u*w - 1, which the
            // verifier must catch; QSStateProver::check_zero refuses it as is.
            #[cfg(test)]
            if hu.value() != F256b::ZERO {
                let degree = hu.qs_degree;
                hu.poly[degree] = F256b::ZERO;
            }
            qs_prover.check_zero(&hu);
        }
        qs_prover.finalize(channel, rng, fk).unwrap();
        coms_u
    }
}

impl InputEncoding for MixingInversionEncoding256 {
    type Field = F256b;
    type Input = F128b;
    const LA_BITS_PER_INPUT: usize = N;

    /// committing to w, and masking the degree-2 inversion check
    fn online_fk_voles(batch_size: usize) -> usize {
        N * batch_size + N
    }

    fn encode(inputs: &[F128b]) -> Vec<F256b> {
        inputs.iter().map(|x| mixed_encoding(*x).inverse()).collect()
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
        let w: Vec<F256b> = encoded_inputs.iter().map(|u| u.inverse()).collect();
        Self::prove_with_w(encoded_inputs, &w, la_bits, f2_p, f3_p, fk, channel, rng)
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

        let coms_u = w_prf_server_commit_to_input(batch_size, channel, rng, fk);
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

        let delta = fk.get_delta();
        let chi = F256b::random(rng);
        channel.write_serializable(&chi).unwrap();
        channel.flush().unwrap();
        let mut qs_verifier = QSStateVerifier::<F256b>::init_with_delta_and_chi(delta, chi);
        for j in 0..batch_size {
            let mut hu: HDMacVerifier<F256b> = HDMacVerifier{mac: -coms_u[j], qs_degree: 1};
            let hw: HDMacVerifier<F256b> = HDMacVerifier{mac: -coms_w[j], qs_degree: 1};
            hu.mul_assign(&hw);
            hu.sub_assign_constant(delta, F256b::ONE);
            qs_verifier.check_zero(&hu);
        }
        // finalize_and_verify returns Ok(false) when the proof does not verify
        assert!(qs_verifier.finalize_and_verify::<C, RNG, 2>(channel, rng, fk).unwrap(), "inversion check failed");
        coms_u
    }
}

#[cfg(test)]
mod test {
    use std::io::{BufReader, BufWriter};
    use std::os::unix::net::UnixStream;

    use rand::SeedableRng;
    use scuttlebutt::{field::{F128b, F256b, F2}, ring::FiniteRing, AesRng, Block, Channel};

    use super::*;
    use crate::client_OPRF::{c_oprf_client_with_encoding, c_oprf_server_with_encoding};
    use crate::client_wPRF::{c_preprocess_client_with_encoding, c_preprocess_server_with_encoding};
    use crate::full_wPRF::w_prf_clear;
    use crate::input_encoding::{coefficient_bit, parity_cell, D, N_PRIME};
    use crate::matrix_util::{generate_b, generate_fixed_b};
    use crate::preprocessing::{init_cdm_oprf_receiver_with_encoding, init_cdm_oprf_sender_with_encoding};
    use crate::OPRF::OPRFSetting;

    type E = MixingInversionEncoding256;

    fn channel(stream: UnixStream) -> Channel<BufReader<UnixStream>, BufWriter<UnixStream>> {
        Channel::new(BufReader::new(stream.try_clone().unwrap()), BufWriter::new(stream))
    }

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
        let seed = Block::from([0; 16]);
        let (b, bc) = generate_fixed_b();
        let (b_client, bs) = (b.clone(), bc.clone());
        let mut rng = AesRng::from_seed(seed);
        let inputs = vec![F128b::random(&mut rng), F128b::random(&mut rng)];
        let inputs_client = inputs.clone();

        let (client, server) = UnixStream::pair().unwrap();
        let handle = std::thread::spawn(move || {
            let mut rng = AesRng::from_seed(seed);
            let mut channel = channel(client);
            let mut receiver = init_cdm_oprf_receiver_with_encoding::<E, _, _>(&mut channel, &mut rng, inputs_client.len(), b_client, bc, OPRFSetting::RevealOutput);
            receiver.oprf_client(inputs_client, &mut channel, &mut rng)
        });
        let mut rng = AesRng::from_seed(seed);
        let mut channel = channel(server);
        let mut sender = init_cdm_oprf_sender_with_encoding::<E, _, _>(&mut channel, &mut rng, inputs.len(), b.clone(), bs, OPRFSetting::RevealOutput);
        let key = sender.fk.get_delta();
        sender.oprf_server(inputs.len(), &mut channel, &mut rng);
        let out = handle.join().unwrap();

        let encoded = E::encode(&inputs);
        for j in 0..inputs.len() {
            assert_eq!(encoded[j] * mixed_encoding(inputs[j]), F256b::ONE);
            assert_eq!(out[82*j..82*(j+1)], w_prf_clear(key, encoded[j], &b)[..], "Mismatch for input {}", j);
        }
    }

    #[test]
    fn test_half_malicious_oprf_mixing() {
        // batch 8 once needed a second key VOLE extension, which ocelot cannot run
        for batch_size in [1, 2, 8] {
            half_malicious_oprf_mixing(batch_size);
        }
    }

    fn half_malicious_oprf_mixing(batch_size: usize) {
        let seed = Block::from([0; 16]);
        let (b, bc) = generate_fixed_b();
        let bs = bc.clone();
        let mut rng = AesRng::from_seed(seed);
        let inputs: Vec<F128b> = (0..batch_size).map(|_| F128b::random(&mut rng)).collect();
        let inputs_client = inputs.clone();
        let key = F256b::random(&mut rng);

        let (client, server) = UnixStream::pair().unwrap();
        let handle = std::thread::spawn(move || {
            let mut rng = AesRng::from_seed(seed);
            let mut channel = channel(client);
            let (habits, encoding, mut f3_p, mut f2_p, mut fk, mut fk_delta) = c_preprocess_client_with_encoding::<E, _, _>(&mut channel, &mut rng, inputs_client.len());
            c_oprf_client_with_encoding::<E, _, _>(inputs_client, &mut channel, &mut rng, bc, habits, encoding, &mut f3_p, &mut f2_p, &mut fk, &mut fk_delta)
        });
        let mut rng = AesRng::from_seed(seed);
        let mut channel = channel(server);
        let (habits, encoding, mut f2_v, mut f3_v, mut fk, mut fk_delta) = c_preprocess_server_with_encoding::<E, _, _>(&mut channel, &mut rng, inputs.len(), key);
        c_oprf_server_with_encoding::<E, _, _>(key, inputs.len(), &mut channel, &mut rng, bs, habits, encoding, &mut f2_v, &mut f3_v, &mut fk, &mut fk_delta);
        let out = handle.join().unwrap();

        let encoded = E::encode(&inputs);
        for j in 0..inputs.len() {
            assert_eq!(out[82*j..82*(j+1)], w_prf_clear(key, encoded[j], &b)[..], "Mismatch for input {}", j);
        }
    }

    /// Runs only the input check of the malicious protocol on a client that
    /// commits to the PRF input `u` and the mixed encoding `w`. Returns `None`
    /// if the server accepts, and otherwise the error it rejected with.
    fn server_rejection(u: F256b, w: F256b) -> Option<String> {
        let seed = Block::from([0; 16]);
        let b = generate_b(N, &mut AesRng::from_seed(seed));
        let b_client = b.clone();
        let (client, server) = UnixStream::pair().unwrap();
        let client_handle = std::thread::spawn(move || {
            let mut rng = AesRng::from_seed(seed);
            let mut channel = channel(client);
            let mut r = init_cdm_oprf_receiver_with_encoding::<E, _, _>(&mut channel, &mut rng, 1, b_client, vec![], OPRFSetting::RevealOutput);
            E::prove_with_w(&[u], &[w], &r.encoding_la_bits, &mut r.f2_p, &mut r.f3_p, &mut r.fk, &mut channel, &mut rng);
        });
        let server_handle = std::thread::spawn(move || {
            let mut rng = AesRng::from_seed(seed);
            let mut channel = channel(server);
            let mut s = init_cdm_oprf_sender_with_encoding::<E, _, _>(&mut channel, &mut rng, 1, b, vec![], OPRFSetting::RevealOutput);
            E::check_encoded_input(1, &s.encoding_la_bits, &mut s.f2_v, &mut s.f3_v, &mut s.fk, &mut channel, &mut rng);
        });
        let server = server_handle.join();
        // after a rejection the client may fail too, as the server stops talking
        let client = client_handle.join();
        match server {
            Ok(()) => {
                assert!(client.is_ok(), "client failed although the server accepted");
                None
            }
            Err(e) => Some(e.downcast_ref::<String>().cloned()
                .or_else(|| e.downcast_ref::<&str>().map(|s| s.to_string()))
                .unwrap_or_default()),
        }
    }

    fn flip(y: &mut F256b, k: usize) {
        if k < 128 { y.low ^= 1 << k; } else { y.high ^= 1 << (k - 128); }
    }

    fn systematic_encoding(input: F128b) -> F256b {
        encode_input(input, linear_code().0)
    }

    #[test]
    fn test_accept_honest_input() {
        let input = F128b::random(&mut AesRng::from_seed(Block::from([1; 16])));
        let w = mixed_encoding(input);
        assert_eq!(server_rejection(w.inverse(), w), None);
    }

    #[test]
    fn test_reject_invalid_cell() {
        let input = F128b::random(&mut AesRng::from_seed(Block::from([1; 16])));
        let mut y = systematic_encoding(input);
        let (b0, b1) = (0..N_PRIME - D).map(parity_cell)
            .find(|&(b0, b1)| coefficient_bit(&y, b0) == F2::ZERO && coefficient_bit(&y, b1) == F2::ZERO)
            .expect("no zero cell");
        flip(&mut y, b0);
        flip(&mut y, b1);
        let w = mixing().mix(&y);
        let err = server_rejection(w.inverse(), w).expect("server accepted an invalid (1, 1) cell");
        assert!(err.contains("checkMultiply fails"), "unexpected rejection: {}", err);
    }

    #[test]
    fn test_reject_wrong_tail() {
        let input = F128b::random(&mut AesRng::from_seed(Block::from([1; 16])));
        let mut y = systematic_encoding(input);
        flip(&mut y, N - 1);
        let w = mixing().mix(&y);
        let err = server_rejection(w.inverse(), w).expect("server accepted a wrong tail");
        assert!(err.contains("check_zero failed"), "unexpected rejection: {}", err);
    }

    #[test]
    fn test_reject_wrong_inverse() {
        // w is a valid mixed encoding, so only the inversion check can catch u != w^-1
        let mut rng = AesRng::from_seed(Block::from([1; 16]));
        let w = mixed_encoding(F128b::random(&mut rng));
        let u = F256b::random(&mut rng);
        let err = server_rejection(u, w).expect("server accepted u != w^-1");
        assert!(err.contains("inversion check failed"), "unexpected rejection: {}", err);
    }
}
