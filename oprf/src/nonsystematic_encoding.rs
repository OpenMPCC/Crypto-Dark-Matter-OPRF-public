//! The non-systematic input encoding over F384b, which resists the two-query
//! key recovery of Shin et al. (ePrint 2026/2928) and the integral attack on
//! the weak-to-strong transformation; see `params/README.md` for the choice
//! of parameters.
//!
//! An input x in {0,1}^D is encoded as b1(z) || b0(z) || 1 || 1 with entry k
//! at alpha^k, where z = G x for a random G in F3^{R x D} and z = 2*b1(z) +
//! b0(z) coordinatewise. Since x is no longer part of the encoding, the client
//! also commits to x with D extra laBits, and the check proves
//! 2*b1(z)_i + b0(z)_i = (G x)_i for every i, that every cell is valid and
//! that both tail bits are 1.

use hd_quicksilver::homcom::{FComProver, FComVerifier, MacProver, MacVerifier};
use rand::{CryptoRng, Rng, SeedableRng};
use scuttlebutt::{field::{F128b, F384b, F82t, F2, F3}, ring::FiniteRing, AbstractChannel, AesRng, Block};

use crate::{input_encoding::{open_masked_encodings_client, open_masked_encodings_server, InputEncoding}, oprf_field::OprfField};

/// Input length d.
pub const NS_D: usize = 128;
/// Code length r'.
pub const NS_R: usize = 191;
/// Field size n = 2r' + 2.
pub const NS_N: usize = 2 * NS_R + 2;

/// The public code G, generated from a fixed seed.
pub fn generate_nonsystematic_code() -> Vec<Vec<F3>> {
    let mut rng = AesRng::from_seed(Block::from(*b"non-systematic G"));
    (0..NS_R).map(|_| (0..NS_D).map(|_| F3::random(&mut rng)).collect()).collect()
}

/// The public code `generate_nonsystematic_code()`, generated once.
pub fn nonsystematic_code() -> &'static [Vec<F3>] {
    static CODE: std::sync::OnceLock<Vec<Vec<F3>>> = std::sync::OnceLock::new();
    CODE.get_or_init(generate_nonsystematic_code)
}

/// Positions of the two bits (b1, b0) of cell `i` in an encoded input.
pub fn ns_parity_cell(i: usize) -> (usize, usize) {
    (i, NS_R + i)
}

pub fn ns_encode_input(input: F128b, g: &[Vec<F3>]) -> F384b {
    let x: u128 = input.into();
    let x: Vec<F3> = (0..NS_D).map(|j| F3{msb: 0, lsb: ((x >> j) & 1) as u8}).collect();
    let mut bits = vec![F2::ZERO; NS_N];
    for i in 0..NS_R {
        let mut z = F3::ZERO;
        for k in 0..NS_D {
            z += g[i][k] * x[k];
        }
        let z: u8 = z.into();
        let (b1, b0) = ns_parity_cell(i);
        bits[b1] = F2::try_from((z >> 1) & 1).unwrap();
        bits[b0] = F2::try_from(z & 1).unwrap();
    }
    bits[NS_N - 2] = F2::ONE;
    bits[NS_N - 1] = F2::ONE;
    F384b::from_bits(&bits)
}

/// x with the bits masked by the client's laBits, D bits per input.
fn x_masks_len(batch_size: usize) -> usize {
    batch_size * NS_D / 8
}

pub struct NonSystematicEncoding384;

impl InputEncoding for NonSystematicEncoding384 {
    type Field = F384b;
    type Input = F128b;
    /// n laBits for the bits of the encoding, then D for the bits of x.
    const LA_BITS_PER_INPUT: usize = NS_N + NS_D;

    fn encode(inputs: &[F128b]) -> Vec<F384b> {
        let g = nonsystematic_code();
        inputs.iter().map(|x| ns_encode_input(*x, &g)).collect()
    }

    fn prove_encoded_input<C: AbstractChannel, RNG: CryptoRng + Rng>(
        inputs: &[F128b],
        encoded_inputs: &[F384b],
        la_bits: &(Vec<MacProver<F384b>>, Vec<MacProver<F82t>>),
        f2_p: &mut FComProver<F384b>,
        f3_p: &mut FComProver<F82t>,
        fk: &mut FComProver<F384b>,
        channel: &mut C,
        rng: &mut RNG,
    ) -> Vec<F384b> {
        let g = nonsystematic_code();
        let batch_size = encoded_inputs.len();
        let (n, m) = (NS_N, Self::LA_BITS_PER_INPUT);
        let (dabits_2, dabits_3) = la_bits;

        // Commit to the encodings and open them masked by the first n laBits of each input
        let (coms, c_to_open) = open_masked_encodings_client(encoded_inputs, dabits_2, m, fk, channel, rng);

        // Send x masked by the last D laBits of each input
        let mut x_masks = vec![0u8; x_masks_len(batch_size)];
        for j in 0..batch_size {
            let x: u128 = inputs[j].into();
            for k in 0..NS_D {
                let bit = ((x >> k) & 1) as u8 ^ u8::from(dabits_2[j*m + n + k].value());
                x_masks[(j*NS_D + k) / 8] |= bit << (k % 8);
            }
        }
        channel.write_bytes(&x_masks).unwrap();
        channel.flush().unwrap();

        let mut check_macs = Vec::with_capacity(batch_size * (NS_R + 2));
        let mut cell_triples = Vec::with_capacity(batch_size * NS_R);
        for j in 0..batch_size {
            // F82t MACs of the bits, from the opened masks: c XOR bit = c + (1 + c) * bit
            let y_macs: Vec<F82t> = (0..n).map(|i| {
                let c = F3{msb: 0, lsb: c_to_open[j].bit(i)};
                dabits_3[i + j*m].mac() + c * dabits_3[i + j*m].mac()
            }).collect();
            let x_macs: Vec<F82t> = (0..NS_D).map(|k| {
                let c = F3{msb: 0, lsb: (x_masks[(j*NS_D + k) / 8] >> (k % 8)) & 1};
                dabits_3[j*m + n + k].mac() + c * dabits_3[j*m + n + k].mac()
            }).collect();

            // both tail bits are 1
            for i in n-2..n {
                let mac = MacProver::new(F3::ONE, y_macs[i]);
                check_macs.push(f3_p.affine_add_cst(F3::ONE + F3::ONE, mac));
            }

            // 2 * b1(z)_i + b0(z)_i - (G x)_i = 0
            for i in 0..NS_R {
                let (b1, b0) = ns_parity_cell(i);
                let mac = (F3::ONE + F3::ONE) * y_macs[b1] + y_macs[b0] - F82t::compute_slice(&g[i], &x_macs);
                check_macs.push(MacProver::new(F3::ZERO, mac));
            }

            // each cell must be valid: b1 * b0 = 0, proved on the F2 MACs
            for i in 0..NS_R {
                let (b1, b0) = ns_parity_cell(i);
                cell_triples.push((
                    f2_p.affine_add_cst(F2::try_from(c_to_open[j].bit(b1)).unwrap(), dabits_2[b1 + j*m]),
                    f2_p.affine_add_cst(F2::try_from(c_to_open[j].bit(b0)).unwrap(), dabits_2[b0 + j*m]),
                    MacProver::new(F2::ZERO, F384b::ZERO),
                ));
            }
        }

        f3_p.check_zero(channel, &check_macs).unwrap();
        drop(check_macs);
        f2_p.quicksilver_check_multiply(channel, rng, &cell_triples).unwrap();
        coms
    }

    fn check_encoded_input<C: AbstractChannel, RNG: CryptoRng + Rng>(
        batch_size: usize,
        la_bits: &(Vec<MacVerifier<F384b>>, Vec<MacVerifier<F82t>>),
        f2_v: &mut FComVerifier<F384b>,
        f3_v: &mut FComVerifier<F82t>,
        fk: &mut FComVerifier<F384b>,
        channel: &mut C,
        rng: &mut RNG,
    ) -> Vec<F384b> {
        let g = nonsystematic_code();
        let (n, m) = (NS_N, Self::LA_BITS_PER_INPUT);
        let (dabits_2, dabits_3) = la_bits;

        let (coms, c_values) = open_masked_encodings_server(batch_size, dabits_2, m, f2_v, fk, channel, rng);

        let mut x_masks = vec![0u8; x_masks_len(batch_size)];
        channel.read_bytes(&mut x_masks).unwrap();

        let delta = f3_v.get_delta();
        let mut check_keys = Vec::with_capacity(batch_size * (NS_R + 2));
        let mut cell_triples = Vec::with_capacity(batch_size * NS_R);
        for j in 0..batch_size {
            let y_keys: Vec<F82t> = (0..n).map(|i| {
                let c = F3{msb: 0, lsb: c_values[j].bit(i)};
                -(c * delta) + dabits_3[i + j*m].mac() + c * dabits_3[i + j*m].mac()
            }).collect();
            let x_keys: Vec<F82t> = (0..NS_D).map(|k| {
                let c = F3{msb: 0, lsb: (x_masks[(j*NS_D + k) / 8] >> (k % 8)) & 1};
                -(c * delta) + dabits_3[j*m + n + k].mac() + c * dabits_3[j*m + n + k].mac()
            }).collect();

            for i in n-2..n {
                check_keys.push(f3_v.affine_add_cst(F3::ONE + F3::ONE, MacVerifier::new(y_keys[i])));
            }

            for i in 0..NS_R {
                let (b1, b0) = ns_parity_cell(i);
                let key = (F3::ONE + F3::ONE) * y_keys[b1] + y_keys[b0] - F82t::compute_slice(&g[i], &x_keys);
                check_keys.push(MacVerifier::new(key));
            }

            for i in 0..NS_R {
                let (b1, b0) = ns_parity_cell(i);
                cell_triples.push((
                    f2_v.affine_add_cst(F2::try_from(c_values[j].bit(b1)).unwrap(), dabits_2[b1 + j*m]),
                    f2_v.affine_add_cst(F2::try_from(c_values[j].bit(b0)).unwrap(), dabits_2[b0 + j*m]),
                    MacVerifier::new(F384b::ZERO),
                ));
            }
        }

        f3_v.check_zero(channel, rng, &check_keys).unwrap();
        drop(check_keys);
        f2_v.quicksilver_check_multiply(channel, rng, &cell_triples).unwrap();
        coms
    }
}

#[cfg(test)]
mod test {
    use std::io::{BufReader, BufWriter};
    use std::os::unix::net::UnixStream;

    use rand::SeedableRng;
    use scuttlebutt::{field::{F128b, F384b, F3}, ring::FiniteRing, AesRng, Block, Channel};

    use super::*;
    use crate::client_OPRF::{c_oprf_client_with_encoding, c_oprf_server_with_encoding};
    use crate::client_wPRF::{c_preprocess_client_with_encoding, c_preprocess_server_with_encoding};
    use crate::full_wPRF::w_prf_clear;
    use crate::matrix_util::{generate_b, generate_fixed_b_with_width};
    use crate::preprocessing::{init_cdm_oprf_receiver_with_encoding, init_cdm_oprf_sender_with_encoding};
    use crate::OPRF::{CDMOPRFReceiver, CDMOPRFSender, OPRFSetting};

    type E = NonSystematicEncoding384;

    fn channel(stream: UnixStream) -> Channel<BufReader<UnixStream>, BufWriter<UnixStream>> {
        Channel::new(BufReader::new(stream.try_clone().unwrap()), BufWriter::new(stream))
    }

    #[test]
    fn test_encoding_layout() {
        let g = generate_nonsystematic_code();
        let mut rng = AesRng::from_seed(Block::from([0; 16]));
        for _ in 0..25 {
            let input = F128b::random(&mut rng);
            let y = ns_encode_input(input, &g);
            let x: u128 = input.into();
            for i in 0..NS_R {
                let mut z = F3::ZERO;
                for k in 0..NS_D {
                    z += g[i][k] * F3{msb: 0, lsb: ((x >> k) & 1) as u8};
                }
                let (b1, b0) = ns_parity_cell(i);
                assert_eq!(y.bit(b1) & y.bit(b0), 0, "Cell {} is invalid", i);
                assert_eq!(F3{msb: 0, lsb: y.bit(b1)} * (F3::ONE + F3::ONE) + F3{msb: 0, lsb: y.bit(b0)}, z, "Cell {} does not encode z", i);
            }
            assert_eq!((y.bit(NS_N - 2), y.bit(NS_N - 1)), (1, 1));
        }
    }

    #[test]
    fn test_oprf_384() {
        let seed = Block::from([0; 16]);
        let (b, bc) = generate_fixed_b_with_width(NS_N);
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
            let expected = w_prf_clear(key, encoded[j], &b);
            assert_eq!(out[82*j..82*(j+1)], expected[..], "Mismatch for input {}", j);
        }
    }

    /// VOLE extensions that the F2 and F3 commitments of both parties perform
    /// during the online phase of the malicious protocol.
    fn online_vole_extensions<Enc: InputEncoding<Input = F128b>>(batch_size: usize) -> [usize; 12]
    where u8: From<<Enc::Field as scuttlebutt::field::FiniteField>::PrimeField>
    {
        let seed = Block::from([0; 16]);
        let (b, bc) = generate_fixed_b_with_width(Enc::Field::BITS);
        let (b_client, bs) = (b.clone(), bc.clone());
        let mut rng = AesRng::from_seed(seed);
        let inputs: Vec<F128b> = (0..batch_size).map(|_| F128b::random(&mut rng)).collect();
        let (client, server) = UnixStream::pair().unwrap();
        let handle = std::thread::spawn(move || {
            let mut rng = AesRng::from_seed(seed);
            let mut channel = channel(client);
            let mut r = init_cdm_oprf_receiver_with_encoding::<Enc, _, _>(&mut channel, &mut rng, batch_size, b_client, bc, OPRFSetting::RevealOutput);
            let ext = |r: &CDMOPRFReceiver<Enc>| [r.f2_p.get_stats(), r.f3_p.get_stats(), r.f2_v.get_stats(), r.f3_v.get_stats(), r.fk.get_stats(), r.fk_delta.get_stats()];
            let before = ext(&r);
            r.oprf_client(inputs, &mut channel, &mut rng);
            let after = ext(&r);
            [0, 1, 2, 3, 4, 5].map(|i| after[i].num_vole_extensions_performed - before[i].num_vole_extensions_performed)
        });
        let mut rng = AesRng::from_seed(seed);
        let mut channel = channel(server);
        let mut s = init_cdm_oprf_sender_with_encoding::<Enc, _, _>(&mut channel, &mut rng, batch_size, b, bs, OPRFSetting::RevealOutput);
        let ext = |s: &CDMOPRFSender<Enc>| [s.f2_p.get_stats(), s.f3_p.get_stats(), s.f2_v.get_stats(), s.f3_v.get_stats(), s.fk.get_stats(), s.fk_delta.get_stats()];
        let before = ext(&s);
        s.oprf_server(batch_size, &mut channel, &mut rng);
        let after = ext(&s);
        let client = handle.join().unwrap();
        let server = [0, 1, 2, 3, 4, 5].map(|i| after[i].num_vole_extensions_performed - before[i].num_vole_extensions_performed);
        [client[0], client[1], client[2], client[3], client[4], client[5], server[0], server[1], server[2], server[3], server[4], server[5]]
    }

    #[test]
    fn test_no_vole_extensions_online() {
        // preprocessing must size the VOLE pools for all laBits of the encoding
        for batch_size in [2, 64] {
            assert_eq!(online_vole_extensions::<crate::input_encoding::SystematicEncoding256>(batch_size), [0; 12], "n = 256, batch {}", batch_size);
            assert_eq!(online_vole_extensions::<E>(batch_size), [0; 12], "n = 384, batch {}", batch_size);
        }
    }

    #[test]
    fn test_half_malicious_oprf_384() {
        let seed = Block::from([0; 16]);
        let (b, bc) = generate_fixed_b_with_width(NS_N);
        let bs = bc.clone();
        let mut rng = AesRng::from_seed(seed);
        let inputs = vec![F128b::random(&mut rng), F128b::random(&mut rng)];
        let inputs_client = inputs.clone();
        let key = F384b::random(&mut rng);

        let (client, server) = UnixStream::pair().unwrap();
        let handle = std::thread::spawn(move || {
            let mut rng = AesRng::from_seed(seed);
            let mut channel = channel(client);
            let (habits, encoding, mut f3_p, mut f2_p, mut fk, mut fk_delta) =
                c_preprocess_client_with_encoding::<E, _, _>(&mut channel, &mut rng, inputs_client.len());
            c_oprf_client_with_encoding::<E, _, _>(inputs_client, &mut channel, &mut rng, bc, habits, encoding, &mut f3_p, &mut f2_p, &mut fk, &mut fk_delta)
        });
        let mut rng = AesRng::from_seed(seed);
        let mut channel = channel(server);
        let (habits, encoding, mut f2_v, mut f3_v, mut fk, mut fk_delta) =
            c_preprocess_server_with_encoding::<E, _, _>(&mut channel, &mut rng, inputs.len(), key);
        c_oprf_server_with_encoding::<E, _, _>(key, inputs.len(), &mut channel, &mut rng, bs, habits, encoding, &mut f2_v, &mut f3_v, &mut fk, &mut fk_delta);
        let out = handle.join().unwrap();

        let encoded = E::encode(&inputs);
        for j in 0..inputs.len() {
            let expected = w_prf_clear(key, encoded[j], &b);
            assert_eq!(out[82*j..82*(j+1)], expected[..], "Mismatch for input {}", j);
        }
    }

    /// Runs only the input check of the malicious protocol on a client that
    /// claims input `input` with encoding `encoded`. Returns `None` if the
    /// server accepts, and otherwise the error it rejected with.
    fn server_rejection(input: F128b, encoded: F384b) -> Option<String> {
        let seed = Block::from([0; 16]);
        let b = generate_b(NS_N, &mut AesRng::from_seed(seed));
        let b_client = b.clone();
        let (client, server) = UnixStream::pair().unwrap();
        let client_handle = std::thread::spawn(move || {
            let mut rng = AesRng::from_seed(seed);
            let mut channel = channel(client);
            let mut r = init_cdm_oprf_receiver_with_encoding::<E, _, _>(&mut channel, &mut rng, 1, b_client, vec![], OPRFSetting::RevealOutput);
            E::prove_encoded_input(&[input], &[encoded], &r.encoding_la_bits, &mut r.f2_p, &mut r.f3_p, &mut r.fk, &mut channel, &mut rng);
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

    fn flip(y: &mut F384b, k: usize) {
        y.limbs[k / 128] ^= 1 << (k % 128);
    }

    #[test]
    fn test_accept_honest_input() {
        let input = F128b::random(&mut AesRng::from_seed(Block::from([1; 16])));
        assert_eq!(server_rejection(input, E::encode(&[input])[0]), None);
    }

    #[test]
    fn test_reject_invalid_cell() {
        // (1, 1) decodes to 2 + 1 = 0, so it passes the linear check where z = 0
        let input = F128b::random(&mut AesRng::from_seed(Block::from([1; 16])));
        let mut y = E::encode(&[input])[0];
        let (b1, b0) = (0..NS_R).map(ns_parity_cell)
            .find(|&(b1, b0)| y.bit(b1) == 0 && y.bit(b0) == 0)
            .expect("no zero cell");
        flip(&mut y, b1);
        flip(&mut y, b0);
        let err = server_rejection(input, y).expect("server accepted an invalid (1, 1) cell");
        assert!(err.contains("checkMultiply fails"), "unexpected rejection: {}", err);
    }

    #[test]
    fn test_reject_other_input() {
        // y encodes x, but the client commits to x' != x
        let mut rng = AesRng::from_seed(Block::from([1; 16]));
        let (x, other) = (F128b::random(&mut rng), F128b::random(&mut rng));
        let err = server_rejection(other, E::encode(&[x])[0]).expect("server accepted an encoding of a different input");
        assert!(err.contains("check_zero failed"), "unexpected rejection: {}", err);
    }

    #[test]
    fn test_reject_wrong_tail() {
        let input = F128b::random(&mut AesRng::from_seed(Block::from([1; 16])));
        let mut y = E::encode(&[input])[0];
        flip(&mut y, NS_N - 1);
        let err = server_rejection(input, y).expect("server accepted a wrong tail");
        assert!(err.contains("check_zero failed"), "unexpected rejection: {}", err);
    }
}
