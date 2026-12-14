//! The field-inversion countermeasure: the weak PRF is evaluated on
//! u = E(x)^-1 for an inner encoding E, rather than on E(x).
//!
//! The inversion removes the additive structure of the encoded set that the
//! integral attack on the weak-to-strong transformation needs. It keeps its
//! multiplicative structure: if E(x') = beta * E(x), then also
//! E(x')^-1 = beta^-1 * E(x)^-1, so the related inputs of the two-query attack
//! of Shin et al. (ePrint 2026/2928) carry over. The inversion is therefore
//! the base of the countermeasures, each of which chooses an inner encoding
//! without such related inputs: `SystematicInversionEncoding256` here keeps the
//! systematic encoding and does not suffice on its own.
//!
//! The client commits to u, runs the input check of E on y = E(x) and proves
//! u * y = 1 with one degree-2 QuickSilver check over the key VOLEs.

use std::marker::PhantomData;

use hd_quicksilver::homcom::{FComProver, FComVerifier, MacProver, MacVerifier};
use rand::{CryptoRng, Rng};
use scuttlebutt::{field::{F82t, FiniteField}, AbstractChannel};

use crate::{full_wPRF::{w_prf_client_commit_to_input, w_prf_server_commit_to_input}, input_encoding::{check_inverse, prove_inverse, InputEncoding, SystematicEncoding256}, oprf_field::OprfField};

/// The encoding E followed by a field inversion.
pub struct InvertedEncoding<E>(PhantomData<E>);

/// The systematic encoding followed by a field inversion: blocks the integral
/// attack, but not the two-query attack.
pub type SystematicInversionEncoding256 = InvertedEncoding<SystematicEncoding256>;

impl<E: InputEncoding> InvertedEncoding<E> {
    /// Client side of the input check for PRF inputs `encoded_inputs` = u
    /// and inner encodings `y` of `inputs`. An honest client has u = y^-1;
    /// tests pass others.
    pub(crate) fn prove_with<C: AbstractChannel, RNG: CryptoRng + Rng>(
        encoded_inputs: &[E::Field],
        inputs: &[E::Input],
        y: &[E::Field],
        la_bits: &(Vec<MacProver<E::Field>>, Vec<MacProver<F82t>>),
        f2_p: &mut FComProver<E::Field>,
        f3_p: &mut FComProver<F82t>,
        fk: &mut FComProver<E::Field>,
        channel: &mut C,
        rng: &mut RNG,
        half_malicious: bool,
    ) -> Vec<E::Field> {
        let coms_u = w_prf_client_commit_to_input(encoded_inputs, encoded_inputs.len(), channel, rng, fk);
        let coms_y = if half_malicious {
            E::c_prove_encoded_input(inputs, y, la_bits, f2_p, f3_p, fk, channel, rng)
        } else {
            E::prove_encoded_input(inputs, y, la_bits, f2_p, f3_p, fk, channel, rng)
        };
        prove_inverse(encoded_inputs, &coms_u, y, &coms_y, fk, channel, rng);
        coms_u
    }

    fn check<C: AbstractChannel, RNG: CryptoRng + Rng>(
        batch_size: usize,
        la_bits: &(Vec<MacVerifier<E::Field>>, Vec<MacVerifier<F82t>>),
        f2_v: &mut FComVerifier<E::Field>,
        f3_v: &mut FComVerifier<F82t>,
        fk: &mut FComVerifier<E::Field>,
        channel: &mut C,
        rng: &mut RNG,
        half_malicious: bool,
    ) -> Vec<E::Field> {
        let coms_u = w_prf_server_commit_to_input(batch_size, channel, rng, fk);
        let coms_y = if half_malicious {
            E::c_check_encoded_input(batch_size, la_bits, f2_v, f3_v, fk, channel, rng)
        } else {
            E::check_encoded_input(batch_size, la_bits, f2_v, f3_v, fk, channel, rng)
        };
        check_inverse(&coms_u, &coms_y, fk, channel, rng);
        coms_u
    }
}

impl<E: InputEncoding> InputEncoding for InvertedEncoding<E> {
    type Field = E::Field;
    type Input = E::Input;
    const LA_BITS_PER_INPUT: usize = E::LA_BITS_PER_INPUT;

    fn online_f3_voles(batch_size: usize) -> usize {
        E::online_f3_voles(batch_size)
    }

    /// those of E, plus committing to u and masking the inversion check
    fn online_fk_voles(batch_size: usize) -> usize {
        E::online_fk_voles(batch_size) + E::Field::BITS * batch_size + E::Field::BITS
    }

    fn precompute() {
        E::precompute()
    }

    fn encode(inputs: &[E::Input]) -> Vec<E::Field> {
        E::encode(inputs).iter().map(|y| y.inverse()).collect()
    }

    fn prove_encoded_input<C: AbstractChannel, RNG: CryptoRng + Rng>(
        inputs: &[E::Input],
        encoded_inputs: &[E::Field],
        la_bits: &(Vec<MacProver<E::Field>>, Vec<MacProver<F82t>>),
        f2_p: &mut FComProver<E::Field>,
        f3_p: &mut FComProver<F82t>,
        fk: &mut FComProver<E::Field>,
        channel: &mut C,
        rng: &mut RNG,
    ) -> Vec<E::Field> {
        let y: Vec<E::Field> = encoded_inputs.iter().map(|u| u.inverse()).collect();
        Self::prove_with(encoded_inputs, inputs, &y, la_bits, f2_p, f3_p, fk, channel, rng, false)
    }

    fn check_encoded_input<C: AbstractChannel, RNG: CryptoRng + Rng>(
        batch_size: usize,
        la_bits: &(Vec<MacVerifier<E::Field>>, Vec<MacVerifier<F82t>>),
        f2_v: &mut FComVerifier<E::Field>,
        f3_v: &mut FComVerifier<F82t>,
        fk: &mut FComVerifier<E::Field>,
        channel: &mut C,
        rng: &mut RNG,
    ) -> Vec<E::Field> {
        Self::check(batch_size, la_bits, f2_v, f3_v, fk, channel, rng, false)
    }

    fn c_prove_encoded_input<C: AbstractChannel, RNG: CryptoRng + Rng>(
        inputs: &[E::Input],
        encoded_inputs: &[E::Field],
        la_bits: &(Vec<MacProver<E::Field>>, Vec<MacProver<F82t>>),
        f2_p: &mut FComProver<E::Field>,
        f3_p: &mut FComProver<F82t>,
        fk: &mut FComProver<E::Field>,
        channel: &mut C,
        rng: &mut RNG,
    ) -> Vec<E::Field> {
        let y: Vec<E::Field> = encoded_inputs.iter().map(|u| u.inverse()).collect();
        Self::prove_with(encoded_inputs, inputs, &y, la_bits, f2_p, f3_p, fk, channel, rng, true)
    }

    fn c_check_encoded_input<C: AbstractChannel, RNG: CryptoRng + Rng>(
        batch_size: usize,
        la_bits: &(Vec<MacVerifier<E::Field>>, Vec<MacVerifier<F82t>>),
        f2_v: &mut FComVerifier<E::Field>,
        f3_v: &mut FComVerifier<F82t>,
        fk: &mut FComVerifier<E::Field>,
        channel: &mut C,
        rng: &mut RNG,
    ) -> Vec<E::Field> {
        Self::check(batch_size, la_bits, f2_v, f3_v, fk, channel, rng, true)
    }
}

/// Tests that any inverted encoding must pass, for the encoding modules.
#[cfg(test)]
pub(crate) mod tests {
    use std::io::{BufReader, BufWriter};
    use std::os::unix::net::UnixStream;

    use rand::SeedableRng;
    use scuttlebutt::{field::{F128b, FiniteField}, ring::FiniteRing, AesRng, Block, Channel};

    use super::*;
    use crate::client_OPRF::{c_oprf_client_with_encoding, c_oprf_server_with_encoding};
    use crate::client_wPRF::{c_preprocess_client_with_encoding, c_preprocess_server_with_encoding};
    use crate::full_wPRF::w_prf_clear;
    use crate::matrix_util::{generate_b, generate_fixed_b_with_width};
    use crate::preprocessing::{init_cdm_oprf_receiver_with_encoding, init_cdm_oprf_sender_with_encoding};
    use crate::OPRF::OPRFSetting;

    fn channel(stream: UnixStream) -> Channel<BufReader<UnixStream>, BufWriter<UnixStream>> {
        Channel::new(BufReader::new(stream.try_clone().unwrap()), BufWriter::new(stream))
    }

    /// The fully malicious OPRF on `inputs`, checked against the weak PRF in the clear.
    pub(crate) fn check_oprf<E: InputEncoding<Input = F128b>>(inputs: Vec<F128b>)
    where u8: From<<E::Field as FiniteField>::PrimeField>
    {
        let seed = Block::from([0; 16]);
        let (b, bc) = generate_fixed_b_with_width(E::Field::BITS);
        let (b_client, bs) = (b.clone(), bc.clone());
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
            assert_eq!(out[82*j..82*(j+1)], w_prf_clear(key, encoded[j], &b)[..], "Mismatch for input {}", j);
        }
    }

    /// The half-malicious OPRF at several batch sizes; batch 8 once needed a
    /// second key VOLE extension, which ocelot cannot run.
    pub(crate) fn check_half_malicious_oprf<E: InputEncoding<Input = F128b>>()
    where u8: From<<E::Field as FiniteField>::PrimeField>
    {
        for batch_size in [1, 2, 8] {
            let seed = Block::from([0; 16]);
            let (b, bc) = generate_fixed_b_with_width(E::Field::BITS);
            let bs = bc.clone();
            let mut rng = AesRng::from_seed(seed);
            let inputs: Vec<F128b> = (0..batch_size).map(|_| F128b::random(&mut rng)).collect();
            let inputs_client = inputs.clone();
            let key = E::Field::random(&mut rng);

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
                assert_eq!(out[82*j..82*(j+1)], w_prf_clear(key, encoded[j], &b)[..], "Mismatch for input {} of {}", j, batch_size);
            }
        }
    }

    /// Runs only the input check of the malicious protocol on a client that
    /// commits to the PRF input `u`, the input `input` and the inner encoding
    /// `y`. Returns `None` if the server accepts, and otherwise its error.
    pub(crate) fn server_rejection<E: InputEncoding<Input = F128b>>(u: E::Field, input: F128b, y: E::Field) -> Option<String>
    where u8: From<<E::Field as FiniteField>::PrimeField>, E::Field: Send + 'static
    {
        let seed = Block::from([0; 16]);
        let b = generate_b(E::Field::BITS, &mut AesRng::from_seed(seed));
        let b_client = b.clone();
        let (client, server) = UnixStream::pair().unwrap();
        let client_handle = std::thread::spawn(move || {
            let mut rng = AesRng::from_seed(seed);
            let mut channel = channel(client);
            let mut r = init_cdm_oprf_receiver_with_encoding::<InvertedEncoding<E>, _, _>(&mut channel, &mut rng, 1, b_client, vec![], OPRFSetting::RevealOutput);
            InvertedEncoding::<E>::prove_with(&[u], &[input], &[y], &r.encoding_la_bits, &mut r.f2_p, &mut r.f3_p, &mut r.fk, &mut channel, &mut rng, false);
        });
        let server_handle = std::thread::spawn(move || {
            let mut rng = AesRng::from_seed(seed);
            let mut channel = channel(server);
            let mut s = init_cdm_oprf_sender_with_encoding::<InvertedEncoding<E>, _, _>(&mut channel, &mut rng, 1, b, vec![], OPRFSetting::RevealOutput);
            InvertedEncoding::<E>::check_encoded_input(1, &s.encoding_la_bits, &mut s.f2_v, &mut s.f3_v, &mut s.fk, &mut channel, &mut rng);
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

    /// Accepts an honest input, and rejects a wrong inverse and an inner
    /// encoding with its last (tail) bit flipped.
    pub(crate) fn check_input_check<E: InputEncoding<Input = F128b>>()
    where u8: From<<E::Field as FiniteField>::PrimeField>, E::Field: Send + 'static
    {
        let mut rng = AesRng::from_seed(Block::from([1; 16]));
        let input = F128b::random(&mut rng);
        let y = E::encode(&[input])[0];
        assert_eq!(server_rejection::<E>(y.inverse(), input, y), None, "server rejected an honest input");

        // y is the valid encoding of the input, so only the inversion check can catch u != y^-1
        let err = server_rejection::<E>(E::Field::random(&mut rng), input, y).expect("server accepted u != y^-1");
        assert!(err.contains("inversion check failed"), "unexpected rejection: {}", err);

        // u = y^-1 holds, so the input check of E must catch the flipped tail bit
        let mut bits: Vec<scuttlebutt::field::F2> = (0..E::Field::BITS).map(|i| scuttlebutt::field::F2::try_from(y.bit(i)).unwrap()).collect();
        let last = E::Field::BITS - 1;
        bits[last] = bits[last] + scuttlebutt::field::F2::ONE;
        let y_bad = E::Field::from_bits(&bits);
        assert!(server_rejection::<E>(y_bad.inverse(), input, y_bad).is_some(), "server accepted an invalid encoding");
    }

    #[test]
    fn test_oprf_systematic_inversion() {
        let mut rng = AesRng::from_seed(Block::from([0; 16]));
        check_oprf::<SystematicInversionEncoding256>(vec![F128b::random(&mut rng), F128b::random(&mut rng)]);
    }

    #[test]
    fn test_half_malicious_oprf_systematic_inversion() {
        check_half_malicious_oprf::<SystematicInversionEncoding256>();
    }

    #[test]
    fn test_input_check_systematic_inversion() {
        check_input_check::<SystematicEncoding256>();
    }

    #[test]
    fn test_no_vole_extensions_online() {
        for batch_size in [1, 2, 8, 64] {
            assert_eq!(crate::OPRF::test::online_vole_extensions::<SystematicInversionEncoding256>(batch_size), [0; 12], "batch {}", batch_size);
        }
    }
}
