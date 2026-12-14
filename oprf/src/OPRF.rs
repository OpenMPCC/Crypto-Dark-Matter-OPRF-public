use hd_quicksilver::homcom::{FComProver, FComVerifier, MacProver, MacVerifier};
use rand::{CryptoRng, Rng};
use scuttlebutt::{field::{F82t, FiniteField, F3}, AbstractChannel};
use ocelot::Error;

use crate::{dabits::{OPRFExtensionSharing, OPRFSharing}, full_wPRF::{secret_shared_w_prf_client_with_commitment, secret_shared_w_prf_server_with_commitment, w_prf_client_with_commitment, w_prf_server_with_commitment}, input_encoding::{InputEncoding, SystematicEncoding256}, oprf_field::OprfField};
use crate::{matrix_util::generate_fixed_b_with_width, preprocessing::{init_cdm_oprf_receiver_with_encoding, init_cdm_oprf_sender_with_encoding}};

/// Trait containing the associated types used by an oblivious PRF.
pub trait ObliviousPrf
where
    Self: Sized,
{
    /// PRF seed.
    type Seed: Sized;
    /// PRF input.
    type Input: Sized;
    /// PRF output.
    type Output: Sized;
}

/// Trait for an oblivious PRF sender.
pub trait Sender: ObliviousPrf
where
    Self: Sized,
{
    /// Runs any one-time initialization.
    fn init<C: AbstractChannel, RNG: CryptoRng + Rng>(
        channel: &mut C,
        rng: &mut RNG,
    ) -> Result<Self, Error>;
    /// Runs `m` OPRF instances as the sender, returning the OPRF seeds.
    fn send<C: AbstractChannel, RNG: CryptoRng + Rng>(
        &mut self,
        channel: &mut C,
        m: usize,
        rng: &mut RNG,
    ) -> Result<Vec<Self::Seed>, Error>;
    /// Computes the oblivious PRF on seed `seed` and input `input`.
    fn compute(&self, seed: Self::Seed, input: Self::Input) -> Self::Output;
}

/// Trait for an oblivious PRF receiver.
pub trait Receiver: ObliviousPrf
where
    Self: Sized,
{
    /// Runs any one-time initialization.
    fn init<C: AbstractChannel, RNG: CryptoRng + Rng>(
        channel: &mut C,
        rng: &mut RNG,
    ) -> Result<Self, Error>;
    /// Runs the oblivious PRF on inputs `inputs`, returning the OPRF outputs.
    fn receive<C: AbstractChannel, RNG: CryptoRng + Rng>(
        &mut self,
        channel: &mut C,
        inputs: &[Self::Input],
        rng: &mut RNG,
    ) -> Result<Vec<Self::Output>, Error>;
}

#[derive(PartialEq, Eq, Clone, Copy)]
pub enum OPRFSetting{
    RevealOutput,
    SecretShareOutput,
}
pub struct CDMOPRFReceiver<E: InputEncoding = SystematicEncoding256> {
    // VOLE correlations
    pub f2_p: FComProver<E::Field>,
    pub f3_p: FComProver<F82t>,
    pub f2_v: FComVerifier<E::Field>,
    pub f3_v: FComVerifier<F82t>,
    pub fk: FComProver<E::Field>,
    pub fk_delta: FComProver<E::Field>,

    // Preprocessing
    pub da_bits: Vec<(OPRFExtensionSharing<E::Field>, Vec<OPRFSharing<F82t>>)>,
    pub encoding_la_bits: (Vec<MacProver<E::Field>>, Vec<MacProver<F82t>>),
    pub mac_delta_0: E::Field,

    // CDM settings
    pub b: Vec<Vec<F3>>,
    pub b_tables: Vec<F3>,
}

pub struct CDMOPRFSender<E: InputEncoding = SystematicEncoding256> {
    // VOLE correlations
    pub f2_p: FComProver<E::Field>,
    pub f3_p: FComProver<F82t>,
    pub f2_v: FComVerifier<E::Field>,
    pub f3_v: FComVerifier<F82t>,
    pub fk: FComVerifier<E::Field>,
    pub fk_delta: FComVerifier<E::Field>,

    // Preprocessing
    pub da_bits: Vec<(OPRFExtensionSharing<E::Field>, Vec<OPRFSharing<F82t>>)>,
    pub encoding_la_bits: (Vec<MacVerifier<E::Field>>, Vec<MacVerifier<F82t>>),
    pub key_delta_0: E::Field,

    // CDM settings
    pub key: E::Field,
    pub b: Vec<Vec<F3>>,
    pub b_tables: Vec<F3>,
}

impl<E: InputEncoding> ObliviousPrf for CDMOPRFSender<E> {
    type Seed = E::Field;
    type Input = E::Input;
    type Output = ();
}

impl<E: InputEncoding> Sender for CDMOPRFSender<E>
where u8: From<<E::Field as FiniteField>::PrimeField>
{
    fn init<C: AbstractChannel, RNG: CryptoRng + Rng>(
        _channel: &mut C,
        _rng: &mut RNG,
    ) -> Result<Self, Error> {
        // For CDMOPRFSender, the fields should already be initialized.
        // Usually, init is used for any one-time setup. Here we return an uninitialized dummy.
        let batch_size = 256;
        // B is public, so both parties must derive the same matrix
        let (b, bs) = generate_fixed_b_with_width(E::Field::BITS);
        Ok(init_cdm_oprf_sender_with_encoding::<E, _, _>(_channel, _rng, batch_size, b, bs, OPRFSetting::RevealOutput))
    }

    fn send<C: AbstractChannel, RNG: CryptoRng + Rng>(
        &mut self,
        channel: &mut C,
        m: usize,
        rng: &mut RNG,
    ) -> Result<Vec<Self::Seed>, Error> {
        // Run the OPRF as server
        self.oprf_server(m, channel, rng);
        Ok(vec![self.key; m])
    }

	fn compute(&self, seed: Self::Seed, input: Self::Input) -> Self::Output {
    }
}

impl<E: InputEncoding> ObliviousPrf for CDMOPRFReceiver<E> {
    type Seed = E::Field;
    type Input = E::Input;
    type Output = F3;
}

impl<E: InputEncoding> Receiver for CDMOPRFReceiver<E>
where u8: From<<E::Field as FiniteField>::PrimeField>
{
    fn init<C: AbstractChannel, RNG: CryptoRng + Rng>(
        _channel: &mut C,
        _rng: &mut RNG,
    ) -> Result<Self, Error> {
        // Usually, init is used for any one-time setup. Here we return an uninitialized dummy.
        let batch_size = 256;
        // B is public, so both parties must derive the same matrix
        let (b, bc) = generate_fixed_b_with_width(E::Field::BITS);
        Ok(init_cdm_oprf_receiver_with_encoding::<E, _, _>(_channel, _rng, batch_size, b, bc, OPRFSetting::RevealOutput))
    }

    fn receive<C: AbstractChannel, RNG: CryptoRng + Rng>(
        &mut self,
        channel: &mut C,
        inputs: &[Self::Input],
        rng: &mut RNG,
    ) -> Result<Vec<Self::Output>, Error> {
        let outputs = inputs
            .iter()
            .cloned()
            .collect::<Vec<E::Input>>(); // clone inputs for method
        let res = self.oprf_client(outputs, channel, rng);
        Ok(res)
    }
}

impl<E: InputEncoding> CDMOPRFReceiver<E>{
    pub fn oprf_client<C: AbstractChannel, RNG: CryptoRng + Rng>(
        &mut self,
        input: Vec<E::Input>, 
        channel: &mut C, 
        rng: &mut RNG,
    )-> Vec<F3> {
        let (encoded_inputs, batch_size, coms) = self.check_encoded_input(input, channel, rng);

        let out = w_prf_client_with_commitment(encoded_inputs, batch_size, channel, rng, &self.b, &mut self.b_tables, &mut self.da_bits, &mut self.f2_p, &mut self.f2_v, &mut self.f3_v, &mut self.fk, &mut self.fk_delta, coms, self.mac_delta_0);
        return out;
    }

    pub fn secret_shared_oprf_client<C: AbstractChannel, RNG: CryptoRng + Rng>(
        &mut self,
        input: Vec<E::Input>, 
        channel: &mut C, 
        rng: &mut RNG,
    )-> Vec<OPRFSharing<F82t>> {
        let (encoded_inputs, batch_size, coms) = self.check_encoded_input(input, channel, rng);

        let out = secret_shared_w_prf_client_with_commitment(encoded_inputs, batch_size, channel, rng, &self.b, &mut self.b_tables, &mut self.da_bits, &mut self.f2_p, &mut self.f2_v, &mut self.f3_v, &mut self.fk, &mut self.fk_delta, coms, self.mac_delta_0);
        return out;
    }

    fn check_encoded_input<C: AbstractChannel, RNG: CryptoRng + Rng>(&mut self, input: Vec<E::Input>, channel: &mut C, rng: &mut RNG) -> (Vec<E::Field>, usize, Vec<E::Field>) {
        let encoded_inputs = E::encode(&input);
        self.prove_encoded_input(input, encoded_inputs, channel, rng)
    }

    fn prove_encoded_input<C: AbstractChannel, RNG: CryptoRng + Rng>(&mut self, inputs: Vec<E::Input>, encoded_inputs: Vec<E::Field>, channel: &mut C, rng: &mut RNG) -> (Vec<E::Field>, usize, Vec<E::Field>) {
        let batch_size = encoded_inputs.len();
        let coms = E::prove_encoded_input(&inputs, &encoded_inputs, &self.encoding_la_bits, &mut self.f2_p, &mut self.f3_p, &mut self.fk, channel, rng);
        (encoded_inputs, batch_size, coms)
    }
}


impl<E: InputEncoding> CDMOPRFSender<E>{
    pub fn oprf_server<C: AbstractChannel, RNG: CryptoRng + Rng>(
        &mut self,
        batch_size: usize,
        channel: &mut C, 
        rng: &mut RNG,
    )-> () {
        let coms = self.check_encoded_input(batch_size, channel, rng);

        w_prf_server_with_commitment(self.key, batch_size, channel, rng, &self.b, &mut self.b_tables, &mut self.da_bits, &mut self.f2_p, &mut self.f2_v, &mut self.f3_p, &mut self.fk, &mut self.fk_delta, coms, self.key_delta_0);
    }

    pub fn secret_shared_oprf_server<C: AbstractChannel, RNG: CryptoRng + Rng>(
        &mut self,
        batch_size: usize,
        channel: &mut C, 
        rng: &mut RNG,
    )-> Vec<OPRFSharing<F82t>> {
        let coms = self.check_encoded_input(batch_size, channel, rng);

        secret_shared_w_prf_server_with_commitment(self.key, batch_size, channel, rng, &self.b, &mut self.b_tables, &mut self.da_bits, &mut self.f2_p, &mut self.f2_v, &mut self.fk, &mut self.fk_delta, coms, self.key_delta_0)
    }

    fn check_encoded_input<C: AbstractChannel, RNG: CryptoRng + Rng>(&mut self, batch_size: usize, channel: &mut C, rng: &mut RNG) -> Vec<E::Field> {
        E::check_encoded_input(batch_size, &self.encoding_la_bits, &mut self.f2_v, &mut self.f3_v, &mut self.fk, channel, rng)
    }
}


#[cfg(test)]
pub(crate) mod test{
    use std::io::{BufReader, BufWriter};
    use std::os::unix::net::UnixStream;

    use rand::SeedableRng;
    
    use scuttlebutt::{field::{F128b, F256b, F2}, ring::FiniteRing, AesRng, Block, Channel};

    use super::*;
    use crate::input_encoding::{coefficient_bit, encode_input, generate_linear_code, parity_cell, D, N_PRIME};
    use crate::preprocessing::{init_cdm_oprf_receiver, init_cdm_oprf_sender};
    
    use crate::full_wPRF::w_prf_clear;
    use crate::matrix_util::generate_precompute_tables;

    #[test]
    fn test_oprf() {
        let seed = Block::from([0; 16]);

        let mut b_rng = AesRng::from_seed(seed);
        let mut b = vec![vec![F3::ZERO; 256]; 82];
        // Randomly assing values to B
        for i in 0..82 {
            for j in 0..256 {
                b[i][j] = F3::random(&mut b_rng);
            }
        }

        let bc = generate_precompute_tables(&b);
        let bs = bc.clone();
        let b_client = b.clone();


        let input = F128b::random(&mut b_rng);
        let (client, server) = UnixStream::pair().unwrap();
        let handle = std::thread::spawn(move || {
            let mut rng = AesRng::from_seed(seed);
            let reader = BufReader::new(client.try_clone().unwrap());
            let writer = BufWriter::new(client);
            let mut channel = Channel::new(reader, writer);
            let inputs = vec![input];

            let mut cdmoprfreceiver = init_cdm_oprf_receiver(&mut channel, &mut rng, inputs.len(), b_client, bc, OPRFSetting::RevealOutput);
            let out = cdmoprfreceiver.oprf_client(inputs, &mut channel, &mut rng);
            out
        });

        let mut rng = AesRng::from_seed(seed);
        let reader = BufReader::new(server.try_clone().unwrap());
        let writer = BufWriter::new(server);
        let mut channel = Channel::new(reader, writer);

        let batch_size = 1;
        let mut cdmoprfsender = init_cdm_oprf_sender(&mut channel, &mut rng, batch_size, b.clone(), bs, OPRFSetting::RevealOutput);
        let key = cdmoprfsender.fk.get_delta();
        cdmoprfsender.oprf_server(batch_size, &mut channel, &mut rng);

        let fk_x = handle.join().unwrap();

        // Verify the output
        let encoded_input = encode_input(input, generate_linear_code().0);
        let expected_out = w_prf_clear(key, encoded_input, &b);
        for i in 0..82{
            assert_eq!(fk_x[i], expected_out[i], "Mismatch at index {}", i);
        }

    }

    /// VOLE extensions that each VOLE pool of both parties performs during the
    /// online phase of the malicious protocol with the encoding E: f2_p, f3_p,
    /// f2_v, f3_v, fk and fk_delta of the client, then those of the server.
    pub(crate) fn online_vole_extensions<E: crate::input_encoding::InputEncoding<Input = F128b>>(batch_size: usize) -> [usize; 12]
    where u8: From<<E::Field as scuttlebutt::field::FiniteField>::PrimeField>
    {
        use crate::oprf_field::OprfField;
        let seed = Block::from([0; 16]);
        let (b, bc) = crate::matrix_util::generate_fixed_b_with_width(E::Field::BITS);
        let (b_client, bs) = (b.clone(), bc.clone());
        let mut rng = AesRng::from_seed(seed);
        let inputs: Vec<F128b> = (0..batch_size).map(|_| F128b::random(&mut rng)).collect();
        let (client, server) = UnixStream::pair().unwrap();
        let handle = std::thread::spawn(move || {
            let mut rng = AesRng::from_seed(seed);
            let mut channel = Channel::new(BufReader::new(client.try_clone().unwrap()), BufWriter::new(client));
            let mut r = crate::preprocessing::init_cdm_oprf_receiver_with_encoding::<E, _, _>(&mut channel, &mut rng, batch_size, b_client, bc, OPRFSetting::RevealOutput);
            let ext = |r: &CDMOPRFReceiver<E>| [r.f2_p.get_stats(), r.f3_p.get_stats(), r.f2_v.get_stats(), r.f3_v.get_stats(), r.fk.get_stats(), r.fk_delta.get_stats()]
                .map(|s| s.num_vole_extensions_performed);
            let before = ext(&r);
            r.oprf_client(inputs, &mut channel, &mut rng);
            let after = ext(&r);
            [0, 1, 2, 3, 4, 5].map(|i| after[i] - before[i])
        });
        let mut rng = AesRng::from_seed(seed);
        let mut channel = Channel::new(BufReader::new(server.try_clone().unwrap()), BufWriter::new(server));
        let mut s = crate::preprocessing::init_cdm_oprf_sender_with_encoding::<E, _, _>(&mut channel, &mut rng, batch_size, b, bs, OPRFSetting::RevealOutput);
        let ext = |s: &CDMOPRFSender<E>| [s.f2_p.get_stats(), s.f3_p.get_stats(), s.f2_v.get_stats(), s.f3_v.get_stats(), s.fk.get_stats(), s.fk_delta.get_stats()]
            .map(|s| s.num_vole_extensions_performed);
        let before = ext(&s);
        s.oprf_server(batch_size, &mut channel, &mut rng);
        let after = ext(&s);
        let client = handle.join().unwrap();
        let server = [0, 1, 2, 3, 4, 5].map(|i| after[i] - before[i]);
        [client[0], client[1], client[2], client[3], client[4], client[5], server[0], server[1], server[2], server[3], server[4], server[5]]
    }

    #[test]
    fn test_no_vole_extensions_online() {
        // preprocessing must reserve every VOLE that the online phase draws
        for batch_size in [1, 2, 8, 64] {
            assert_eq!(online_vole_extensions::<crate::input_encoding::SystematicEncoding256>(batch_size), [0; 12], "batch {}", batch_size);
        }
    }

    #[test]
    fn test_oprf_batch() {
        let seed = Block::from([0; 16]);

        let mut b_rng = AesRng::from_seed(seed);
        let mut b = vec![vec![F3::ZERO; 256]; 82];
        // Randomly assing values to B
        for i in 0..82 {
            for j in 0..256 {
                b[i][j] = F3::random(&mut b_rng);
            }
        }
        let bc = generate_precompute_tables(&b);
        let bs = bc.clone();
        let b_client = b.clone();

        let mut inputs = Vec::new();
        for _ in 0..10{
            let input = F128b::random(&mut b_rng);
            inputs.push(input);
        }
        let input_thread = inputs.clone();
        let mut rng = AesRng::from_seed(seed);
        let batch_size = inputs.len();

        let (client, server) = UnixStream::pair().unwrap();
        let handle = std::thread::spawn(move || {
            let mut rng = AesRng::from_seed(seed);
            let reader = BufReader::new(client.try_clone().unwrap());
            let writer = BufWriter::new(client);
            let mut channel = Channel::new(reader, writer);

            let mut cdmoprfreceiver = init_cdm_oprf_receiver(&mut channel, &mut rng, input_thread.len(), b_client, bc, OPRFSetting::RevealOutput);
            let out = cdmoprfreceiver.oprf_client(input_thread, &mut channel, &mut rng);
            out
        });

        let reader = BufReader::new(server.try_clone().unwrap());
        let writer = BufWriter::new(server);
        let mut channel = Channel::new(reader, writer);
        
        let mut cdmoprfsender = init_cdm_oprf_sender(&mut channel, &mut rng, batch_size, b.clone(), bs, OPRFSetting::RevealOutput);
        let key = cdmoprfsender.fk.get_delta();
        cdmoprfsender.oprf_server(batch_size, &mut channel, &mut rng);    
        
        let fk_x = handle.join().unwrap();
            
            // Verify the output
        for j in 0..batch_size{
            let encoded_input = encode_input(inputs[j].clone(), generate_linear_code().0);
            let expected_output = w_prf_clear(key, encoded_input, &b);
            for i in 0..82{
                assert_eq!(fk_x[i + 82*j], expected_output[i], "Mismatch at index {}, {}", i, j);
            }
        }

    }

    #[test]
    fn test_secret_shared_oprf(){
        let seed = Block::from([0; 16]);

        let mut b_rng = AesRng::from_seed(seed);
        let mut b = vec![vec![F3::ZERO; 256]; 82];
        // Randomly assing values to B
        for i in 0..82 {
            for j in 0..256 {
                b[i][j] = F3::random(&mut b_rng);
            }
        }
        let bc = generate_precompute_tables(&b);
        let bs = bc.clone();
        let b_client = b.clone();

        let mut inputs = Vec::new();
        for _ in 0..2{
            let input = F128b::random(&mut b_rng);
            inputs.push(input);
        }
        let input_thread = inputs.clone();
        let mut rng = AesRng::from_seed(seed);
        let batch_size = inputs.len();

        let (client, server) = UnixStream::pair().unwrap();
        let handle = std::thread::spawn(move || {
            let mut rng = AesRng::from_seed(seed);
            let reader = BufReader::new(client.try_clone().unwrap());
            let writer = BufWriter::new(client);
            let mut channel = Channel::new(reader, writer);

            let mut cdmoprfreceiver = init_cdm_oprf_receiver(&mut channel, &mut rng, input_thread.len(), b_client, bc, OPRFSetting::SecretShareOutput);
            let out = cdmoprfreceiver.secret_shared_oprf_client(input_thread, &mut channel, &mut rng);
            (out, cdmoprfreceiver.f3_v.get_delta())
        });

        let reader = BufReader::new(server.try_clone().unwrap());
        let writer = BufWriter::new(server);
        let mut channel = Channel::new(reader, writer);
        
        let mut cdmoprfsender = init_cdm_oprf_sender(&mut channel, &mut rng, batch_size, b.clone(), bs, OPRFSetting::SecretShareOutput);
        let key = cdmoprfsender.fk.get_delta();
        let fk_x_server = cdmoprfsender.secret_shared_oprf_server(batch_size, &mut channel, &mut rng);    
        
        let (fk_x_client, c_delta) = handle.join().unwrap();
            
        // Verify the output
        for j in 0..batch_size{
            let encoded_input = encode_input(inputs[j].clone(), generate_linear_code().0);
            let expected_output = w_prf_clear(key, encoded_input, &b);
            for i in 0..82{
                assert_eq!(fk_x_server[j*82 + i].0 + fk_x_client[j*82 + i].0, expected_output[i], "Mismatch at index {}, {}", i, j);
                assert_eq!(fk_x_server[j*82 + i].1.value(), fk_x_server[j*82 + i].0, "Server share value mismatch at index {}, {}", i, j);
                assert_eq!(fk_x_client[j*82 + i].1.value(), fk_x_client[j*82 + i].0, "Client share value mismatch at index {}, {}", i, j);
                assert_eq!(fk_x_client[j*82 + i].2.mac(), -fk_x_server[j*82 + i].0*c_delta + fk_x_server[j*82 + i].1.mac(), "Mac mismatch at index {}, {}", i, j);
                assert_eq!(fk_x_server[j*82 + i].2.mac(), -fk_x_client[j*82 + i].0*cdmoprfsender.f3_v.get_delta() + fk_x_client[j*82 + i].1.mac(), "Mac mismatch at index {}, {}", i, j);
            }
        }

    }

    #[test]
    fn test_trait_init_uses_the_same_b() {
        // the two parties initialise with independent randomness but must agree on the public B
        let (client, server) = UnixStream::pair().unwrap();
        let handle = std::thread::spawn(move || {
            let mut rng = AesRng::from_seed(Block::from([1; 16]));
            let mut channel = Channel::new(BufReader::new(client.try_clone().unwrap()), BufWriter::new(client));
            <CDMOPRFReceiver as Receiver>::init(&mut channel, &mut rng).unwrap().b
        });
        let mut rng = AesRng::from_seed(Block::from([2; 16]));
        let mut channel = Channel::new(BufReader::new(server.try_clone().unwrap()), BufWriter::new(server));
        let sender = <CDMOPRFSender as Sender>::init(&mut channel, &mut rng).unwrap();
        assert!(handle.join().unwrap() == sender.b, "the parties use different matrices B");
    }

	#[test]
	fn test_trait_api() {
		use std::io::{BufReader, BufWriter};
		use std::os::unix::net::UnixStream;

		use rand::SeedableRng;
		use scuttlebutt::{AesRng, Block, Channel};

		use crate::preprocessing::{init_cdm_oprf_receiver, init_cdm_oprf_sender};
		use crate::matrix_util::generate_precompute_tables;
		use crate::full_wPRF::w_prf_clear;

		let seed = Block::from([0u8; 16]);
		let mut rng = AesRng::from_seed(seed);

		// Generate B matrix
		let mut b = vec![vec![F3::ZERO; 256]; 82];
		for i in 0..82 {
			for j in 0..256 {
				b[i][j] = F3::random(&mut rng);
			}
		}

		let bc = generate_precompute_tables(&b);
		let bs = bc.clone();
		let b_client = b.clone();

		// Single input
		let input = F128b::random(&mut rng);
		let inputs = vec![input];
		let len = inputs.len();

		let (client, server) = UnixStream::pair().unwrap();

		// === Receiver thread ===
		let handle = std::thread::spawn(move || {
			let mut rng = AesRng::from_seed(seed);
			let reader = BufReader::new(client.try_clone().unwrap());
			let writer = BufWriter::new(client);
			let mut channel = Channel::new(reader, writer);

			let mut receiver = init_cdm_oprf_receiver(
				&mut channel,
				&mut rng,
				len,
				b_client,
				bc,
				OPRFSetting::RevealOutput,
			);

			// Call via the *trait*
			<CDMOPRFReceiver as Receiver>::receive(
				&mut receiver,
				&mut channel,
				&inputs,
				&mut rng,
			)
			.unwrap()
		});

		// === Sender side ===
		let reader = BufReader::new(server.try_clone().unwrap());
		let writer = BufWriter::new(server);
		let mut channel = Channel::new(reader, writer);

		let mut sender = init_cdm_oprf_sender(
			&mut channel,
			&mut rng,
			len,
			b.clone(),
			bs,
			OPRFSetting::RevealOutput,
		);

		let key = sender.fk.get_delta();
		<CDMOPRFSender as Sender>::send(
			&mut sender,
			&mut channel,
			len,
			&mut rng,
		)
		.unwrap();

		let outputs = handle.join().unwrap();

		// === Verify correctness ===
		let encoded = encode_input(input, generate_linear_code().0);
		let expected = w_prf_clear(key, encoded, &b);

		for i in 0..82 {
			assert_eq!(
				outputs[i],
				expected[i],
				"Mismatch at output index {}",
				i
			);
		}
	}

    fn set_coefficient_bit(y: &mut F256b, p: usize) {
        if y.bit(p) == 0 { *y += F256b::ONE.mul_alpha_pow(p); }
    }

    #[test]
    fn test_reject_invalid_parity_cell() {
        // The gadget maps a parity cell (b0, b1) to 2*b0 + b1, so the invalid
        // cell (1, 1) decodes to 0 and passes the parity check wherever the
        // parity is 0. A malicious client sends such a word.
        let seed = Block::from([0; 16]);
        let (b, bc) = crate::matrix_util::generate_fixed_b();
        let bs = bc.clone();
        let b_client = b.clone();

        let mut b_rng = AesRng::from_seed(seed);
        let input = F128b::random(&mut b_rng);
        let mut encoded = encode_input(input, generate_linear_code().0);
        let (b0, b1) = (0..N_PRIME - D)
            .map(parity_cell)
            .find(|&(b0, b1)| coefficient_bit(&encoded, b0) == F2::ZERO && coefficient_bit(&encoded, b1) == F2::ZERO)
            .expect("no zero parity cell");
        set_coefficient_bit(&mut encoded, b0);
        set_coefficient_bit(&mut encoded, b1);

        let (client, server) = UnixStream::pair().unwrap();
        let client_handle = std::thread::spawn(move || {
            let mut rng = AesRng::from_seed(seed);
            let reader = BufReader::new(client.try_clone().unwrap());
            let writer = BufWriter::new(client);
            let mut channel = Channel::new(reader, writer);

            let mut receiver = init_cdm_oprf_receiver(&mut channel, &mut rng, 1, b_client, bc, OPRFSetting::RevealOutput);
            receiver.prove_encoded_input(vec![input], vec![encoded], &mut channel, &mut rng);
        });
        let server_handle = std::thread::spawn(move || {
            let mut rng = AesRng::from_seed(seed);
            let reader = BufReader::new(server.try_clone().unwrap());
            let writer = BufWriter::new(server);
            let mut channel = Channel::new(reader, writer);

            let mut sender = init_cdm_oprf_sender(&mut channel, &mut rng, 1, b, bs, OPRFSetting::RevealOutput);
            sender.check_encoded_input(1, &mut channel, &mut rng);
        });

        let accepted = server_handle.join().is_ok();
        let _ = client_handle.join();
        assert!(!accepted, "server accepted an encoding with an invalid (1, 1) parity cell");
    }
}