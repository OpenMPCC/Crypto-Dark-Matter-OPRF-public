use rand::{CryptoRng, Rng};
use scuttlebutt::{field::{F128b, F256b, F82t, F3}, AbstractChannel};

use crate::{client_wPRF::{c_w_prf_client, c_w_prf_server}, dabits::OPRFSharing, input_encoding::{InputEncoding, SystematicEncoding256}};
use hd_quicksilver::homcom::{FComProver, FComVerifier, MacProver, MacVerifier};

pub struct CDMOPRFHalfReceiver<E: InputEncoding = SystematicEncoding256>{
    // VOLE correlations
    pub f2_p: FComProver<E::Field>,
    pub f3_p: FComProver<F82t>,
    pub fk: FComProver<E::Field>,
    pub fk_delta: FComProver<E::Field>,

    // Preprocessing
    pub ha_bits: (Vec<OPRFSharing<E::Field>>, Vec<F3>),
    pub encoding_la_bits: (Vec<MacProver<E::Field>>, Vec<MacProver<F82t>>),

    // CMD Setting
    pub b: Vec<Vec<F3>>,
    pub b_tables: Vec<F3>,
}

pub struct CDMOPRFHalfSender<E: InputEncoding = SystematicEncoding256>{
    // VOLE correlations
    pub f2_p: FComVerifier<E::Field>,
    pub f3_p: FComVerifier<F82t>,
    pub fk: FComVerifier<E::Field>,
    pub fk_delta: FComVerifier<E::Field>,

    // Preprocessing
    pub ha_bits: (Vec<OPRFSharing<E::Field>>, Vec<F3>),
    pub encoding_la_bits: (Vec<MacVerifier<E::Field>>, Vec<MacVerifier<F82t>>),

    // CMD Setting
    pub b: Vec<Vec<F3>>,
    pub b_tables: Vec<F3>,
}

pub fn c_oprf_client<C: AbstractChannel, RNG: CryptoRng + Rng>(
    input: Vec<F128b>,
    channel: &mut C,
    rng: &mut RNG,
    b_tables: Vec<F3>,
    ha_bits: (Vec<OPRFSharing<F256b>>, Vec<F3>),
    encoding_da_bits: (Vec<MacProver<F256b>>, Vec<MacProver<F82t>>),
    fcom_p_3: &mut FComProver<F82t>,
    fcom_p_2: &mut FComProver<F256b>,
    fcom_k: &mut FComProver<F256b>,
    fcom_k_delta: &mut FComProver<F256b>,
) -> Vec<F3> {
    c_oprf_client_with_encoding::<SystematicEncoding256, _, _>(input, channel, rng, b_tables, ha_bits, encoding_da_bits, fcom_p_3, fcom_p_2, fcom_k, fcom_k_delta)
}

/// Client of the half-malicious OPRF for inputs encoded with `E`. The
/// preprocessing must provide `E::LA_BITS_PER_INPUT` laBits per input (see
/// `c_preprocess_client_with_la_bits`).
pub fn c_oprf_client_with_encoding<E: InputEncoding, C: AbstractChannel, RNG: CryptoRng + Rng>(
    input: Vec<E::Input>,
    channel: &mut C,
    rng: &mut RNG,
    b_tables: Vec<F3>,
    ha_bits: (Vec<OPRFSharing<E::Field>>, Vec<F3>),
    encoding_da_bits: (Vec<MacProver<E::Field>>, Vec<MacProver<F82t>>),
    fcom_p_3: &mut FComProver<F82t>,
    fcom_p_2: &mut FComProver<E::Field>,
    fcom_k: &mut FComProver<E::Field>,
    fcom_k_delta: &mut FComProver<E::Field>,
) -> Vec<F3> {
    let encoded_inputs = E::encode(&input);
    let batch_size = encoded_inputs.len();

    let coms = E::c_prove_encoded_input(&input, &encoded_inputs, &encoding_da_bits, fcom_p_2, fcom_p_3, fcom_k, channel, rng);
    c_w_prf_client(encoded_inputs, batch_size, channel, rng, b_tables, ha_bits, coms, fcom_k_delta)

}

pub fn c_oprf_server<C: AbstractChannel, RNG: CryptoRng + Rng>(
    key: F256b, 
    batch_size: usize,
    channel: &mut C, 
    rng: &mut RNG,
    b_tables: Vec<F3>,
    ha_bits: (Vec<OPRFSharing<F256b>>, Vec<F3>),
    encoding_da_bits: (Vec<MacVerifier<F256b>>, Vec<MacVerifier<F82t>>),
    fcom_v_2: &mut FComVerifier<F256b>,
    fcom_v_3: &mut FComVerifier<F82t>,
    fcom_k: &mut FComVerifier<F256b>,
    fcom_k_delta: &mut FComVerifier<F256b>,
)-> () {
    c_oprf_server_with_encoding::<SystematicEncoding256, _, _>(key, batch_size, channel, rng, b_tables, ha_bits, encoding_da_bits, fcom_v_2, fcom_v_3, fcom_k, fcom_k_delta)
}

/// Server of the half-malicious OPRF for inputs encoded with `E`. The
/// preprocessing must provide `E::LA_BITS_PER_INPUT` laBits per input (see
/// `c_preprocess_server_with_la_bits`).
pub fn c_oprf_server_with_encoding<E: InputEncoding, C: AbstractChannel, RNG: CryptoRng + Rng>(
    key: E::Field, 
    batch_size: usize,
    channel: &mut C, 
    rng: &mut RNG,
    b_tables: Vec<F3>,
    ha_bits: (Vec<OPRFSharing<E::Field>>, Vec<F3>),
    encoding_da_bits: (Vec<MacVerifier<E::Field>>, Vec<MacVerifier<F82t>>),
    fcom_v_2: &mut FComVerifier<E::Field>,
    fcom_v_3: &mut FComVerifier<F82t>,
    fcom_k: &mut FComVerifier<E::Field>,
    fcom_k_delta: &mut FComVerifier<E::Field>,
)-> () {
    let coms = E::c_check_encoded_input(batch_size, &encoding_da_bits, fcom_v_2, fcom_v_3, fcom_k, channel, rng);

    c_w_prf_server(key, batch_size, channel, rng, b_tables, ha_bits, fcom_v_2, fcom_k_delta, coms);

}


#[cfg(test)]
mod test{
    
    use std::io::{BufReader, BufWriter};
    use std::os::unix::net::UnixStream;

    use rand::SeedableRng;
    
    use scuttlebutt::{ring::FiniteRing, AesRng, Block, Channel};

    use super::*;
    use crate::input_encoding::{encode_input, generate_linear_code};
    use crate::client_wPRF::{c_preprocess_client, c_preprocess_server};
    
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


        let input = F128b::random(&mut b_rng);
        let (client, server) = UnixStream::pair().unwrap();
        let handle = std::thread::spawn(move || {
            let mut rng = AesRng::from_seed(seed);
            let reader = BufReader::new(client.try_clone().unwrap());
            let writer = BufWriter::new(client);
            let mut channel = Channel::new(reader, writer);
            let inputs = vec![input];

            let (habits, encoding_dabits, mut fcom_p_3, mut fcom_p_2, mut fcom_k, mut fcom_k_delta) = c_preprocess_client(&mut channel, &mut rng, 1);
            let out = c_oprf_client(inputs, &mut channel, &mut rng, bc, habits, encoding_dabits, &mut fcom_p_3, &mut fcom_p_2, &mut fcom_k, &mut fcom_k_delta);
                out
        });

        let mut rng = AesRng::from_seed(seed);
        let reader = BufReader::new(server.try_clone().unwrap());
        let writer = BufWriter::new(server);
        let mut channel = Channel::new(reader, writer);

        let key = F256b::random(&mut rng);
        let batch_size = 1;
        let (habits, encoding_dabits, mut fcom_v_2, mut fcom_v_3, mut fcom_k, mut fcom_k_delta) = c_preprocess_server(&mut channel, &mut rng, batch_size, key);
        let _ = c_oprf_server(key, batch_size, &mut channel, &mut rng, bs, habits, encoding_dabits, &mut fcom_v_2, &mut fcom_v_3, &mut fcom_k, &mut fcom_k_delta);
          
        let fk_x = handle.join().unwrap();

        // Verify the output
        let encoded_input = encode_input(input, generate_linear_code().0);
        let expected_out = w_prf_clear(key, encoded_input, &b);
        for i in 0..82{
            assert_eq!(fk_x[i], expected_out[i], "Mismatch at index {}", i);
        }

    }

    #[test]
    fn test_no_vole_extensions_online() {
        // preprocessing must reserve every VOLE that the online phase draws
        for batch_size in [2, 64] {
            let seed = Block::from([0; 16]);
            let (_, bc) = crate::matrix_util::generate_fixed_b();
            let bs = bc.clone();
            let mut rng = AesRng::from_seed(seed);
            let inputs: Vec<F128b> = (0..batch_size).map(|_| F128b::random(&mut rng)).collect();
            let (client, server) = UnixStream::pair().unwrap();
            let handle = std::thread::spawn(move || {
                let mut rng = AesRng::from_seed(seed);
                let mut channel = Channel::new(BufReader::new(client.try_clone().unwrap()), BufWriter::new(client));
                let (habits, encoding_dabits, mut fcom_p_3, mut fcom_p_2, mut fcom_k, mut fcom_k_delta) = c_preprocess_client(&mut channel, &mut rng, batch_size);
                let ext = |a: &FComProver<F256b>, b: &FComProver<F82t>, c: &FComProver<F256b>, d: &FComProver<F256b>|
                    [a.get_stats(), b.get_stats(), c.get_stats(), d.get_stats()].map(|s| s.num_vole_extensions_performed);
                let before = ext(&fcom_p_2, &fcom_p_3, &fcom_k, &fcom_k_delta);
                c_oprf_client(inputs, &mut channel, &mut rng, bc, habits, encoding_dabits, &mut fcom_p_3, &mut fcom_p_2, &mut fcom_k, &mut fcom_k_delta);
                let after = ext(&fcom_p_2, &fcom_p_3, &fcom_k, &fcom_k_delta);
                [0, 1, 2, 3].map(|i| after[i] - before[i])
            });
            let mut rng = AesRng::from_seed(seed);
            let mut channel = Channel::new(BufReader::new(server.try_clone().unwrap()), BufWriter::new(server));
            let key = F256b::random(&mut rng);
            let (habits, encoding_dabits, mut fcom_v_2, mut fcom_v_3, mut fcom_k, mut fcom_k_delta) = c_preprocess_server(&mut channel, &mut rng, batch_size, key);
            let ext = |a: &FComVerifier<F256b>, b: &FComVerifier<F82t>, c: &FComVerifier<F256b>, d: &FComVerifier<F256b>|
                [a.get_stats(), b.get_stats(), c.get_stats(), d.get_stats()].map(|s| s.num_vole_extensions_performed);
            let before = ext(&fcom_v_2, &fcom_v_3, &fcom_k, &fcom_k_delta);
            c_oprf_server(key, batch_size, &mut channel, &mut rng, bs, habits, encoding_dabits, &mut fcom_v_2, &mut fcom_v_3, &mut fcom_k, &mut fcom_k_delta);
            let after = ext(&fcom_v_2, &fcom_v_3, &fcom_k, &fcom_k_delta);
            let server = [0, 1, 2, 3].map(|i| after[i] - before[i]);
            let client = handle.join().unwrap();
            assert_eq!((client, server), ([0; 4], [0; 4]), "batch {}", batch_size);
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

        let mut inputs = Vec::new();
        for _ in 0..10{
            let input = F128b::random(&mut b_rng);
            inputs.push(input);
        }
        let mut rng = AesRng::from_seed(seed);
        let key = F256b::random(&mut rng);
        let batch_size = inputs.len();


        let expected_output = inputs.iter().map(|input| {
            let encoded_input = encode_input(input.clone(), generate_linear_code().0);
            w_prf_clear(key, encoded_input, &b)
        }).collect::<Vec<_>>();

        let (client, server) = UnixStream::pair().unwrap();
        let handle = std::thread::spawn(move || {
            let mut rng = AesRng::from_seed(seed);
            let reader = BufReader::new(client.try_clone().unwrap());
            let writer = BufWriter::new(client);
            let mut channel = Channel::new(reader, writer);

            let (habits, encoding_dabits, mut fcom_p_3, mut fcom_p_2, mut fcom_k, mut fcom_k_delta) = c_preprocess_client(&mut channel, &mut rng, batch_size);
            let out = c_oprf_client(inputs, &mut channel, &mut rng, bc, habits, encoding_dabits, &mut fcom_p_3, &mut fcom_p_2, &mut fcom_k, &mut fcom_k_delta);
                out
        });

        let reader = BufReader::new(server.try_clone().unwrap());
        let writer = BufWriter::new(server);
        let mut channel = Channel::new(reader, writer);

        let (habits, encoding_dabits, mut fcom_v_2, mut fcom_v_3, mut fcom_k, mut fcom_k_delta) = c_preprocess_server(&mut channel, &mut rng, batch_size, key);
        let _ = c_oprf_server(key, batch_size, &mut channel, &mut rng, bs, habits, encoding_dabits, &mut fcom_v_2, &mut fcom_v_3, &mut fcom_k, &mut fcom_k_delta);
            
        let fk_x = handle.join().unwrap();
            
            // Verify the output
        for j in 0..10{
            for i in 0..82{
                assert_eq!(fk_x[i + 82*j], expected_output[j][i], "Mismatch at index {}", i);
            }
        }

    }
}