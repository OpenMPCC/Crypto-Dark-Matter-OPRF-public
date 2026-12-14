use std::u8;

use hd_quicksilver::{hd_quicksilver::{HDMacProver, HDMacVerifier, QSStateProver, QSStateVerifier}, homcom::{FComProver, FComVerifier, MacProver, MacVerifier}};
use rand::{CryptoRng, Rng, SeedableRng};
use scuttlebutt::{field::{polynomial::GeneralPolynomial, F128b, F256b, F64t, F82t, FiniteField, F2, F3}, ring::FiniteRing, AbstractChannel, AesRng};
use smallvec::smallvec;

use crate::{full_wPRF::{w_prf_client_commit_to_input, w_prf_server_commit_to_input}, oprf_field::OprfField, vole_util::{open_extension_mac_prover, open_extension_mac_verifier}};

/// An encoding of PRF inputs into the field of the weak PRF, with the
/// zero-knowledge check that the client's committed field elements are valid
/// encodings. The check consumes `LA_BITS_PER_INPUT` laBits per input: random
/// bits with MACs both in `Field` and in F82t, generated in preprocessing.
pub trait InputEncoding {
    /// Field of the weak PRF.
    type Field: OprfField;
    /// PRF input.
    type Input: Copy + Send + 'static;
    /// Number of laBits the input check consumes per input.
    const LA_BITS_PER_INPUT: usize;

    /// Number of VOLEs the input check draws from the F3 commitments (`f3_p`
    /// of the client, `f3_v` of the server) for a batch, which preprocessing
    /// reserves so that no VOLE extension runs online.
    fn online_f3_voles(_batch_size: usize) -> usize {
        0
    }

    /// Number of VOLEs the input check draws from the key VOLEs (`fk`) for a
    /// batch, beyond committing to the inputs, which preprocessing reserves.
    fn online_fk_voles(_batch_size: usize) -> usize {
        0
    }

    /// Input-independent public data of the encoding, computed in
    /// preprocessing so that the online phase does not pay for it.
    fn precompute() {}

    fn encode(inputs: &[Self::Input]) -> Vec<Self::Field>;

    /// Client side of the input check of the malicious protocol: commits to
    /// `encoded_inputs`, the encodings of `inputs`, with `fk` and proves that
    /// they are valid encodings. Returns the client's commitments.
    fn prove_encoded_input<C: AbstractChannel, RNG: CryptoRng + Rng>(
        inputs: &[Self::Input],
        encoded_inputs: &[Self::Field],
        la_bits: &(Vec<MacProver<Self::Field>>, Vec<MacProver<F82t>>),
        f2_p: &mut FComProver<Self::Field>,
        f3_p: &mut FComProver<F82t>,
        fk: &mut FComProver<Self::Field>,
        channel: &mut C,
        rng: &mut RNG,
    ) -> Vec<Self::Field>;

    /// Server side of the input check of the malicious protocol. Panics if
    /// the check fails, and returns the server's commitments otherwise.
    fn check_encoded_input<C: AbstractChannel, RNG: CryptoRng + Rng>(
        batch_size: usize,
        la_bits: &(Vec<MacVerifier<Self::Field>>, Vec<MacVerifier<F82t>>),
        f2_v: &mut FComVerifier<Self::Field>,
        f3_v: &mut FComVerifier<F82t>,
        fk: &mut FComVerifier<Self::Field>,
        channel: &mut C,
        rng: &mut RNG,
    ) -> Vec<Self::Field>;

    /// Client side of the input check of the half-malicious protocol, by
    /// default the same as for the malicious protocol.
    fn c_prove_encoded_input<C: AbstractChannel, RNG: CryptoRng + Rng>(
        inputs: &[Self::Input],
        encoded_inputs: &[Self::Field],
        la_bits: &(Vec<MacProver<Self::Field>>, Vec<MacProver<F82t>>),
        f2_p: &mut FComProver<Self::Field>,
        f3_p: &mut FComProver<F82t>,
        fk: &mut FComProver<Self::Field>,
        channel: &mut C,
        rng: &mut RNG,
    ) -> Vec<Self::Field> {
        Self::prove_encoded_input(inputs, encoded_inputs, la_bits, f2_p, f3_p, fk, channel, rng)
    }

    /// Server side of the input check of the half-malicious protocol, by
    /// default the same as for the malicious protocol.
    fn c_check_encoded_input<C: AbstractChannel, RNG: CryptoRng + Rng>(
        batch_size: usize,
        la_bits: &(Vec<MacVerifier<Self::Field>>, Vec<MacVerifier<F82t>>),
        f2_v: &mut FComVerifier<Self::Field>,
        f3_v: &mut FComVerifier<F82t>,
        fk: &mut FComVerifier<Self::Field>,
        channel: &mut C,
        rng: &mut RNG,
    ) -> Vec<Self::Field> {
        Self::check_encoded_input(batch_size, la_bits, f2_v, f3_v, fk, channel, rng)
    }
}

/// Client side of the start of an input check: commits to `encoded_inputs`
/// with `fk`, then opens each of them masked by the first `F::BITS` of its
/// `stride` laBits. Returns the commitments and the opened masked values.
pub(crate) fn open_masked_encodings_client<F: OprfField, C: AbstractChannel, RNG: CryptoRng + Rng>(
    encoded_inputs: &[F],
    dabits_2: &[MacProver<F>],
    stride: usize,
    fk: &mut FComProver<F>,
    channel: &mut C,
    rng: &mut RNG,
) -> (Vec<F>, Vec<F>)
where u8: From<<F as FiniteField>::PrimeField>
{
    let (n, batch_size) = (F::BITS, encoded_inputs.len());
    let coms = w_prf_client_commit_to_input(encoded_inputs, batch_size, channel, rng, fk);
    let diff = channel.read_serializable::<F>().unwrap();

    let mut c_to_open = Vec::with_capacity(batch_size);
    let mut c_macs = Vec::with_capacity(batch_size);
    for j in 0..batch_size {
        let bit = |i: usize| F2::try_from(u8::from(dabits_2[i + j*stride].value())).unwrap();
        let mut value = F::from(bit(0));
        let mut mac = dabits_2[j*stride].mac() + diff.mul_bit(bit(0));
        let mut pow = F::ONE;
        for i in 1..n {
            pow.mul_alpha();
            value += pow.mul_bit(bit(i));
            mac += (dabits_2[i + j*stride].mac() + diff.mul_bit(bit(i))).mul_alpha_pow(i);
        }
        c_to_open.push(value + encoded_inputs[j]);
        c_macs.push(mac + coms[j]);
    }
    open_extension_mac_prover(channel, &c_to_open, &c_macs).unwrap();
    (coms, c_to_open)
}

/// Server side of `open_masked_encodings_client`. Returns the commitments and
/// the opened masked values.
pub(crate) fn open_masked_encodings_server<F: OprfField, C: AbstractChannel, RNG: CryptoRng + Rng>(
    batch_size: usize,
    dabits_2: &[MacVerifier<F>],
    stride: usize,
    f2_v: &FComVerifier<F>,
    fk: &mut FComVerifier<F>,
    channel: &mut C,
    rng: &mut RNG,
) -> (Vec<F>, Vec<F>) {
    let n = F::BITS;
    let coms = w_prf_server_commit_to_input(batch_size, channel, rng, fk);

    // Change Delta of commitment
    let diff = f2_v.get_delta() - fk.get_delta();
    channel.write_serializable(&diff).unwrap();
    channel.flush().unwrap();

    let mut c_keys = Vec::with_capacity(batch_size);
    for j in 0..batch_size {
        let mut key = dabits_2[j*stride].mac();
        for i in 1..n {
            key += dabits_2[i + j*stride].mac().mul_alpha_pow(i);
        }
        c_keys.push(key + coms[j]);
    }
    let mut c_values = Vec::with_capacity(batch_size);
    open_extension_mac_verifier(channel, &c_keys, fk.get_delta(), &mut c_values).unwrap();
    (coms, c_values)
}

/// Client side of the systematic input check, after the encodings have been
/// opened masked by laBits: `c_to_open[j]` is the encoding of input j XOR the
/// first 256 of its `stride` laBits. Proves the parity check, the tail and
/// that every parity cell is valid.
pub(crate) fn check_systematic_bits_client<C: AbstractChannel, RNG: CryptoRng + Rng>(
    c_to_open: &[F256b],
    la_bits: &(Vec<MacProver<F256b>>, Vec<MacProver<F82t>>),
    n: usize,
    f2_p: &mut FComProver<F256b>,
    f3_p: &mut FComProver<F82t>,
    channel: &mut C,
    rng: &mut RNG,
) {
    let (_, gadget, h) = *linear_code();
    let batch_size = c_to_open.len();
    let (dabits_2, dabits_3) = la_bits;
    
    // Convert mac to F3 and apply gadget & H
    let mut check_macs = Vec::with_capacity(batch_size);
    let mut cell_triples = Vec::with_capacity(batch_size * (N_PRIME - D));
    let mut c_bit_string = [F3::ZERO; 256];
    for j in 0..batch_size{
        let mut mac_f3 = Vec::with_capacity(254);

        for i in 0..256{
            c_bit_string[i] = F3{msb: 0, lsb: c_to_open[j].bit(i)};
        }
    
        // Convert to F3
        for i in 254..256{
            let dabit3_i = dabits_3[i+j*n];
            let c_i = c_bit_string[i];
            let mac = dabit3_i.mac() + c_i * dabit3_i.mac();
            let mac = MacProver::new(F3::ONE, mac);
            let mac = f3_p.affine_add_cst(F3::ONE + F3::ONE, mac);
            check_macs.push(mac);
        }
    
        for i in 0..254{
            let dabit3_i = dabits_3[i+j*n];
            let c_i = c_bit_string[i];
    
    
            let mac = dabit3_i.mac() + c_i * dabit3_i.mac();
            mac_f3.push(mac);
        }
    

        // each parity cell must be valid: b0 * b1 = 0, proved on the F2
        // MACs of the same bits, where multiplication is much cheaper
        for i in 0..(N_PRIME - D){
            let (b0, b1) = parity_cell(i);
            cell_triples.push((
                f2_p.affine_add_cst(coefficient_bit(&c_to_open[j], b0), dabits_2[b0 + j*n]),
                f2_p.affine_add_cst(coefficient_bit(&c_to_open[j], b1), dabits_2[b1 + j*n]),
                MacProver::new(F2::ZERO, F256b::ZERO),
            ));
        }

        // apply gadget
        let gadget_out = apply_gadget(mac_f3.try_into().unwrap(), gadget);

        // apply H
        let check_matrix: [F82t; 63] = apply_parity_check_matrix_f82t(gadget_out, h);
        for i in 0..63{
            check_macs.push(MacProver::new(F3::ZERO,check_matrix[i]));
        }


    }

    f3_p.check_zero(channel, &check_macs).unwrap();
    drop(check_macs);
    f2_p.quicksilver_check_multiply(channel, rng, &cell_triples).unwrap();
}

/// Server side of `check_systematic_bits_client`. Panics if the check fails.
pub(crate) fn check_systematic_bits_server<C: AbstractChannel, RNG: CryptoRng + Rng>(
    c_values: &[F256b],
    la_bits: &(Vec<MacVerifier<F256b>>, Vec<MacVerifier<F82t>>),
    n: usize,
    f2_v: &mut FComVerifier<F256b>,
    f3_v: &mut FComVerifier<F82t>,
    channel: &mut C,
    rng: &mut RNG,
) {
    let (_, gadget, h) = *linear_code();
    let batch_size = c_values.len();
    let (dabits_2, dabits_3) = la_bits;
    
    // Convert mac to F3 and apply gadget & H
    let mut check_macs = Vec::with_capacity(batch_size);
    let mut cell_triples = Vec::with_capacity(batch_size * (N_PRIME - D));
    let mut c_bit_string = [F3::ZERO; 256];
    for j in 0..batch_size{
        let mut mac_f3 = Vec::with_capacity(254);

        for i in 0..256{
            c_bit_string[i] = F3{msb: 0, lsb: c_values[j].bit(i)};
        }
        // Convert to F3
        for i in 254..256{
            let dabit3_i = dabits_3[i+j*n];
            let c_i = c_bit_string[i];
    
            let mac = -(c_i*f3_v.get_delta()) + dabit3_i.mac() + c_i * dabit3_i.mac();
            let mac = MacVerifier::new(mac);
            let mac = f3_v.affine_add_cst(F3::ONE + F3::ONE, mac);
            check_macs.push(mac);
        }
    
        for i in 0..254{
            let dabit3_i = dabits_3[i+j*n];
            let c_i = c_bit_string[i];
    
            let mac = -(c_i*f3_v.get_delta()) + dabit3_i.mac() + c_i * dabit3_i.mac();
            mac_f3.push(mac);
        }


        // each parity cell must be valid: b0 * b1 = 0, proved on the F2
        // MACs of the same bits, where multiplication is much cheaper
        for i in 0..(N_PRIME - D){
            let (b0, b1) = parity_cell(i);
            cell_triples.push((
                f2_v.affine_add_cst(coefficient_bit(&c_values[j], b0), dabits_2[b0 + j*n]),
                f2_v.affine_add_cst(coefficient_bit(&c_values[j], b1), dabits_2[b1 + j*n]),
                MacVerifier::new(F256b::ZERO),
            ));
        }

        // apply gadget
        let gadget_out = apply_gadget(mac_f3.try_into().unwrap(), gadget);
    
        // apply H
        let check_matrix: [F82t; 63] = apply_parity_check_matrix_f82t(gadget_out, h);
        for i in 0..63{
            check_macs.push(MacVerifier::new(check_matrix[i]));
        }
    }
    
    f3_v.check_zero(channel, rng, &check_macs).unwrap();
    drop(check_macs);
    f2_v.quicksilver_check_multiply(channel, rng, &cell_triples).unwrap();
}

/// The systematic encoding x || b1(z) || b0(z) || 1 || 1 of `encode_input`
/// into F256b. The check applies the gadget and the parity check matrix H
/// to the F82t MACs of the bits, and proves b0 * b1 = 0 for every parity cell.
pub struct SystematicEncoding256;

impl InputEncoding for SystematicEncoding256 {
    type Field = F256b;
    type Input = F128b;
    const LA_BITS_PER_INPUT: usize = 256;

    fn encode(inputs: &[F128b]) -> Vec<F256b> {
        let (g, _, _) = *linear_code();
        let mut encoded_inputs = Vec::with_capacity(inputs.len());
        for i in inputs{
            let encoded = encode_input(*i, g);
            encoded_inputs.push(encoded);
        }
        encoded_inputs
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
        let n = Self::LA_BITS_PER_INPUT;
        let (dabits_2, _) = la_bits;
        
        let (coms, c_to_open) = open_masked_encodings_client(encoded_inputs, dabits_2, n, fk, channel, rng);
        check_systematic_bits_client(&c_to_open, la_bits, n, f2_p, f3_p, channel, rng);
        coms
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
        let n = Self::LA_BITS_PER_INPUT;
        let (dabits_2, _) = la_bits;
        
        let (coms, c_values) = open_masked_encodings_server(batch_size, dabits_2, n, f2_v, fk, channel, rng);
        check_systematic_bits_server(&c_values, la_bits, n, f2_v, f3_v, channel, rng);
        coms
    }
}

pub const D: usize = 128;
pub const N_PRIME: usize = 128 + 63;

/// Lays out x || b1(z) || b0(z), where z = 2*b1(z) + b0(z) are the parities.
pub fn decompose(input: [F3; N_PRIME]) -> [F2; D + 2*(N_PRIME-D)]{
    let mut decompose = [F2::ZERO; D + 2*(N_PRIME-D)];
    for i in 0..D {
        let u8_value: u8 = input[i].into();
        decompose[i] = F2::try_from(u8_value).unwrap();
    }
    for i in 0..(N_PRIME - D) {
        let u8_value: u8 = input[D + i].into();
        decompose[D + i] = F2::try_from((u8_value >> 1) & 1).unwrap();
        decompose[N_PRIME + i] = F2::try_from(u8_value & 1).unwrap();
    }
    decompose
}

/// Positions of the two bits of parity cell `i` in the output of `decompose`,
/// which are also their coefficients of alpha in an encoded input.
/// A valid cell is (0, 0), (1, 0) or (0, 1); the gadget maps the invalid cell
/// (1, 1) to 2 + 1 = 0, so the input check must also prove b0 * b1 = 0.
pub fn parity_cell(i: usize) -> (usize, usize) {
    (D + i, N_PRIME + i)
}

/// Coefficient of alpha^p in `y`.
pub fn coefficient_bit<F: OprfField>(y: &F, p: usize) -> F2 {
    F2::try_from(y.bit(p)).unwrap()
}

/// Rearranges x || b1 || b0 into 0^D || b1 || x || b0, so that row i of the
/// gadget weighs entry i by 2 and entry N_PRIME + i by 1.
fn extend_for_gadget<T: FiniteRing + Copy>(input: &[T; D + 2*(N_PRIME-D)]) -> [T; 2*N_PRIME] {
    let mut extended_input = [T::ZERO; 2*N_PRIME];
    extended_input[D..N_PRIME].copy_from_slice(&input[D..N_PRIME]);
    extended_input[N_PRIME..N_PRIME + D].copy_from_slice(&input[..D]);
    extended_input[N_PRIME + D..].copy_from_slice(&input[N_PRIME..]);
    extended_input
}

pub fn apply_gadget_convert<Fb: FiniteRing, Fp: FiniteRing>(input: [Fb; D + 2*(N_PRIME-D)], gadget: [[Fp; 2*(N_PRIME)]; N_PRIME])
-> [Fp; N_PRIME]
where 
    Fb: Into<u8>,
    Fp: TryFrom<u8>,
{
    let mut output = [Fp::ZERO; N_PRIME];
    let extended_input = extend_for_gadget(&input);

    for i in 0..N_PRIME{
        let mut value_i = Fp::ZERO;
        let g_2 = gadget[i][i];
        let g_1 = gadget[i][i+N_PRIME];
        let input_2: u8 = extended_input[i].into();
        let input_1: u8 = extended_input[i+N_PRIME].into();
        let conversion_2 = Fp::try_from(input_2);
        match conversion_2 {
            Ok(value) => value_i += g_2 * value,
            Err(_) => panic!("Failed to convert input_j to Fp"),
        }
        let conversion_1 = Fp::try_from(input_1);
        match conversion_1 {
            Ok(value) => value_i += g_1 * value,
            Err(_) => panic!("Failed to convert input_j to Fp"),
        }
        output[i] = value_i;
    }

    output
}

pub fn apply_gadget<F: FiniteField>(input: [F; D + 2*(N_PRIME-D)], gadget: [[F3; 2*(N_PRIME)]; N_PRIME])
-> [F; N_PRIME]
where scuttlebutt::field::F3: std::ops::Mul<F, Output = F>
{
    let mut output = [F::ZERO; N_PRIME];
    let extended_input = extend_for_gadget(&input);

    for i in 0..N_PRIME{
        let g_2 = gadget[i][i];
        let g_1 = gadget[i][i+N_PRIME];
        let mut value_i = g_2 * extended_input[i];
        value_i += g_1 * extended_input[i+N_PRIME];
        output[i] = value_i;
    }
    output
}

pub fn apply_parity_check_matrix_f64t(input: [F64t; N_PRIME], h:[[F3; N_PRIME]; N_PRIME-D]) 
-> [F64t; N_PRIME-D] 
{
    let mut output = [F64t::ZERO; N_PRIME - D];
    for i in 0..(N_PRIME - D){
        let h_arr: [F3; D] = h[i][0..D].try_into().unwrap();
        let mut value_i = F64t::compute_vector(h_arr, &input.to_vec());
        value_i += input[i+D];
        output[i] = value_i;
    }
    output
}

pub fn apply_parity_check_matrix_f82t(input: [F82t; N_PRIME], h:[[F3; N_PRIME]; N_PRIME-D]) 
-> [F82t; N_PRIME-D] 
{
    let mut output = [F82t::ZERO; N_PRIME - D];
    for i in 0..(N_PRIME - D){
        let h_arr: [F3; D] = h[i][0..D].try_into().unwrap();
        let mut value_i = F82t::compute_vector(h_arr, &input.to_vec());
        value_i += input[i+D];
        output[i] = value_i;
    }
    output
}

pub fn apply_parity_check_matrix<F: FiniteField>(input: [F; N_PRIME], h:[[F3; N_PRIME]; N_PRIME-D]) 
-> [F; N_PRIME-D] 
where scuttlebutt::field::F3: std::ops::Mul<F, Output = F>
{
    let mut output = [F::ZERO; N_PRIME - D];
    for i in 0..(N_PRIME - D){
        let mut value_i = F::ZERO;
        for j in 0..D{
            let h_ij = h[i][j];
            value_i += h_ij * input[j];
        }
        value_i += input[i+D];
        output[i] = value_i;
    }
    output
}

pub fn encode_input(input: F128b, g: [[F3; D]; N_PRIME]) -> F256b{
    //apply G
    let mut gx = Vec::with_capacity(N_PRIME);
    let input:u128 = input.into();
    for i in 0..D{
        let input_i = ((input >> i) & 1) as u8;
        let value = F3{msb: 0, lsb: input_i};
        gx.push(value);
    }
    for i in D..N_PRIME{
        let mut value_i = F3::ZERO;
        for j in 0..D{
            let g_ij = g[i][j];
            let input_j = ((input >> j) & 1) as u8;
            value_i += g_ij * F3{msb: 0, lsb: input_j};
        }
        gx.push(value_i);
    }

    // Decompose last n'-d coordinate of Gx
    let decompose = decompose(gx.try_into().unwrap());
    let mut decompose_vec = decompose.to_vec();
    decompose_vec.push(F2::ONE); // Append 1 for security
    decompose_vec.push(F2::ONE); // Append 1 to match d+2*(n' - d) + 2 = power of 2
    assert_eq!(decompose_vec.len(), 256);

    // Convert into F256b, entry k being the coefficient of alpha^k
    F256b::from_bits(&decompose_vec)
}

/// The public systematic code `generate_linear_code()`, generated once.
pub fn linear_code() -> &'static ([[F3; 128]; 128+63], [[F3; 2*(128+63)]; 128 + 63], [[F3; 128+63]; 63]) {
    static CODE: std::sync::OnceLock<([[F3; 128]; 128+63], [[F3; 2*(128+63)]; 128 + 63], [[F3; 128+63]; 63])> = std::sync::OnceLock::new();
    CODE.get_or_init(generate_linear_code)
}

pub fn generate_linear_code() -> 
([[F3; 128]; 128+63], [[F3; 2*(128+63)]; 128 + 63], [[F3; 128+63]; 63]) {
    let mut g = [[F3::ZERO; 128]; 128 + 63];
    let mut h = [[F3::ZERO; 128 + 63]; 63];
    let mut g_gadget = [[F3::ZERO; 2*(128+63)]; 128 + 63];
    let mut rng = AesRng::from_seed(Default::default());
    for i in 0..128{
        g[i][i] = F3::ONE;
    }
    for i in 128..(128+63){
        for j in 0..128{
            let value = F3::random(&mut rng);
            g[i][j] = value;
            h[i-128][j] = -value;
        }
    }
    for i in 0..63 {
        h[i][i+128] = F3::ONE;
    }
    
    for i in 0..(128+63){
        g_gadget[i][i] = F3::ONE+F3::ONE;
        g_gadget[i][i+128+63] = F3::ONE;
    }
    
    (g, g_gadget, h)
}

#[cfg(test)]
mod test{
    use rand::SeedableRng;
    use scuttlebutt::{field::{F128b, F3}, AesRng, Block};
    use super::*;

    #[test]
    fn test_generator(){
        let (g, gadget, h) = generate_linear_code();
        for i in 0..128{
            let mut sum = 0;
            for j in 0..128{
                sum += u8::from(g[i][j]);
            }
            assert_eq!(sum, 1, "Row {} of G should sum to 1", i);
        }
        for i in 128..(128+63){
            let mut sum = 0;
            for j in 0..128{
                sum += u8::from(g[i][j]);
            }
            assert!(sum > 0, "Row {} of G should sum to more than 0 with 2^{{-128}} probability", i);
        }

        for i in 0..63{
            let mut sum = 0;
            for j in 0..63{
                sum  += u8::from(h[i][j+128]);
            }
            assert_eq!(sum, 1, "Row {} the last (N' - D) of H should sum to 1", i);
        }

        for i in 0..(128+63){
            let mut sum = 0;
            for j in 0..2*(128+63){
                sum += u8::from(gadget[i][j]);
            }
            assert_eq!(sum, 3, "Row {} of gadget should sum to 3", i);
        }
    }

    #[test]
    fn test_decompose_gadget(){
        let seed = Block::from([0; 16]);
        let mut rng = AesRng::from_seed(seed);
        let mut input = [F3::ZERO; N_PRIME];
        for i in 0..D/2 {
            input[i] = F3::ONE;
            input[i+1] = F3::ZERO;
        }
        for i in D..N_PRIME{
            input[i] = F3::random(&mut rng);
        }

        let decompose = decompose(input);
        assert_eq!(decompose.len(), D + 2*(N_PRIME - D));

        let (_, g_gadget, _) = generate_linear_code();

        let output = apply_gadget_convert(decompose, g_gadget);
        assert_eq!(output.len(), N_PRIME);
        for i in 0..D {
            assert_eq!(output[i], input[i], "Output at index {} should match input", i);
        }

    }

    #[test]
    fn test_parity_cell(){
        let mut rng = AesRng::from_seed(Block::from([0; 16]));
        let (g, _, _) = generate_linear_code();
        for _ in 0..25{
            let input = F128b::random(&mut rng);
            let encoded = encode_input(input, g);
            let x: u128 = input.into();
            // encoded input is x || b1(z) || b0(z) || 1 || 1, entry k at alpha^k
            for i in 0..D{
                assert_eq!(coefficient_bit(&encoded, i), F2::try_from(((x >> i) & 1) as u8).unwrap(), "Input bit {}", i);
            }
            assert_eq!(coefficient_bit(&encoded, 254), F2::ONE);
            assert_eq!(coefficient_bit(&encoded, 255), F2::ONE);
            for i in 0..(N_PRIME - D){
                let mut z = F3::ZERO;
                for j in 0..D{
                    z += g[D + i][j] * F3{msb: 0, lsb: ((x >> j) & 1) as u8};
                }
                let z: u8 = z.into();
                let (b0, b1) = parity_cell(i);
                assert_eq!(coefficient_bit(&encoded, b0), F2::try_from((z >> 1) & 1).unwrap(), "First bit of cell {}", i);
                assert_eq!(coefficient_bit(&encoded, b1), F2::try_from(z & 1).unwrap(), "Second bit of cell {}", i);
            }
        }
    }

    #[test]
    fn test_parity_check(){
        let seed = Block::from([0; 16]);
        let mut rng = AesRng::from_seed(seed);
        let (g, g_gadget, h) = generate_linear_code();

        for _ in 0..25{
            let input = F128b::random(&mut rng);
            let encoded = encode_input(input, g);
            let mut decomp_encoded = [F2::ZERO; D + 2*(N_PRIME - D)];
            for i in 0..(D + 2*(N_PRIME - D)) {
                decomp_encoded[i] = coefficient_bit(&encoded, i);
            }

            let gadget = apply_gadget_convert(decomp_encoded, g_gadget);
            let parity_check = apply_parity_check_matrix(gadget, h);

            for i in 0..(N_PRIME - D) {
                assert_eq!(parity_check[i], F3::ZERO, "Parity check failed at index {}", i);
            }
    }
        
    }
}

/// Client side of the proof that u * w = 1 for every pair of committed key
/// VOLE values (MACs `coms_u`, `coms_w`), with one degree-2 QuickSilver check
/// whose challenge the server picks. An honest client has u = w^-1; tests
/// pass others.
pub(crate) fn prove_inverse<F: OprfField, C: AbstractChannel, RNG: CryptoRng + Rng>(
    u: &[F],
    coms_u: &[F],
    w: &[F],
    coms_w: &[F],
    fk: &mut FComProver<F>,
    channel: &mut C,
    rng: &mut RNG,
) {
    let chi: F = channel.read_serializable().unwrap();
    let mut qs_prover = QSStateProver::<F, 2>::init_with_chi(chi);
    for j in 0..u.len() {
        let mut hu: HDMacProver<F, 2> = HDMacProver{poly: GeneralPolynomial{constant: -coms_u[j], coefficients: smallvec![u[j]]}, qs_degree: 1};
        let hw: HDMacProver<F, 2> = HDMacProver{poly: GeneralPolynomial{constant: -coms_w[j], coefficients: smallvec![w[j]]}, qs_degree: 1};
        hu.mul_assign(&hw);
        hu.sub_assign_constant(F::ONE);
        // A cheating client (in tests) commits to u != w^-1 and sends the
        // polynomial without its nonzero leading term u*w - 1, which the
        // verifier must catch; QSStateProver::check_zero refuses it as is.
        #[cfg(test)]
        if hu.value() != F::ZERO {
            let degree = hu.qs_degree;
            hu.poly[degree] = F::ZERO;
        }
        qs_prover.check_zero(&hu);
    }
    qs_prover.finalize(channel, rng, fk).unwrap();
}

/// Server side of `prove_inverse`; panics if the proof does not verify.
pub(crate) fn check_inverse<F: OprfField, C: AbstractChannel, RNG: CryptoRng + Rng>(
    coms_u: &[F],
    coms_w: &[F],
    fk: &mut FComVerifier<F>,
    channel: &mut C,
    rng: &mut RNG,
) {
    let delta = fk.get_delta();
    let chi = F::random(rng);
    channel.write_serializable(&chi).unwrap();
    channel.flush().unwrap();
    let mut qs_verifier = QSStateVerifier::<F>::init_with_delta_and_chi(delta, chi);
    for j in 0..coms_u.len() {
        let mut hu: HDMacVerifier<F> = HDMacVerifier{mac: -coms_u[j], qs_degree: 1};
        let hw: HDMacVerifier<F> = HDMacVerifier{mac: -coms_w[j], qs_degree: 1};
        hu.mul_assign(&hw);
        hu.sub_assign_constant(delta, F::ONE);
        qs_verifier.check_zero(&hu);
    }
    // finalize_and_verify returns Ok(false) when the proof does not verify
    assert!(qs_verifier.finalize_and_verify::<C, RNG, 2>(channel, rng, fk).unwrap(), "inversion check failed");
}
