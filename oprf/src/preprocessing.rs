use hd_quicksilver::homcom::{FComProver, FComVerifier};
use ocelot::svole::wykw::choose_lpn_parameters;
use rand::{CryptoRng, Rng};
use scuttlebutt::{field::{F82t, FiniteField, F3}, AbstractChannel};

use crate::{daBits_cnc_consistency::{candidate_client, candidate_server, get_bucket_size}, daBits_code_consistency::{code_candidate_client, code_candidate_server, CodeType}, dabits::{dabit_client, dabit_server, OPRFExtensionSharing}, input_encoding::{InputEncoding, SystematicEncoding256}, oprf_field::OprfField, vole_util::{lift_prover_vole, lift_sharing, lift_verifier_vole, weak_equality_first, weak_equality_second}, OPRF::{CDMOPRFReceiver, CDMOPRFSender, OPRFSetting}};


pub fn init_cdm_oprf_receiver<C: AbstractChannel, RNG: CryptoRng + Rng>(
    channel: &mut C,
    rng: &mut RNG,
    batch_size: usize,
    b: Vec<Vec<F3>>,
    b_tables: Vec<F3>,
    setting: OPRFSetting
) -> CDMOPRFReceiver{
    init_cdm_oprf_receiver_with_encoding::<SystematicEncoding256, _, _>(channel, rng, batch_size, b, b_tables, setting)
}

/// Preprocessing of the receiver for `batch_size` inputs encoded with `E`,
/// where `b` is the 82 x n matrix B over the field `E::Field` of n bits.
pub fn init_cdm_oprf_receiver_with_encoding<E: InputEncoding, C: AbstractChannel, RNG: CryptoRng + Rng>(
    channel: &mut C,
    rng: &mut RNG,
    batch_size: usize,
    b: Vec<Vec<F3>>,
    b_tables: Vec<F3>,
    setting: OPRFSetting
) -> CDMOPRFReceiver<E>
where u8: From<<E::Field as FiniteField>::PrimeField>
{
    let n = E::Field::BITS;
    let m = E::LA_BITS_PER_INPUT;
    assert_eq!(b[0].len(), n, "B must have one column per bit of the field");
    E::precompute();

    let f3_p_size: usize;
    let f3_v_size: usize;

    if setting == OPRFSetting::RevealOutput {
        let bucketing_cutoff = 1<<8;
        if batch_size < bucketing_cutoff{
            f3_p_size = 16+2;
            f3_v_size = 32+2
        }else{
            f3_p_size = 9+2;
            f3_v_size = 18+2;
        }

    } else {
        let bucketing_cutoff = 1<<8;
        if batch_size < bucketing_cutoff{
            f3_p_size = 32+2;
            f3_v_size = 32+2
        }else{
            f3_p_size = 18+2;
            f3_v_size = 18+2;
        }
    }


    let (lpn_setup_params, lpn_extend_params) = choose_lpn_parameters::<F82t>(batch_size*m*f3_v_size);
    let mut f3_v = FComVerifier::<F82t>::init(channel, rng, lpn_setup_params, lpn_extend_params).unwrap();
    let a = f3_v.extract_svole_receiver();

    let (lpn_setup_params, lpn_extend_params) = choose_lpn_parameters::<F82t>(batch_size*m*f3_p_size + batch_size*m*2);
    let mut f3_p = FComProver::<F82t>::init_from_previous_setup_receiver(channel, rng, lpn_setup_params, lpn_extend_params, a).unwrap();

    let (lpn_setup_params_f2, lpn_extend_params_f2) = choose_lpn_parameters::<E::Field>(batch_size*m*3 + batch_size*m*2);
    let mut f2_p = FComProver::<E::Field>::init_from_previous_setup_receiver(channel, rng, lpn_setup_params_f2, lpn_extend_params_f2, a).unwrap();
    
    let (lpn_setup_params_f2, lpn_extend_params_f2) = choose_lpn_parameters::<E::Field>(batch_size*m*2);
    let mut f2_v = FComVerifier::<E::Field>::init_from_previous_setup_receiver(channel, rng, lpn_setup_params_f2, lpn_extend_params_f2, a).unwrap();

    let (fcom_k_params, fcom_k_params_extend) = choose_lpn_parameters::<E::Field>(batch_size*n*2 + 2*n + E::online_fk_voles(batch_size));
    let mut fk = FComProver::<E::Field>::init_from_previous_setup_receiver(channel, rng, fcom_k_params, fcom_k_params_extend, a).unwrap();

    let (lpn_share_setup_params, lpn_share_extend_params) = choose_lpn_parameters::<E::Field>(batch_size*n);
    let mut fk_delta = FComProver::<E::Field>::init_from_previous_setup_receiver(channel, rng, lpn_share_setup_params, lpn_share_extend_params, a).unwrap();

    let mut da_bits = Vec::new();
    if n*batch_size > 1<<21{
        // chunks of whole inputs
        let chunk = (1<<20) / n * n;
        let iterations = (n*batch_size) / chunk;
        for i in 0..iterations{
            let mut output_size = chunk;
            if i == iterations -1 {
                output_size = n*batch_size - (iterations-1)*chunk;
            }
            let da_bits_part = dabit_client(
                output_size, 
                &mut f2_p,
                &mut f2_v,
                &mut f3_p,
                &mut f3_v,
                channel, 
                rng,
                setting);

            for j in 0..(output_size/n){
                let mut f3_parts = Vec::with_capacity(n);
                let (value, mac, key) = lift_sharing(n, j, &da_bits_part);
                for k in 0..n{
                    f3_parts.push( da_bits_part[k + j*n].1);
                }

                let extension_sharing = OPRFExtensionSharing(value, mac, key);
                da_bits.push((extension_sharing, f3_parts));
            }

        }
    }else{
        let da_bits_part = dabit_client(
            batch_size*n, 
            &mut f2_p,
            &mut f2_v,
            &mut f3_p,
            &mut f3_v,
            channel, 
            rng,
            setting);
        for j in 0..(batch_size*n/n){
            let mut f3_parts = Vec::with_capacity(n);
            let (value, mac, key) = lift_sharing(n, j, &da_bits_part);
            for k in 0..n{
                f3_parts.push( da_bits_part[k + j*n].1);
            }

            let extension_sharing = OPRFExtensionSharing(value, mac, key);
            da_bits.push((extension_sharing, f3_parts));
        }
    }

    let mut encoding_la_bits = (Vec::new(), Vec::new());
    if m*batch_size > 1<<21{
        let iterations = (m*batch_size) / (1<<20);
        for i in 0..iterations{
            let mut output_size = 1<<20;
            if i == iterations -1 {
                output_size = m*batch_size - (iterations-1)*(1<<20);
            }
            let encoding_part = code_candidate_client(
                output_size, 
                &mut f2_p,
                &mut f3_p,
                channel, 
                rng,
                &CodeType::Large);
            encoding_la_bits.0.extend(encoding_part.0);
            encoding_la_bits.1.extend(encoding_part.1);
        }
    } else if m*batch_size >= 1<<14 {
        let encoding_part = code_candidate_client(
            m*batch_size, 
            &mut f2_p,
            &mut f3_p,
            channel, 
            rng,
            &CodeType::Large);
        encoding_la_bits.0.extend(encoding_part.0);
        encoding_la_bits.1.extend(encoding_part.1);
    } else{
        let bucket_size = get_bucket_size(m*batch_size);
        let encoding_part = candidate_client((m*batch_size, bucket_size, 3), &mut f2_p, &mut f3_p, channel, rng);
        encoding_la_bits.0.extend(encoding_part.0);
        encoding_la_bits.1.extend(encoding_part.1);
    }

    let (value, mac_delta_0) = lift_prover_vole(&mut fk, channel, rng, n);
    let diff = value - f2_v.get_delta();
    channel.write_serializable(&diff).unwrap();
    channel.flush().unwrap();

    let mut k_key = lift_verifier_vole(&mut f2_v, channel, rng, n);
    let d: E::Field = channel.read_serializable().unwrap();
    k_key = k_key - f2_v.get_delta() * d;

    weak_equality_first(channel, rng, &mut [mac_delta_0 - k_key].into(), &mut f2_p).unwrap();

    // Reserve every VOLE that the online phase draws, so that no VOLE extension
    // runs online: the F2 cell check and the authenticated VOLE draw 2n from f2_p,
    // committing to the inputs and the authenticated VOLE 2n per input plus 2n
    // from fk, and the authenticated VOLE n per input plus n from fk_delta.
    f2_p.voles_reserve(channel, rng, 2*n).unwrap();
    fk.voles_reserve(channel, rng, 2*n*batch_size + 2*n + E::online_fk_voles(batch_size)).unwrap();
    fk_delta.voles_reserve(channel, rng, n*batch_size + n).unwrap();
    f3_p.voles_reserve(channel, rng, E::online_f3_voles(batch_size)).unwrap();

    CDMOPRFReceiver{f2_p, f3_p, f2_v, f3_v, fk, fk_delta, da_bits, encoding_la_bits, mac_delta_0, b, b_tables}
}


pub fn init_cdm_oprf_sender<C: AbstractChannel, RNG: CryptoRng + Rng>(
    channel: &mut C,
    rng: &mut RNG,
    batch_size: usize,
    b: Vec<Vec<F3>>,
    b_tables: Vec<F3>,
    setting: OPRFSetting
) -> CDMOPRFSender{
    init_cdm_oprf_sender_with_encoding::<SystematicEncoding256, _, _>(channel, rng, batch_size, b, b_tables, setting)
}

/// Preprocessing of the sender for `batch_size` inputs encoded with `E`,
/// where `b` is the 82 x n matrix B over the field `E::Field` of n bits.
pub fn init_cdm_oprf_sender_with_encoding<E: InputEncoding, C: AbstractChannel, RNG: CryptoRng + Rng>(
    channel: &mut C,
    rng: &mut RNG,
    batch_size: usize,
    b: Vec<Vec<F3>>,
    b_tables: Vec<F3>,
    setting: OPRFSetting
) -> CDMOPRFSender<E>
where u8: From<<E::Field as FiniteField>::PrimeField>
{
    let n = E::Field::BITS;
    let m = E::LA_BITS_PER_INPUT;
    assert_eq!(b[0].len(), n, "B must have one column per bit of the field");
    E::precompute();
    
    let f3_p_size: usize;
    let f3_v_size: usize;

    if setting == OPRFSetting::RevealOutput {
        let bucketing_cutoff = 1<<8;
        if batch_size < bucketing_cutoff{
            f3_p_size = 32+2;
            f3_v_size = 16+2
        }else{
            f3_p_size = 18+2;
            f3_v_size = 9+2;
        }

    } else {
        let bucketing_cutoff = 1<<8;
        if batch_size < bucketing_cutoff{
            f3_p_size = 32+2;
            f3_v_size = 32+2
        }else{
            f3_p_size = 18+2;
            f3_v_size = 18+2;
        }
    }

    let (lpn_setup_params, lpn_extend_params) = choose_lpn_parameters::<F82t>(batch_size*m*f3_p_size);
    let mut f3_p = FComProver::<F82t>::init(channel, rng, lpn_setup_params, lpn_extend_params).unwrap();
    let a = f3_p.extract_svole_sender();
    
    let (lpn_setup_params, lpn_extend_params) = choose_lpn_parameters::<F82t>(batch_size*m*f3_v_size + batch_size*m*2);
    let mut f3_v = FComVerifier::<F82t>::init_from_previous_setup_sender(channel, rng, lpn_setup_params, lpn_extend_params, a).unwrap();

    let (lpn_setup_params_f2, lpn_extend_params_f2) = choose_lpn_parameters::<E::Field>(batch_size*m*3 + batch_size*m*2);
    let mut f2_v = FComVerifier::<E::Field>::init_from_previous_setup_sender(channel, rng, lpn_setup_params_f2, lpn_extend_params_f2, a).unwrap();
    
    let (lpn_setup_params_f2, lpn_extend_params_f2) = choose_lpn_parameters::<E::Field>(batch_size*m*2);
    let mut f2_p = FComProver::<E::Field>::init_from_previous_setup_sender(channel, rng, lpn_setup_params_f2, lpn_extend_params_f2, a ).unwrap();

    let (fcom_k_params, fcom_k_params_extend) = choose_lpn_parameters::<E::Field>(batch_size*n*2 + 2*n + E::online_fk_voles(batch_size));
    let mut fk: FComVerifier<E::Field> = FComVerifier::<E::Field>::init_from_previous_setup_sender(channel, rng, fcom_k_params, fcom_k_params_extend, a).unwrap();

    let (lpn_share_setup_params, lpn_share_extend_params) = choose_lpn_parameters::<E::Field>(batch_size*n);
    let mut fk_delta = FComVerifier::<E::Field>::init_with_picked_delta_and_ot(channel, rng, lpn_share_setup_params, lpn_share_extend_params, fk.get_delta()* f2_v.get_delta(), a).unwrap();


    let mut da_bits = Vec::new();
    if n*batch_size > 1<<21{
        // chunks of whole inputs
        let chunk = (1<<20) / n * n;
        let iterations = (n*batch_size) / chunk;
        for i in 0..iterations{
            let mut output_size = chunk;
            if i == iterations -1 {
                output_size = n*batch_size - (iterations-1)*chunk;
            }
            let da_bits_part = dabit_server(
                output_size, 
                &mut f2_p,
                &mut f2_v,
                &mut f3_p,
                &mut f3_v,
                channel, 
                rng,
                setting);

            for j in 0..(output_size/n){
                let mut f3_parts = Vec::with_capacity(n);
                let (value, mac, key) = lift_sharing(n, j, &da_bits_part);
                for k in 0..n{
                    f3_parts.push( da_bits_part[k + j*n].1);
                }

                let extension_sharing = OPRFExtensionSharing(value, mac, key);
                da_bits.push((extension_sharing, f3_parts));
            }

        }
    }else{
        let da_bits_part = dabit_server(
            batch_size*n, 
            &mut f2_p,
            &mut f2_v,
            &mut f3_p,
            &mut f3_v,
            channel, 
            rng,
            setting);
        for j in 0..(batch_size*n/n){
            let mut f3_parts = Vec::with_capacity(n);
            let (value, mac, key) = lift_sharing(n, j, &da_bits_part);
            for k in 0..n{
                f3_parts.push( da_bits_part[k + j*n].1);
            }

            let extension_sharing = OPRFExtensionSharing(value, mac, key);
            da_bits.push((extension_sharing, f3_parts));
        }
    }

    let mut encoding_la_bits = (Vec::new(), Vec::new());
    if m*batch_size > 1<<21{
        let iterations = (m*batch_size) / (1<<20);
        for i in 0..iterations{
            let mut output_size = 1<<20;
            if i == iterations -1 {
                output_size = m*batch_size - (iterations-1)*(1<<20);
            }
            let encoding_part = code_candidate_server(
                output_size, 
                &mut f2_v,
                &mut f3_v,
                channel, 
                rng,
                &CodeType::Large);
            encoding_la_bits.0.extend(encoding_part.0);
            encoding_la_bits.1.extend(encoding_part.1);
        }
    } else if m*batch_size >= 1<<14{
        let encoding_part = code_candidate_server(
            m*batch_size, 
            &mut f2_v,
            &mut f3_v,
            channel, 
            rng,
            &CodeType::Large);
        encoding_la_bits.0.extend(encoding_part.0);
        encoding_la_bits.1.extend(encoding_part.1);
    }else{
        let bucket_size = get_bucket_size(m*batch_size);
        let encoding_part = candidate_server((m*batch_size, bucket_size, 3), &mut f2_v, &mut f3_v, channel, rng);
        encoding_la_bits.0.extend(encoding_part.0);
        encoding_la_bits.1.extend(encoding_part.1);
    }

    let mut key_delta_0 = lift_verifier_vole(&mut fk, channel, rng, n);
    let d: E::Field = channel.read_serializable().unwrap();
    key_delta_0 = key_delta_0 - fk.get_delta() * d;

    let (value, mac_k) = lift_prover_vole(&mut f2_p, channel, rng, n);
    let diff = value - fk.get_delta();
    channel.write_serializable(&diff).unwrap();
    channel.flush().unwrap();

    weak_equality_second(channel, rng, &mut [mac_k-key_delta_0].into(), &mut f2_v).unwrap();

    // Reserve every VOLE that the online phase draws; see init_cdm_oprf_receiver_with_encoding.
    f2_v.voles_reserve(channel, rng, 2*n).unwrap();
    fk.voles_reserve(channel, rng, 2*n*batch_size + 2*n + E::online_fk_voles(batch_size)).unwrap();
    fk_delta.voles_reserve(channel, rng, n*batch_size + n).unwrap();
    f3_v.voles_reserve(channel, rng, E::online_f3_voles(batch_size)).unwrap();

    let key = fk.get_delta();
    CDMOPRFSender{f2_p, f3_p, f2_v, f3_v, fk, fk_delta, da_bits, encoding_la_bits, key_delta_0, b, b_tables, key }
}