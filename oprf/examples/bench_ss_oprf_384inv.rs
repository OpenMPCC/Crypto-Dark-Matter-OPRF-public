// As bench_ss_oprf, with the non-systematic input encoding at n = 384, followed by a field inversion.
use std::time::Instant;

use oprf::{matrix_util::generate_fixed_b_with_width, nonsystematic_encoding::{NonSystematicInversionEncoding384, NS_N}, preprocessing::{init_cdm_oprf_receiver_with_encoding, init_cdm_oprf_sender_with_encoding}, OPRF::OPRFSetting};
use rand::SeedableRng;
use scuttlebutt::{field::F128b, ring::FiniteRing, track_unix_channel_pair, AesRng};

fn main(){
    for i in 0..20{
        let (client, server) = track_unix_channel_pair();
        let batch_size = 1<<i;
        let (b, bc) = generate_fixed_b_with_width(NS_N);
        let bs = bc.clone();
        let b_client = b.clone();

        let handle = std::thread::spawn(move  || {
            let mut rng = AesRng::from_seed(Default::default());
            let mut channel = client;

            
            let mut inputs = Vec::new();
            for _ in 0..batch_size{
                let rand = F128b::random(&mut rng);
                inputs.push(rand);
            }
            let t_start = Instant::now();

            let mut cdmoprfreceiver = init_cdm_oprf_receiver_with_encoding::<NonSystematicInversionEncoding384, _, _>(&mut channel, &mut rng, inputs.len(), b_client, bc, OPRFSetting::SecretShareOutput);
            let time_pre = t_start.elapsed();
            let t_start = Instant::now();
            let fk_x = cdmoprfreceiver.oprf_client(inputs, &mut channel, &mut rng);
            
            let time = t_start.elapsed();
            print!("{}, {}, {},",time_pre.as_micros()/batch_size as u128, time.as_micros()/batch_size as u128, 1000.0*channel.kilobits_written()/batch_size as f64);
            return fk_x;
        });
        let mut rng = AesRng::from_seed(Default::default());
        let mut channel = server;
        
        let t_start = Instant::now();

        let mut cdmoprfsender = init_cdm_oprf_sender_with_encoding::<NonSystematicInversionEncoding384, _, _>(&mut channel, &mut rng, batch_size, b, bs, OPRFSetting::SecretShareOutput);
        let time_pre = t_start.elapsed();
        let t_start = Instant::now();
        cdmoprfsender.oprf_server(batch_size, &mut channel, &mut rng);
        let time = t_start.elapsed();

        let _ = handle.join().unwrap();
        
        println!("{}, {}, {},",time_pre.as_micros()/batch_size as u128, time.as_micros()/batch_size as u128, 1000.0*channel.kilobits_written()/batch_size as f64);
    }

}