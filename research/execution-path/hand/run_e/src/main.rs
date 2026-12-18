//! usage: run_e <fixture> <gpu|cpu>  — one JSON line per call on stdout (header first), a summary on stderr.
#![deny(warnings)]
#[allow(dead_code)]
#[path = "../../common/harness.rs"]
mod harness;
use harness::*;
use pipe::path::{CpuWhy, Record};

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let (fixture, mode) = (args[1].as_str(), args[2].as_str());
    let gpu = match mode {
        "gpu" => match block_on(pipe_gpu::Gpu::new()) {
            Ok(g) => Some(g),
            Err(e) => {
                eprintln!("no device: {e:?}");
                std::process::exit(2);
            }
        },
        "cpu" => None,
        m => panic!("unknown mode {m}"),
    };
    let adapter = gpu.as_ref().map(|g| g.adapter_info.clone()).unwrap_or_else(|| "none (CPU site named)".into());
    let runtime = if adapter.starts_with("TEST DOUBLE") { "double" } else if gpu.is_some() { "device" } else { "cpu" };
    let calls = calls();
    let p3_double = cfg!(feature = "p3_double");
    println!("{}", header(fixture, mode, runtime, &adapter, calls.len(), p3_double, pipe_gpu::STAGES));
    let (mut lean_bad, mut plain_diff, mut dev_err) = (0, 0, 0);
    for (i, (k, xs, want)) in calls.iter().enumerate() {
        let mut rec = Record::default();
        let (seen, same, claim) = match &gpu {
            Some(g) => {
                let t = block_on(pipe_gpu::normalize_traced(g, xs, *k, &mut rec));
                let p = block_on(pipe_gpu::normalize(g, xs, *k));
                let seen = match &t {
                    Ok(Ok(v)) => Seen::Ok(v.clone()),
                    Ok(Err(r)) => Seen::ModelErr(r.value),
                    Err(_) => Seen::DeviceErr,
                };
                (seen, t == p, "gpu")
            }
            None => {
                let t = pipe_cpu::normalize_traced(xs, *k, CpuWhy::CallerChose, &mut rec);
                let p = pipe_cpu::normalize(xs, *k);
                let seen = match &t {
                    Ok(v) => Seen::Ok(v.clone()),
                    Err(r) => Seen::ModelErr(r.value),
                };
                (seen, t == p, "cpu")
            }
        };
        plain_diff += usize::from(!same);
        match &seen {
            Seen::Ok(v) => lean_bad += usize::from(!matches_lean(&Ok(v.clone()), want)),
            Seen::ModelErr(e) => lean_bad += usize::from(!matches_lean(&Err(*e), want)),
            Seen::DeviceErr => dev_err += 1,
        }
        println!("{}", record_line(i, xs, &seen, claim, &rec.events));
    }
    eprintln!(
        "summary {fixture} {mode}: calls {}, lean mismatches {lean_bad} (device errors {dev_err} not compared), traced != untraced {plain_diff}, adapter {adapter}",
        calls.len()
    );
}
