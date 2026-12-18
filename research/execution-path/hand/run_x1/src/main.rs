//! usage: run_x1 <fixture> <device|none>  — one JSON line per call on stdout (header first), a summary on stderr.
//! `device`: X1's "device if any" (`Some(&gpu)`); `none`: X1's "no device given" (`None`).
#![deny(warnings)]
#[allow(dead_code)]
#[path = "../../common/harness.rs"]
mod harness;
use harness::*;
use pipe::path::Record;

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let (fixture, mode) = (args[1].as_str(), args[2].as_str());
    let gpu = match mode {
        "device" => match pipe::Gpu::new() {
            Ok(g) => Some(g),
            Err(e) => {
                eprintln!("no device: {e:?}");
                std::process::exit(2);
            }
        },
        "none" => None,
        m => panic!("unknown mode {m}"),
    };
    let adapter = gpu.as_ref().map(|g| g.adapter_info.clone()).unwrap_or_else(|| "none (no device given)".into());
    let runtime = if adapter.starts_with("TEST DOUBLE") { "double" } else if gpu.is_some() { "device" } else { "none" };
    let calls = calls();
    let p3_double = cfg!(feature = "p3_double");
    // the compiled crate's stage names, read from its WGSL (X1's crate has no STAGES constant)
    let stages: Vec<&str> = include_str!("../../pipe/kernel.wgsl")
        .lines()
        .filter_map(|l| l.strip_prefix("fn ").and_then(|r| r.split('(').next()))
        .filter(|n| n.starts_with("stage_"))
        .collect();
    println!("{}", header(fixture, mode, runtime, &adapter, calls.len(), p3_double, &stages));
    let (mut lean_bad, mut plain_diff) = (0, 0);
    let mut ran = std::collections::BTreeMap::new();
    for (i, (k, xs, want)) in calls.iter().enumerate() {
        let mut rec = Record::default();
        let (t, how) = pipe::normalize_traced(gpu.as_ref(), xs, *k, &mut rec);
        let (p, how_plain) = pipe::normalize(gpu.as_ref(), xs, *k);
        plain_diff += usize::from(t != p || how != how_plain);
        lean_bad += usize::from(!matches_lean(&t, want));
        let claim = match &how {
            pipe::gpu::Ran::Gpu => "gpu",
            pipe::gpu::Ran::CpuNoDevice => "cpu:no_device",
            pipe::gpu::Ran::CpuAfterGpuError(_) => "cpu:after_gpu_error",
        };
        *ran.entry(claim).or_insert(0) += 1;
        let seen = match &t {
            Ok(v) => Seen::Ok(v.clone()),
            Err(e) => Seen::ModelErr(*e),
        };
        println!("{}", record_line(i, xs, &seen, claim, &rec.events));
    }
    eprintln!(
        "summary {fixture} {mode}: calls {}, lean mismatches {lean_bad}, traced != untraced {plain_diff}, Ran labels {ran:?}, adapter {adapter}",
        calls.len()
    );
}
