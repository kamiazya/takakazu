//! usage: bench [trials] [min_ms]  — ns per call, median of trials, for E1's original CPU root and P3's roots.
#![deny(warnings)]
#[allow(dead_code)]
#[path = "../../common/harness.rs"]
mod harness;
use harness::{block_on, calls};
use pipe::path::{CpuWhy, Record};
use std::hint::black_box;
use std::time::Instant;

type Run<'a> = Box<dyn Fn(&[u32], u32) -> usize + 'a>;

fn time(f: &Run, set: &[(u32, Vec<u32>)], min_ms: u128) -> f64 {
    let mut reps = 0u64;
    let t = Instant::now();
    while t.elapsed().as_millis() < min_ms {
        for (k, xs) in set {
            black_box(f(black_box(xs), black_box(*k)));
        }
        reps += 1;
    }
    t.elapsed().as_nanos() as f64 / (reps as f64 * set.len() as f64)
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    let trials: usize = a.get(1).map_or(7, |s| s.parse().unwrap());
    let min_ms: u128 = a.get(2).map_or(300, |s| s.parse().unwrap());
    let gpu = block_on(pipe_gpu::Gpu::new()).unwrap();
    let all: Vec<(u32, Vec<u32>)> = calls().into_iter().map(|(k, xs, _)| (k, xs)).collect();
    let small: Vec<(u32, Vec<u32>)> = all[..all.len() - 1].to_vec();
    let g = &gpu;
    let rows: Vec<(&str, Run)> = vec![
        ("e1 pipe_cpu::normalize (baseline)", Box::new(|xs, k| pipe_cpu_e1::normalize(xs, k).map_or(0, |v| v.len()))),
        ("p3 pipe_cpu::normalize (untraced)", Box::new(|xs, k| pipe_cpu::normalize(xs, k).map_or(0, |v| v.len()))),
        ("p3 pipe_cpu::normalize_traced (Record)", Box::new(|xs, k| {
            let mut r = Record::default();
            let n = pipe_cpu::normalize_traced(xs, k, CpuWhy::CallerChose, &mut r).map_or(0, |v| v.len());
            n + black_box(r.events.len())
        })),
        ("p3 pipe_gpu::normalize (untraced, TEST DOUBLE)", Box::new(move |xs, k| {
            block_on(pipe_gpu::normalize(g, xs, k)).map_or(0, |r| r.map_or(0, |v| v.len()))
        })),
        ("p3 pipe_gpu::normalize_traced (Record, TEST DOUBLE)", Box::new(move |xs, k| {
            let mut r = Record::default();
            let n = block_on(pipe_gpu::normalize_traced(g, xs, k, &mut r)).map_or(0, |r| r.map_or(0, |v| v.len()));
            n + black_box(r.events.len())
        })),
    ];
    for (set_name, set) in [("all 308 calls", &all), ("307 small calls", &small)] {
        let mut res: Vec<Vec<f64>> = vec![Vec::new(); rows.len()];
        for t in 0..trials {
            for j in 0..rows.len() {
                let i = (j + t) % rows.len(); // rotate the order between trials
                res[i].push(time(&rows[i].1, set, min_ms));
            }
        }
        println!("== {set_name}: ns/call, median of {trials} trials [min, max]");
        for (i, (name, _)) in rows.iter().enumerate() {
            let mut v = res[i].clone();
            v.sort_by(|a, b| a.partial_cmp(b).unwrap());
            println!("{name}\t{:.1}\t[{:.1}, {:.1}]", v[v.len() / 2], v[0], v[v.len() - 1]);
        }
    }
}
