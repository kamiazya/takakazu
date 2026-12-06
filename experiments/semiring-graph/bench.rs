//! Timing of PREREGISTRATION.md, section 10 (H12): one pseudo-random graph, n = 2^10, m = 2^12,
//! weights in 0..1000, source 0, k = n - 1 rounds. Realizations: Boolean BFS (bfs_arrays of
//! experiments/certifying-bfs), Boolean CSR and dense at-most-k products, min-plus CSR Jacobi
//! Bellman-Ford rounds and dense at-most-k products. The representations (CSR, dense matrices)
//! are built before the timing. Before timing, every result is compared with the dense one, and
//! a mismatch stops the run. One untimed warm-up, then RUNS timed runs interleaved across the
//! realizations. Prints one JSON object: per realization, the time per run in milliseconds as the
//! minimum, median, maximum and interquartile range.
//!
//! Usage: bench RUNS [--small] (--small: n = 2^6, m = 2^8, for check.sh; no time threshold)

use semiring_graph::{
    adjacency, bool_csr_at_most, bool_dense_steps, bool_matrix, build_csr, dense_steps,
    jacobi_csr, with_ident, WGraph,
};
use std::hint::black_box;
use std::time::Instant;

fn xorshift(state: &mut u32) -> u32 {
    let mut x = *state;
    x ^= x << 13;
    x ^= x >> 17;
    x ^= x << 5;
    *state = x;
    x
}

fn stats(ms: &mut [f64]) -> String {
    ms.sort_by(|a, b| a.partial_cmp(b).unwrap());
    let q = |p: f64| ms[((ms.len() - 1) as f64 * p).round() as usize];
    format!(
        "{{\"min\": {:.3}, \"median\": {:.3}, \"max\": {:.3}, \"iqr\": {:.3}}}",
        ms[0],
        q(0.5),
        ms[ms.len() - 1],
        q(0.75) - q(0.25)
    )
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let runs: usize = args.get(1).and_then(|r| r.parse().ok()).expect("usage: bench RUNS [--small]");
    let small = args.iter().any(|a| a == "--small");
    let (n, m) = if small { (1usize << 6, 1usize << 8) } else { (1usize << 10, 1usize << 12) };
    let mut st = 0x2026_1206u32;
    let edges: Vec<(usize, usize, u64)> = (0..m)
        .map(|_| {
            let u = xorshift(&mut st) as usize % n;
            let v = xorshift(&mut st) as usize % n;
            let w = (xorshift(&mut st) % 1001) as u64;
            (u, v, w)
        })
        .collect();
    let g = WGraph { n, edges };
    let k = n - 1;
    let ug = bfs_cert::Graph {
        n: n as u64,
        edges: g.edges.iter().map(|&(u, v, _)| (u as u64, v as u64)).collect(),
    };
    let csr = build_csr(&g);
    let bmat = bool_matrix(&g, true);
    let wmat = with_ident(&adjacency(&g));

    // Agreement before timing.
    let bdense = bool_dense_steps(&bmat, 0, k);
    let bcsr = bool_csr_at_most(&csr, n, 0, k);
    let (dist, _) = bfs_cert::bfs_arrays(&ug, 0);
    let bbfs: Vec<bool> = dist.iter().map(|d| d.is_some_and(|x| x as usize <= k)).collect();
    assert!(bdense == bcsr && bdense == bbfs, "Boolean results differ");
    let mdense = dense_steps(&wmat, 0, k);
    let mcsr = jacobi_csr(&csr, n, 0, k);
    assert!(mdense == mcsr, "min-plus results differ");

    let names = ["bool_bfs", "bool_csr", "bool_dense", "minplus_csr", "minplus_dense"];
    let mut times: Vec<Vec<f64>> = vec![Vec::new(); names.len()];
    for run in 0..=runs {
        for (i, t) in times.iter_mut().enumerate() {
            let start = Instant::now();
            match i {
                0 => {
                    black_box(bfs_cert::bfs_arrays(black_box(&ug), 0));
                }
                1 => {
                    black_box(bool_csr_at_most(black_box(&csr), n, 0, k));
                }
                2 => {
                    black_box(bool_dense_steps(black_box(&bmat), 0, k));
                }
                3 => {
                    black_box(jacobi_csr(black_box(&csr), n, 0, k));
                }
                _ => {
                    black_box(dense_steps(black_box(&wmat), 0, k));
                }
            }
            let ms = start.elapsed().as_secs_f64() * 1000.0;
            if run > 0 {
                t.push(ms);
            }
        }
    }
    let body: Vec<String> = names
        .iter()
        .zip(times.iter_mut())
        .map(|(nm, t)| format!("\"{nm}\": {}", stats(t)))
        .collect();
    println!("{{\"n\": {n}, \"m\": {m}, \"k\": {k}, \"runs\": {runs}, {}}}", body.join(", "));
}
