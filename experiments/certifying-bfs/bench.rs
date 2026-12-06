//! Times of the Rust BFS and of the Rust checker (bfs_cert.rs) on the timing graphs of
//! PREREGISTRATION.md, section 7. Run by hand through measure.py, not in CI: times on a shared
//! machine are observations, not checks.
//!
//! For each graph and each repetition: `bfs` (the adjacency built from the edge list and the
//! traversal, `bfs_arrays`), `digest` (`binding_digest`), `core` (`check_core`, conditions 1 to 6)
//! and `check` (`check`, the structure and the digest). Prints one line per graph and measure:
//! `GRAPH MEASURE t1 t2 …` in milliseconds, then `accepted GRAPH` once the checker accepted the
//! BFS's certificate (the program fails otherwise).
//!
//! Usage: bench REPETITIONS [--small]. `--small` uses graphs 2^8 times smaller (a smoke run).

use bfs_cert::{bfs_arrays, binding_digest, check, check_core, Cert, Graph};
use std::time::Instant;

struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E3779B97F4A7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58476D1CE4E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D049BB133111EB);
        z ^ (z >> 31)
    }
    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }
}

fn random(rng: &mut Rng, n: u64, m: u64) -> Graph {
    Graph { n, edges: (0..m).map(|_| (rng.below(n), rng.below(n))).collect() }
}

/// The second half unreachable: edges inside each half, and m/16 from the second into the first.
fn half(rng: &mut Rng, n: u64, m: u64) -> Graph {
    let k = n / 2;
    let mut edges = Vec::with_capacity(m as usize);
    for i in 0..m {
        let e = match i % 16 {
            0 => (k + rng.below(n - k), rng.below(k)),
            1..=8 => (rng.below(k), rng.below(k)),
            _ => (k + rng.below(n - k), k + rng.below(n - k)),
        };
        edges.push(e);
    }
    Graph { n, edges }
}

fn path(n: u64) -> Graph {
    Graph { n, edges: (0..n - 1).map(|i| (i, i + 1)).collect() }
}

fn ms(t: Instant) -> f64 {
    t.elapsed().as_secs_f64() * 1000.0
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let reps: usize = args.get(1).and_then(|x| x.parse().ok()).expect("usage: bench REPETITIONS [--small]");
    let shift = if args.get(2).map(|x| x.as_str()) == Some("--small") { 8 } else { 0 };
    let mut rng = Rng(0x5EED_B0F5);
    let graphs = vec![
        ("sparse", random(&mut rng, 1 << (20 - shift), 1 << (22 - shift))),
        ("dense", random(&mut rng, 1 << (11 - shift / 2), 1 << (21 - shift))),
        ("half-unreachable", half(&mut rng, 1 << (20 - shift), 1 << (22 - shift))),
        ("path", path(1 << (20 - shift))),
    ];
    for (name, g) in &graphs {
        let s = 0;
        let mut times: [Vec<f64>; 4] = Default::default();
        let mut cert: Option<Cert> = None;
        for _ in 0..reps {
            let t = Instant::now();
            let (dist, parent) = bfs_arrays(g, s);
            times[0].push(ms(t));
            let t = Instant::now();
            let digest = binding_digest(g, s);
            times[1].push(ms(t));
            let c = Cert { dist, parent, digest };
            let t = Instant::now();
            let ok_core = check_core(g, s, &c);
            times[2].push(ms(t));
            let t = Instant::now();
            let ok = check(g, s, &c);
            times[3].push(ms(t));
            assert!(ok && ok_core, "the checker rejected the BFS certificate of {name}");
            cert = Some(c);
        }
        let c = cert.expect("at least one repetition");
        let reached = c.dist.iter().filter(|d| d.is_some()).count();
        println!("graph {name} n {} m {} reached {reached}", g.n, g.edges.len());
        for (k, t) in ["bfs", "digest", "core", "check"].iter().zip(times.iter()) {
            let v: Vec<String> = t.iter().map(|x| format!("{x:.3}")).collect();
            println!("{name} {k} {}", v.join(" "));
        }
        println!("accepted {name}");
    }
}
