//! Compares the hand-written Rust realizations (semiring_graph.rs) and the BFS and checker of
//! experiments/certifying-bfs (bfs_cert.rs) with the rows of the Lean vectors. The CSR Jacobi
//! rounds and the CSR Boolean at-most-k product (the ones timed by bench.rs) are compared with the
//! `jacobi` and `batmost` rows.
//!
//! Usage: vectors_cpu VECTORS [--mutant csr-rowptr-shift|sat-no-overflow-test|jacobi-in-place]
//!
//! Without --mutant it prints `cases: N, mismatched cases: M` and exits with 1 when M > 0. With
//! --mutant it prints `mutant NAME: differs in D of N cases` and exits with 0.

use semiring_graph::{
    adjacency, bool_csr_at_most, bool_steps, build_csr, coo_steps, csr_steps, dense_steps,
    in_place, jacobi, jacobi_csr, with_ident, word_steps, Mutant, WGraph,
};
use std::collections::HashMap;

fn row(x: &[Option<u64>]) -> String {
    x.iter().map(|v| v.map_or("inf".to_string(), |w| w.to_string())).collect::<Vec<_>>().join(",")
}

fn bits(x: &[bool]) -> String {
    x.iter().map(|&b| if b { '1' } else { '0' }).collect()
}

fn words(x: &[u32]) -> String {
    x.iter().map(|w| w.to_string()).collect::<Vec<_>>().join(",")
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let (path, mutant, name) = match args.as_slice() {
        [_, p] => (p.clone(), Mutant::None, String::new()),
        [_, p, flag, m] if flag == "--mutant" => {
            let mu = match m.as_str() {
                "csr-rowptr-shift" => Mutant::CsrRowPtrShift,
                "sat-no-overflow-test" => Mutant::SatNoOverflowTest,
                "jacobi-in-place" => Mutant::JacobiInPlace,
                _ => {
                    eprintln!("unknown mutant {m}");
                    std::process::exit(2)
                }
            };
            (p.clone(), mu, m.clone())
        }
        _ => {
            eprintln!("usage: vectors_cpu VECTORS [--mutant NAME]");
            std::process::exit(2)
        }
    };
    let text = std::fs::read_to_string(&path).expect("read vectors");
    let (mut cases, mut bad) = (0usize, 0usize);
    for (lineno, line) in text.lines().enumerate() {
        let parts: Vec<&str> = line.split(' ').collect();
        let n: usize = parts[3].parse().unwrap();
        let s: usize = parts[4].parse().unwrap();
        let k: usize = parts[5].parse().unwrap();
        let edges: Vec<(usize, usize, u64)> = if parts[6] == "-" {
            vec![]
        } else {
            parts[6]
                .split(',')
                .map(|e| {
                    let t: Vec<u64> = e.split(':').map(|x| x.parse().unwrap()).collect();
                    (t[0] as usize, t[1] as usize, t[2])
                })
                .collect()
        };
        let fields: HashMap<&str, &str> =
            parts[7..].iter().map(|p| p.split_once('=').unwrap()).collect();
        let g = WGraph { n, edges };
        let a = adjacency(&g);
        let csr = build_csr(&g);
        let ug = bfs_cert::Graph {
            n: n as u64,
            edges: g.edges.iter().map(|&(u, v, _)| (u as u64, v as u64)).collect(),
        };
        let cert = bfs_cert::bfs(&ug, s as u64).expect("a source below n");
        let verdict = bfs_cert::check(&ug, s as u64, &cert);
        let bfs = cert
            .dist
            .iter()
            .map(|d| d.map_or("-".to_string(), |x| x.to_string()))
            .collect::<Vec<_>>()
            .join(",");
        let mine: Vec<(&str, String)> = vec![
            ("exact", row(&dense_steps(&a, s, k))),
            ("atmost", row(&dense_steps(&with_ident(&a), s, k))),
            ("coo", row(&coo_steps(&g, s, k))),
            ("csr", row(&csr_steps(&csr, n, s, k, mutant))),
            ("jacobi", row(&jacobi(&g, s, k, mutant))),
            ("inplace", row(&in_place(&g, s, k))),
            ("jacobi", row(&jacobi_csr(&csr, n, s, k))),
            ("bexact", bits(&bool_steps(&g, s, k, false))),
            ("batmost", bits(&bool_steps(&g, s, k, true))),
            ("batmost", bits(&bool_csr_at_most(&csr, n, s, k))),
            ("bfs", bfs),
            ("check", if verdict { "1".to_string() } else { "0".to_string() }),
            ("sat", words(&word_steps(&g, s, k, false, mutant))),
            ("wrap", words(&word_steps(&g, s, k, true, Mutant::None))),
        ];
        cases += 1;
        let mut differs = false;
        for (f, v) in &mine {
            if fields.get(f) != Some(&v.as_str()) {
                differs = true;
                if mutant == Mutant::None {
                    eprintln!("line {}: field {f}: Lean {:?}, Rust {v:?}", lineno + 1, fields.get(f));
                }
            }
        }
        if differs {
            bad += 1;
        }
    }
    if mutant == Mutant::None {
        println!("cases: {cases}, mismatched cases: {bad}");
        if bad > 0 {
            std::process::exit(1);
        }
    } else {
        println!("mutant {name}: differs in {bad} of {cases} cases");
    }
}
