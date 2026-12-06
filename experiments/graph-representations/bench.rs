//! Timing of PREREGISTRATION.md, section 7 (H13): visit every neighbour of every vertex of a
//! graph of 1024 vertices in the CSR and in the dense matrix of graph_repr.rs, for densities
//! m / n^2 of 1/1024, 1/64, 1/16 and 1/2 (edges drawn by xorshift64 from a fixed seed), 11
//! repetitions each, and print the median, minimum and maximum in microseconds. Measurement
//! only: it is not a claim of section 5.
use graph_repr::*;
use std::hint::black_box;
use std::time::Instant;

fn xorshift(x: &mut u64) -> u64 {
    *x ^= *x << 13;
    *x ^= *x >> 7;
    *x ^= *x << 17;
    *x
}

fn visit_csr(c: &Csr) -> u64 {
    let mut s = 0u64;
    for u in 0..c.n {
        for p in c.row_ptr[u] as usize..c.row_ptr[u + 1] as usize {
            s += c.col[p] as u64 + c.val[p] as u64;
        }
    }
    s
}

fn visit_dense(n: usize, d: &[u32]) -> u64 {
    let mut s = 0u64;
    for u in 0..n {
        for v in 0..n {
            let w = d[u * n + v];
            if w != NONE {
                s += v as u64 + w as u64;
            }
        }
    }
    s
}

fn stats(mut t: Vec<f64>) -> (f64, f64, f64) {
    t.sort_by(|a, b| a.partial_cmp(b).unwrap());
    (t[t.len() / 2], t[0], t[t.len() - 1])
}

fn main() {
    let n = 1024usize;
    let reps = 11;
    println!("vertices: {n}");
    println!("repetitions: {reps}");
    for div in [1024usize, 64, 16, 2] {
        let m = n * n / div;
        let mut x = 0x2545F4914F6CDD1Du64;
        let es: Vec<Edge> = (0..m)
            .map(|_| ((xorshift(&mut x) % n as u64) as u32, (xorshift(&mut x) % n as u64) as u32, (xorshift(&mut x) % 16) as u32))
            .collect();
        let mut cnt = 0;
        let c = csr_of_edges(n, &es, &mut cnt);
        let d = dense_of_edges(n, &es, &mut cnt);
        let (mut tc, mut td) = (Vec::new(), Vec::new());
        for _ in 0..reps {
            let t = Instant::now();
            black_box(visit_csr(black_box(&c)));
            tc.push(t.elapsed().as_secs_f64() * 1e6);
            let t = Instant::now();
            black_box(visit_dense(n, black_box(&d)));
            td.push(t.elapsed().as_secs_f64() * 1e6);
        }
        let (cm, cl, ch) = stats(tc);
        let (dm, dl, dh) = stats(td);
        println!("density 1/{div}: edges {m}, csr median {cm:.1} us (min {cl:.1}, max {ch:.1}), dense median {dm:.1} us (min {dl:.1}, max {dh:.1})");
    }
}
