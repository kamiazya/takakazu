//! The hand-written conversions of graph_repr.rs and the emitted csr_valid_N_M and
//! csr_build_N_M (out/csr_kernels.rs) against the results of compiled Lean in the vectors of
//! `generate vectors`. Usage: vectors_cpu VECTORS.
use graph_repr::*;
use std::env;
use std::fs;

fn nums(s: &str) -> Vec<u32> {
    s.split_whitespace().map(|x| x.parse().expect("number")).collect()
}

fn edges(s: &str) -> Vec<Edge> {
    nums(s).chunks(3).map(|c| (c[0], c[1], c[2])).collect()
}

fn cells(s: &str) -> Vec<u32> {
    s.split_whitespace().map(|x| if x == "-" { NONE } else { x.parse().expect("cell") }).collect()
}

fn adj(s: &str, n: usize) -> Vec<Vec<(u32, u32)>> {
    if n == 0 {
        return Vec::new();
    }
    s.split(';').map(|r| nums(r).chunks(2).map(|c| (c[0], c[1])).collect()).collect()
}

fn csr(n: usize, p: &str, c: &str, v: &str) -> Csr {
    Csr { n, row_ptr: nums(p), col: nums(c), val: nums(v) }
}

macro_rules! by_shape {
    ($n:expr, $m:expr, $state:expr, $valid:ident, $( ($nn:literal, $mm:literal, $f:path, $len:literal) ),*) => {
        match ($n, $m) {
            $( ($nn, $mm) => {
                let mut a: [u32; $len] = $state.clone().try_into().expect("length");
                $f(&mut a);
                a.to_vec()
            } )*
            _ => panic!("no function for this shape"),
        }
    };
}

fn run_valid(n: usize, m: usize, s: &Vec<u32>) -> Vec<u32> {
    by_shape!(n, m, s, valid,
        (4, 8, csr_kernels::csr_valid_4_8, 14),
        (16, 64, csr_kernels::csr_valid_16_64, 82),
        (32, 128, csr_kernels::csr_valid_32_128, 162))
}

fn run_build(n: usize, m: usize, s: &Vec<u32>) -> Vec<u32> {
    by_shape!(n, m, s, build,
        (4, 8, csr_kernels::csr_build_4_8, 33),
        (16, 64, csr_kernels::csr_build_16_64, 225),
        (32, 128, csr_kernels::csr_build_32_128, 449))
}

fn main() {
    let path = env::args().nth(1).expect("usage: vectors_cpu VECTORS");
    let text = fs::read_to_string(path).expect("read the vectors");
    let (mut vectors, mut mismatched) = (0, 0);
    let (mut bad, mut bad_accepted, mut skip_mono, mut skip_last) = (0, 0, 0, 0);
    let (mut irv, mut irv_bad, mut irb, mut irb_bad) = (0, 0, 0, 0);
    for line in text.lines() {
        let f: Vec<&str> = line.split('|').collect();
        match f[0] {
            "el" => {
                vectors += 1;
                let n: usize = f[2].parse().unwrap();
                let es = edges(f[3]);
                let m = es.len();
                let mut cnt = [0u64; 7];
                let c = csr_of_edges(n, &es, &mut cnt[0]);
                let rows = adj_of_edges(n, &es);
                let d = dense_of_edges(n, &es, &mut cnt[2]);
                let g = edges_of_csr(&c, &mut cnt[1]);
                let x = edges_of_dense(n, &d, &mut cnt[3]);
                let r = csr_of_dense(n, &dense_of_csr(&c, &mut cnt[4]), &mut cnt[5]);
                let valid = csr_valid(&c, true, Skip::Nothing, &mut cnt[6]);
                let flags = nums(f[14]);
                let costs: Vec<u64> = nums(f[15]).iter().map(|&x| x as u64).collect();
                let al_words = rows.len() + 2 * rows.iter().map(|r| r.len()).sum::<usize>();
                let k = d.iter().filter(|&&w| w != NONE).count();
                let words = [3 * m, al_words, c.row_ptr.len() + c.col.len() + c.val.len(), d.len(), k];
                let ok = edges_valid(n, &es) && valid && adj_valid(n, &rows) && dense_valid(n, &d)
                    && c == csr(n, f[4], f[5], f[6]) && rows == adj(f[7], n) && d == cells(f[8])
                    && g == edges(f[9]) && edges_of_adj(&rows) == g && x == edges(f[10])
                    && r == csr(n, f[11], f[12], f[13])
                    && (canonical(&c) as u32) == flags[2] && ((r == c) as u32) == flags[4]
                    && cnt.to_vec() == costs[..7].to_vec()
                    && words.iter().map(|&w| w as u64).collect::<Vec<_>>() == costs[7..].to_vec();
                if !ok {
                    mismatched += 1;
                    eprintln!("mismatch: {}|{}|{}", f[0], f[1], f[2]);
                }
            }
            "bad-el" => {
                bad += 1;
                if edges_valid(f[2].parse().unwrap(), &edges(f[3])) {
                    bad_accepted += 1;
                }
            }
            "bad-csr" => {
                bad += 1;
                let c = csr(f[2].parse().unwrap(), f[3], f[4], f[5]);
                let mut cnt = 0;
                if csr_valid(&c, true, Skip::Nothing, &mut cnt) {
                    bad_accepted += 1;
                }
                if csr_valid(&c, true, Skip::Monotone, &mut cnt) {
                    skip_mono += 1;
                }
                if csr_valid(&c, true, Skip::LastOffset, &mut cnt) {
                    skip_last += 1;
                }
            }
            "bad-dense" => {
                bad += 1;
                if dense_valid(f[1].parse().unwrap(), &cells(f[2])) {
                    bad_accepted += 1;
                }
            }
            "ir-valid" => {
                irv += 1;
                let (n, m): (usize, usize) = (f[1].parse().unwrap(), f[2].parse().unwrap());
                let s = nums(f[3]);
                let mut want = s.clone();
                want[n + m + 1] = f[4].parse().unwrap();
                if run_valid(n, m, &s) != want {
                    irv_bad += 1;
                }
            }
            "ir-build" => {
                irb += 1;
                let (n, m): (usize, usize) = (f[1].parse().unwrap(), f[2].parse().unwrap());
                let mut s = nums(f[3]);
                s.extend(std::iter::repeat(0).take(2 * n + 1 + m));
                let out = run_build(n, m, &s);
                let p = &out[2 * m..2 * m + n + 1];
                let c = &out[2 * m + 2 * n + 1..];
                if p != nums(f[4]).as_slice() || c != nums(f[5]).as_slice() {
                    irb_bad += 1;
                }
            }
            other => panic!("unknown line kind {other}"),
        }
    }
    println!("vectors: {vectors}");
    println!("mismatched vectors: {mismatched}");
    println!("malformed storage: {bad}, accepted: {bad_accepted}");
    println!("validator without the monotonicity test accepts {skip_mono} malformed CSRs");
    println!("validator without the last-offset test accepts {skip_last} malformed CSRs");
    println!("IR validator arrays: {irv}, mismatched: {irv_bad}");
    println!("IR builder edge lists: {irb}, mismatched: {irb_bad}");
}
