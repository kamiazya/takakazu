//! Time the emitted reach_lfp32 on the vectors of 32 vertices of `lake exe generate vectors`.
//! A measurement on one machine, not a performance claim.
//!
//! Each repetition calls reach_lfp32 on every such graph LOOPS times and reports the mean time
//! per call; the program prints the median, minimum and maximum over the repetitions.
//!
//! Usage: bench VECTORS

use std::hint::black_box;
use std::io::BufRead;
use std::time::Instant;

const LOOPS: usize = 2000;
const REPETITIONS: usize = 11;

fn main() {
    let path = std::env::args().nth(1).expect("usage: bench VECTORS");
    let file = std::fs::File::open(&path).expect("cannot open the vectors");
    let mut graphs: Vec<[u32; 33]> = Vec::new();
    for line in std::io::BufReader::new(file).lines() {
        let line = line.expect("cannot read the vectors");
        let fields: Vec<&str> = line.split('|').collect();
        if fields[1] != "32" {
            continue;
        }
        let w: Vec<u32> = fields[4].split_whitespace().map(|x| x.parse().expect("word")).collect();
        graphs.push(w.try_into().expect("33 words"));
    }
    let calls = graphs.len() * LOOPS;
    let mut per_call: Vec<f64> = Vec::new();
    let mut sink = 0u32;
    for _ in 0..REPETITIONS {
        let start = Instant::now();
        for _ in 0..LOOPS {
            for g in &graphs {
                let w = black_box(g);
                sink ^= reach_lfp32::reach_lfp32(
                    w[0], w[1], w[2], w[3], w[4], w[5], w[6], w[7], w[8], w[9], w[10], w[11],
                    w[12], w[13], w[14], w[15], w[16], w[17], w[18], w[19], w[20], w[21], w[22],
                    w[23], w[24], w[25], w[26], w[27], w[28], w[29], w[30], w[31], w[32]);
            }
        }
        per_call.push(start.elapsed().as_nanos() as f64 / calls as f64);
    }
    black_box(sink);
    per_call.sort_by(|a, b| a.partial_cmp(b).unwrap());
    println!("graphs: {}", graphs.len());
    println!("calls per repetition: {}", calls);
    println!("repetitions: {}", REPETITIONS);
    println!("median ns per call: {:.1}", per_call[REPETITIONS / 2]);
    println!("min ns per call: {:.1}", per_call[0]);
    println!("max ns per call: {:.1}", per_call[REPETITIONS - 1]);
}
