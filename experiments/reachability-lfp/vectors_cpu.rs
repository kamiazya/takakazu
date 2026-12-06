//! Run the emitted reach_lfp32 and the control reach_rounds31 on the 33 words of every vector
//! of `lake exe generate vectors`, and compare their results with the least fixed point that
//! compiled Lean computed (the column lfp).
//!
//! Prints the number of vectors, of mismatches of reach_lfp32 (exit code 1 unless 0), and of
//! vectors on which the control differs from the least fixed point.
//!
//! Usage: vectors_cpu VECTORS

use std::io::BufRead;

fn call(f: fn(u32, u32, u32, u32, u32, u32, u32, u32, u32, u32, u32, u32, u32, u32, u32, u32,
              u32, u32, u32, u32, u32, u32, u32, u32, u32, u32, u32, u32, u32, u32, u32, u32,
              u32) -> u32,
        w: &[u32]) -> u32 {
    f(w[0], w[1], w[2], w[3], w[4], w[5], w[6], w[7], w[8], w[9], w[10], w[11], w[12], w[13],
      w[14], w[15], w[16], w[17], w[18], w[19], w[20], w[21], w[22], w[23], w[24], w[25], w[26],
      w[27], w[28], w[29], w[30], w[31], w[32])
}

fn main() {
    let path = std::env::args().nth(1).expect("usage: vectors_cpu VECTORS");
    let file = std::fs::File::open(&path).expect("cannot open the vectors");
    let (mut total, mut mismatched, mut control, mut control_not_32) = (0u64, 0u64, 0u64, 0u64);
    for (i, line) in std::io::BufReader::new(file).lines().enumerate() {
        let line = line.expect("cannot read the vectors");
        let fields: Vec<&str> = line.split('|').collect();
        assert_eq!(fields.len(), 6, "line {}: expected 6 fields", i + 1);
        let n: u32 = fields[1].parse().expect("n");
        let words: Vec<u32> = fields[4].split_whitespace().map(|x| x.parse().expect("word")).collect();
        assert_eq!(words.len(), 33, "line {}: expected 33 words", i + 1);
        let lfp: u32 = fields[5].split_whitespace().next().expect("lfp").parse().expect("lfp");
        total += 1;
        let got = call(reach_lfp32::reach_lfp32, &words);
        if got != lfp {
            mismatched += 1;
            println!("line {}: reach_lfp32 gave {}, the least fixed point is {}", i + 1, got, lfp);
        }
        if call(reach_rounds31::reach_rounds31, &words) != lfp {
            control += 1;
            if n != 32 {
                control_not_32 += 1;
            }
        }
    }
    println!("vectors: {}", total);
    println!("reach_lfp32 mismatched vectors: {}", mismatched);
    println!("reach_rounds31 differs from the least fixed point: {} vectors ({} with fewer than 32 vertices)",
             control, control_not_32);
    if mismatched != 0 {
        std::process::exit(1);
    }
}
