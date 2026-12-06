// Tests the emitted Rust of experiments/radix2-fft on the CPU.
//
// Usage: vectors_cpu VECTORS_FILE
//
// Of the lines of `generate vectors`, those that start with `fft8` are `fft8 X0 ... X7 Y0 ...
// Y7` in decimal: the compiled fft8 must return Y on X. The other lines are skipped. Prints the
// number of fft8 vectors and of mismatches.
//
// Exit code 0 if every result agreed, 1 otherwise, 2 on a usage or input error.
use radix2_fft::fft8;
use std::process::exit;

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() != 2 {
        eprintln!("usage: vectors_cpu VECTORS_FILE");
        exit(2);
    }
    let text = std::fs::read_to_string(&args[1]).unwrap_or_else(|e| {
        eprintln!("{}: {e}", args[1]);
        exit(2)
    });
    let (mut count, mut bad) = (0u64, 0u64);
    for (number, line) in text.lines().enumerate() {
        let mut parts = line.split_whitespace();
        if parts.next() != Some("fft8") {
            continue;
        }
        let w: Vec<u32> = parts
            .map(|p| {
                p.parse().unwrap_or_else(|_| {
                    eprintln!("line {}: not a u32: {p}", number + 1);
                    exit(2)
                })
            })
            .collect();
        if w.len() != 16 {
            eprintln!("line {}: {} words, expected 16", number + 1, w.len());
            exit(2);
        }
        let got = fft8(w[0], w[1], w[2], w[3], w[4], w[5], w[6], w[7]);
        count += 1;
        if got[..] != w[8..] {
            bad += 1;
            if bad <= 3 {
                println!("line {}: fft8 returned {got:?}, expected {:?}", number + 1, &w[8..]);
            }
        }
    }
    println!("vectors: {count} input vectors, {bad} mismatches");
    if count == 0 {
        eprintln!("no fft8 vector");
        exit(2);
    }
    exit(if bad == 0 { 0 } else { 1 });
}
