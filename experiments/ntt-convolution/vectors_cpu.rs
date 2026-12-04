// Tests the emitted Rust of experiments/ntt-convolution on the CPU.
//
// Usage: vectors_cpu VECTORS_FILE
//
// Every line of `generate vectors` is `NAME ARGS... RESULTS...` in decimal: eight arguments
// for ntt8 and intt8, sixteen for conv8, and eight results. The compiled function NAME must
// return the results on the arguments. Prints, for each function, the number of its vectors
// and of its mismatches, then the totals.
//
// Exit code 0 if every result agreed, 1 otherwise, 2 on a usage or input error.
use ntt_convolution::*;
use std::process::exit;

const NAMES: [&str; 3] = ["ntt8", "intt8", "conv8"];

fn run(name: &str, a: &[u32]) -> Option<[u32; 8]> {
    match (name, a.len()) {
        ("ntt8", 8) => Some(ntt8(a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7])),
        ("intt8", 8) => Some(intt8(a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7])),
        ("conv8", 16) => Some(conv8(
            a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7], a[8], a[9], a[10], a[11], a[12], a[13],
            a[14], a[15],
        )),
        _ => None,
    }
}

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
    let mut count = [0u64; 3];
    let mut bad = [0u64; 3];
    for (number, line) in text.lines().enumerate() {
        let mut parts = line.split_whitespace();
        let Some(name) = parts.next() else { continue };
        let words: Vec<u32> = parts
            .map(|p| {
                p.parse().unwrap_or_else(|_| {
                    eprintln!("line {}: not a u32: {p}", number + 1);
                    exit(2)
                })
            })
            .collect();
        let Some(index) = NAMES.iter().position(|n| *n == name) else {
            eprintln!("line {}: unknown function {name}", number + 1);
            exit(2)
        };
        if words.len() < 8 {
            eprintln!("line {}: too few words", number + 1);
            exit(2);
        }
        let (input, expected) = words.split_at(words.len() - 8);
        let Some(got) = run(name, input) else {
            eprintln!("line {}: {name} with {} arguments", number + 1, input.len());
            exit(2)
        };
        count[index] += 1;
        if got[..] != expected[..] {
            bad[index] += 1;
            if bad[index] <= 3 {
                println!("line {}: {name} returned {got:?}, expected {expected:?}", number + 1);
            }
        }
    }
    for (i, name) in NAMES.iter().enumerate() {
        println!("function {name}: {} vectors, {} mismatches", count[i], bad[i]);
    }
    let total: u64 = count.iter().sum();
    let mismatches: u64 = bad.iter().sum();
    println!("vectors: {total} input vectors, {mismatches} mismatches");
    if count.iter().any(|c| *c == 0) {
        eprintln!("a function has no vector");
        exit(2);
    }
    exit(if mismatches == 0 { 0 } else { 1 });
}
