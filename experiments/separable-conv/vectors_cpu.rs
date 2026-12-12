// Tests the emitted Rust of experiments/separable-conv on the CPU.
//
// Usage: vectors_cpu VECTORS_FILE
//
// Every line of `generate vectors` is `NAME X00 ... X33 R00 ... R33` in decimal: the 16 words of
// a 4 x 4 image and the 16 result words. The compiled function NAME must return the results on
// the image. Prints, for each function, the number of its vectors and of its mismatches, then
// the totals.
//
// Exit code 0 if every result agreed, 1 otherwise, 2 on a usage or input error.
use separable_conv::*;
use std::process::exit;

type Fn16 = fn(
    u32, u32, u32, u32, u32, u32, u32, u32, u32, u32, u32, u32, u32, u32, u32, u32,
) -> [u32; 16];

const FNS: [(&str, Fn16); 4] = [
    ("direct2d_a", direct2d_a),
    ("sep2d_a", sep2d_a),
    ("direct2d_b", direct2d_b),
    ("sep2d_b", sep2d_b),
];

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
    let mut count = [0u64; 4];
    let mut bad = [0u64; 4];
    for (number, line) in text.lines().enumerate() {
        let mut parts = line.split_whitespace();
        let Some(name) = parts.next() else { continue };
        let w: Vec<u32> = parts
            .map(|p| {
                p.parse().unwrap_or_else(|_| {
                    eprintln!("line {}: not a u32: {p}", number + 1);
                    exit(2)
                })
            })
            .collect();
        let Some(index) = FNS.iter().position(|(n, _)| *n == name) else {
            eprintln!("line {}: unknown function {name}", number + 1);
            exit(2)
        };
        if w.len() != 32 {
            eprintln!("line {}: {name} needs 32 words", number + 1);
            exit(2);
        }
        let f = FNS[index].1;
        let got = f(
            w[0], w[1], w[2], w[3], w[4], w[5], w[6], w[7], w[8], w[9], w[10], w[11], w[12], w[13],
            w[14], w[15],
        );
        count[index] += 1;
        if got[..] != w[16..] {
            bad[index] += 1;
            if bad[index] <= 3 {
                println!("line {}: {name} returned {got:?}, expected {:?}", number + 1, &w[16..]);
            }
        }
    }
    for (i, (name, _)) in FNS.iter().enumerate() {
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
