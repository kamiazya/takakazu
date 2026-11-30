// Checks the generated xorshift32_chip_word and xorshift32_state32 (crate `chip_word`, built
// from the emitted out/chip_word.rs) against the known vectors and against the test vectors
// computed from the Lean reference (`lake exe generate vectors`: lines "seed chip state32",
// decimal).
//
// Usage: vectors_cpu VECTORS_FILE. Exit code 0 if every check passed, 1 if one failed,
// 2 on a usage or input error.
use std::process::exit;

use chip_word::{xorshift32_chip_word, xorshift32_state32};

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() != 2 {
        eprintln!("usage: vectors_cpu VECTORS_FILE");
        exit(2);
    }
    let known = [
        (xorshift32_chip_word(0xd597_6a94), 0x5b8e_e2c9u32, "chip word of 0xd5976a94"),
        (xorshift32_state32(0xd597_6a94), 0xb663_51fb, "state32 of 0xd5976a94"),
        (xorshift32_chip_word(0xb663_51fb), 0x4164_8457, "chip word of 0xb66351fb"),
    ];
    for (got, want, what) in known {
        if got != want {
            println!("known vector: {what}: got {got:#010x}, expected {want:#010x}");
            exit(1);
        }
        println!("known vector: {what} -> {want:#010x}");
    }

    let text = std::fs::read_to_string(&args[1]).unwrap_or_else(|e| {
        eprintln!("cannot read {}: {e}", args[1]);
        exit(2);
    });
    let mut count = 0usize;
    for (n, line) in text.lines().enumerate() {
        let fields: Vec<u32> = line
            .split(' ')
            .map(|f| f.parse().unwrap_or_else(|_| {
                eprintln!("line {}: not a u32: {f}", n + 1);
                exit(2);
            }))
            .collect();
        if fields.len() != 3 {
            eprintln!("line {}: expected 3 fields", n + 1);
            exit(2);
        }
        let chip = xorshift32_chip_word(fields[0]);
        let state = xorshift32_state32(fields[0]);
        if chip != fields[1] || state != fields[2] {
            println!("line {}: seed {}: got {chip} {state}, reference {} {}", n + 1, fields[0], fields[1], fields[2]);
            exit(1);
        }
        count += 1;
    }
    if count == 0 {
        eprintln!("no vectors in {}", args[1]);
        exit(2);
    }
    println!("reference vectors matched: {count}");
}
