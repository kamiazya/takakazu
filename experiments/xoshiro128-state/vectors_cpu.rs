// Checks the generated xoshiro128_next and xoshiro128_advance (crate `xoshiro128_state`, built
// from the emitted out/xoshiro128_state.rs) against the known values and against the test
// vectors computed from the Lean reference (`lake exe generate vectors`: lines
// "s0 s1 s2 s3 n0 n1 n2 n3", decimal: a state and the next state).
//
// Usage: vectors_cpu VECTORS_FILE. Exit code 0 if every check passed, 1 if one failed,
// 2 on a usage or input error.
use std::process::exit;

use xoshiro128_state::{xoshiro128_advance, xoshiro128_next};

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() != 2 {
        eprintln!("usage: vectors_cpu VECTORS_FILE");
        exit(2);
    }
    let known = [([1u32, 2, 3, 4], [7u32, 0, 0x402, 0x3000])];
    for (state, want) in known {
        let got = xoshiro128_next(state[0], state[1], state[2], state[3]);
        let mut advanced = state;
        xoshiro128_advance(&mut advanced);
        if got != want || advanced != want {
            println!("known value: {state:x?}: next {got:x?}, advance {advanced:x?}, expected {want:x?}");
            exit(1);
        }
        println!("known value: {state:x?} -> {want:x?}");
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
        if fields.len() != 8 {
            eprintln!("line {}: expected 8 fields", n + 1);
            exit(2);
        }
        let state = [fields[0], fields[1], fields[2], fields[3]];
        let want = [fields[4], fields[5], fields[6], fields[7]];
        let got = xoshiro128_next(state[0], state[1], state[2], state[3]);
        let mut advanced = state;
        xoshiro128_advance(&mut advanced);
        if got != want || advanced != want {
            println!("line {}: {state:?}: next {got:?}, advance {advanced:?}, reference {want:?}", n + 1);
            exit(1);
        }
        count += 1;
    }
    if count == 0 {
        eprintln!("no vectors in {}", args[1]);
        exit(2);
    }
    println!("reference vectors matched by xoshiro128_next and xoshiro128_advance: {count}");
}
