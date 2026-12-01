// Checks the generated bounded_u32_try (crate `bounded_u32`, built from the emitted
// out/bounded_u32.rs) against the known values and against the test vectors computed from the
// Lean reference (`lake exe generate vectors`: lines "r bound value accepted", decimal).
//
// Usage: vectors_cpu VECTORS_FILE. Exit code 0 if every check passed, 1 if one failed,
// 2 on a usage or input error.
use std::process::exit;

use bounded_u32::bounded_u32_try;

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() != 2 {
        eprintln!("usage: vectors_cpu VECTORS_FILE");
        exit(2);
    }
    let known = [((1u32, 3u32), [1u32, 1]), ((0, 3), [0, 0]), ((12345, 0), [0, 1])];
    for ((r, bound), want) in known {
        let got = bounded_u32_try(r, bound);
        if got != want {
            println!("known value: ({r}, {bound}): {got:?}, expected {want:?}");
            exit(1);
        }
        println!("known value: ({r}, {bound}) -> {want:?}");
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
        if fields.len() != 4 {
            eprintln!("line {}: expected 4 fields", n + 1);
            exit(2);
        }
        let want = [fields[2], fields[3]];
        let got = bounded_u32_try(fields[0], fields[1]);
        if got != want {
            println!("line {}: ({}, {}): {got:?}, reference {want:?}", n + 1, fields[0], fields[1]);
            exit(1);
        }
        count += 1;
    }
    if count == 0 {
        eprintln!("no vectors in {}", args[1]);
        exit(2);
    }
    println!("reference vectors matched by bounded_u32_try: {count}");
}
