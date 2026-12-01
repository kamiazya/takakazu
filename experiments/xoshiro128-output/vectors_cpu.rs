// Checks the generated xoshiro128pp_output and xoshiro128ss_output (crate `xoshiro128_output`,
// built from the emitted out/xoshiro128_output.rs) against the known values and against the
// test vectors computed from the Lean reference (`lake exe generate vectors`: lines
// "a b plusplus(a, b) starstar(a)", decimal).
//
// Usage: vectors_cpu VECTORS_FILE. Exit code 0 if every check passed, 1 if one failed,
// 2 on a usage or input error.
use std::process::exit;

use xoshiro128_output::{xoshiro128pp_output, xoshiro128ss_output};

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() != 2 {
        eprintln!("usage: vectors_cpu VECTORS_FILE");
        exit(2);
    }
    let known = [
        (xoshiro128pp_output(1, 4), 0x281u32, "xoshiro128++ of s0 = 1, s3 = 4"),
        (xoshiro128ss_output(2), 0x2d00, "xoshiro128** of s1 = 2"),
        (xoshiro128pp_output(0x9e37_79b9, 0x7f4a_7c15), 0x5f32_60c7, "xoshiro128++ of s0 = 0x9e3779b9, s3 = 0x7f4a7c15"),
        (xoshiro128ss_output(0x9e37_79b9), 0xe032_c2e3, "xoshiro128** of s1 = 0x9e3779b9"),
    ];
    for (got, want, what) in known {
        if got != want {
            println!("known value: {what}: got {got:#010x}, expected {want:#010x}");
            exit(1);
        }
        println!("known value: {what} -> {want:#010x}");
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
        let pp = xoshiro128pp_output(fields[0], fields[1]);
        let ss = xoshiro128ss_output(fields[0]);
        if pp != fields[2] || ss != fields[3] {
            println!("line {}: {} {}: got {pp} {ss}, reference {} {}", n + 1, fields[0], fields[1], fields[2], fields[3]);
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
