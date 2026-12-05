// Tests the emitted Rust of experiments/forward-dual on the CPU.
//
// Usage: vectors_cpu VECTORS_FILE
//
// Every line `v x dx pv pt rv rt` of `generate vectors` (binary32 bit patterns, decimal) must
// hold for the compiled functions: poly_value(x) = pv, poly_tangent(x, dx) = pt,
// ratio_value(x) = rv and ratio_tangent(x, dx) = rt, under the equality of scripts/f32_results.rs:
// bit for bit on results that are not NaN; where the model's result is a NaN, the compiled result
// must be a NaN (its sign and payload are not compared: the model returns one NaN pattern, and
// hardware returns others), and where it is not, the compiled result must not be one. It prints
// how many of the compared words were NaN on both sides and how many of those differed in bits.
//
// Exit code 0 if every comparison held, 1 otherwise, 2 on a usage error.
use forward_dual::*;
use std::process::exit;

#[path = "../../scripts/f32_results.rs"]
mod f32_results;
use f32_results::Agreement;

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() != 2 {
        eprintln!("usage: vectors_cpu VECTORS_FILE");
        exit(2);
    }
    if let Err(e) = f32_results::self_test() {
        eprintln!("scripts/f32_results.rs: {e}");
        exit(2);
    }
    let text = std::fs::read_to_string(&args[1]).unwrap_or_else(|e| {
        eprintln!("cannot read {}: {e}", args[1]);
        exit(2);
    });
    let (mut inputs, mut nans) = (0u64, 0u64);
    let mut words = Agreement::default();
    for line in text.lines() {
        let f: Vec<&str> = line.split_whitespace().collect();
        if f.len() != 7 || f[0] != "v" {
            eprintln!("malformed line: {line}");
            exit(2);
        }
        let w: Vec<u32> = f[1..]
            .iter()
            .map(|s| {
                s.parse().unwrap_or_else(|_| {
                    eprintln!("malformed line: {line}");
                    exit(2);
                })
            })
            .collect();
        let (x, dx) = (f32::from_bits(w[0]), f32::from_bits(w[1]));
        let got = [poly_value(x), poly_tangent(x, dx), ratio_value(x), ratio_tangent(x, dx)];
        inputs += 1;
        for (i, name) in ["poly_value", "poly_tangent", "ratio_value", "ratio_tangent"].iter().enumerate() {
            if f32::from_bits(w[2 + i]).is_nan() {
                nans += 1;
            }
            if !words.compare_f32(got[i], f32::from_bits(w[2 + i])) {
                if words.mismatched <= 5 {
                    eprintln!(
                        "mismatch: {name} at x = {x:e} (0x{:08X}), dx = {dx:e}: got 0x{:08X}, want 0x{:08X}",
                        w[0],
                        got[i].to_bits(),
                        w[2 + i]
                    );
                }
            }
        }
    }
    let mismatches = words.mismatched;
    println!("{}", words.line("reference vector words"));
    println!("vectors: {inputs} inputs, {nans} NaN results, {mismatches} mismatches");
    if inputs == 0 || mismatches != 0 {
        exit(1);
    }
}
