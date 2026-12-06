// Checks the generated functions max_num and min_num of experiments/posterize-f32 (crate
// `maxnum`, built from the emitted out/maxnum.rs, or from a mutant of it) on the CPU:
//
// 1. Against the test vectors of the Lean model (`lake exe generate maxnum-vectors`: lines
//    "a b max min" of decimal bit patterns), under the equality of scripts/f32_results.rs
//    (equal bits on results that are not NaN, the sign of zero included; a NaN for a NaN,
//    whatever its bits). It prints how many results were NaN and how many of those differed in
//    bits, and, on a mismatch, how many of the mismatched pairs have a NaN operand.
// 2. Unless --vectors-only is given, against Rust's own f32::max and f32::min on the same pairs,
//    under the same equality, except the pairs of two zeros with different signs: Rust's
//    documentation leaves the sign of the result unspecified there, so those pairs are counted
//    and reported (how many of them f32::max and f32::min answer as max_num and min_num do), not
//    compared.
//
// Usage: maxnum_cpu VECTORS_FILE [--vectors-only]. Exit code 0 if every check passed, 1 if one
// failed, 2 on a usage or input error.
use std::process::exit;

use maxnum::{max_num, min_num};

#[path = "../../scripts/f32_results.rs"]
mod f32_results;
use f32_results::Agreement;

/// Two zeros with different signs.
fn zeros_of_both_signs(a: f32, b: f32) -> bool {
    a == 0.0 && b == 0.0 && a.is_sign_negative() != b.is_sign_negative()
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let vectors_only = match args.len() {
        2 => false,
        3 if args[2] == "--vectors-only" => true,
        _ => {
            eprintln!("usage: maxnum_cpu VECTORS_FILE [--vectors-only]");
            exit(2);
        }
    };
    if let Err(e) = f32_results::self_test() {
        eprintln!("scripts/f32_results.rs: {e}");
        exit(2);
    }
    let text = std::fs::read_to_string(&args[1]).unwrap_or_else(|e| {
        eprintln!("cannot read {}: {}", args[1], e);
        exit(2);
    });
    let mut pairs = Vec::new();
    for line in text.lines() {
        let fields: Vec<&str> = line.split(' ').collect();
        let parse = |s: &str| -> u32 {
            s.parse().unwrap_or_else(|_| {
                eprintln!("bad vector line: {}", line);
                exit(2);
            })
        };
        if fields.len() != 4 {
            eprintln!("bad vector line: {}", line);
            exit(2);
        }
        let v: Vec<f32> = fields.iter().map(|s| f32::from_bits(parse(s))).collect();
        pairs.push((v[0], v[1], v[2], v[3]));
    }
    if pairs.is_empty() {
        eprintln!("no vectors in {}", args[1]);
        exit(2);
    }
    let total = pairs.len();
    let (mut bad, mut bad_nan) = (0usize, 0usize);
    let mut vectors = Agreement::default();
    for &(a, b, mx, mn) in &pairs {
        let ok_max = vectors.compare_f32(max_num(a, b), mx);
        let ok_min = vectors.compare_f32(min_num(a, b), mn);
        if !(ok_max && ok_min) {
            bad += 1;
            if a.is_nan() || b.is_nan() {
                bad_nan += 1;
            }
            if bad <= 5 {
                println!(
                    "mismatch: a={:#010x} b={:#010x} expected {:#010x} {:#010x} got {:#010x} {:#010x}",
                    a.to_bits(), b.to_bits(), mx.to_bits(), mn.to_bits(),
                    max_num(a, b).to_bits(), min_num(a, b).to_bits()
                );
            }
        }
    }
    println!("{}", vectors.line("reference vectors"));
    if bad > 0 {
        println!("reference vectors mismatched: {} of {}, {} of them with a NaN operand", bad, total, bad_nan);
        exit(1);
    }
    println!("reference vectors matched by the compiled max_num and min_num: {} of {}", total, total);
    if vectors_only {
        return;
    }
    let mut builtin = Agreement::default();
    let (mut zeros, mut zeros_max_same, mut zeros_min_same) = (0usize, 0usize, 0usize);
    for &(a, b, _, _) in &pairs {
        if zeros_of_both_signs(a, b) {
            zeros += 1;
            zeros_max_same += usize::from(a.max(b).to_bits() == max_num(a, b).to_bits());
            zeros_min_same += usize::from(a.min(b).to_bits() == min_num(a, b).to_bits());
            continue;
        }
        let ok_max = builtin.compare_f32(max_num(a, b), a.max(b));
        let ok_min = builtin.compare_f32(min_num(a, b), a.min(b));
        if !(ok_max && ok_min) && builtin.mismatched <= 10 {
            println!(
                "differs from f32::max or f32::min: a={:#010x} b={:#010x} got {:#010x} {:#010x} Rust {:#010x} {:#010x}",
                a.to_bits(), b.to_bits(), max_num(a, b).to_bits(), min_num(a, b).to_bits(),
                a.max(b).to_bits(), a.min(b).to_bits()
            );
        }
    }
    println!("{}", builtin.line("f32::max and f32::min"));
    println!(
        "pairs of zeros with different signs, not compared: {}; f32::max gave the bits of max_num on {} and f32::min those of min_num on {}",
        zeros, zeros_max_same, zeros_min_same
    );
    if builtin.mismatched > 0 {
        exit(1);
    }
}
