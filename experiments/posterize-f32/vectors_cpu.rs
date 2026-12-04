// Checks the generated function of experiments/posterize-f32 (crate `posterize_f32`, built from
// the emitted out/posterize_f32.rs, or from a mutant of it) on the CPU:
//
// 1. Against the test vectors of the Lean model (`lake exe generate vectors`: lines "x r" of
//    decimal bit patterns): the compiled posterize must have the bits of r (NaN results compared
//    as NaN, the sign of zero included).
// 2. Unless --vectors-only is given, on every one of the 2^32 f32 bit patterns, against a
//    specification computed in f64: a NaN for a NaN; otherwise c = 1 for x > 1, 0 for x < 0 and
//    x otherwise (so -0 stays -0), and trunc(4c) / 4, which is exact in f64.
//
// Usage: vectors_cpu VECTORS_FILE [--vectors-only]. Exit code 0 if every check passed, 1 if one
// failed, 2 on a usage or input error.
use std::process::exit;

use posterize_f32::posterize;

fn same(a: f32, b: f32) -> bool {
    a.to_bits() == b.to_bits() || (a.is_nan() && b.is_nan())
}

fn spec(x: f32) -> f32 {
    if x.is_nan() {
        return f32::NAN;
    }
    let c: f64 = if x > 1.0 {
        1.0
    } else if x < 0.0 {
        0.0
    } else {
        x as f64
    };
    ((c * 4.0).trunc() / 4.0) as f32
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let vectors_only = match args.len() {
        2 => false,
        3 if args[2] == "--vectors-only" => true,
        _ => {
            eprintln!("usage: vectors_cpu VECTORS_FILE [--vectors-only]");
            exit(2);
        }
    };
    let text = std::fs::read_to_string(&args[1]).unwrap_or_else(|e| {
        eprintln!("cannot read {}: {}", args[1], e);
        exit(2);
    });
    let (mut total, mut bad) = (0u64, 0u64);
    for line in text.lines() {
        let fields: Vec<&str> = line.split(' ').collect();
        let parse = |s: &str| -> u32 {
            s.parse().unwrap_or_else(|_| {
                eprintln!("bad vector line: {}", line);
                exit(2);
            })
        };
        if fields.len() != 2 {
            eprintln!("bad vector line: {}", line);
            exit(2);
        }
        let x = f32::from_bits(parse(fields[0]));
        let r = f32::from_bits(parse(fields[1]));
        total += 1;
        let z = posterize(x);
        if !same(z, r) {
            bad += 1;
            if bad <= 5 {
                println!("mismatch: x={:#010x} expected {:#010x} got {:#010x}", x.to_bits(), r.to_bits(), z.to_bits());
            }
        }
    }
    if total == 0 {
        eprintln!("no vectors in {}", args[1]);
        exit(2);
    }
    if bad > 0 {
        println!("reference vectors mismatched: {} of {}", bad, total);
        exit(1);
    }
    println!("reference vectors matched by the compiled posterize: {} of {}", total, total);
    if vectors_only {
        return;
    }
    let mut differ = 0u64;
    for b in 0..=u32::MAX {
        let x = f32::from_bits(b);
        if !same(posterize(x), spec(x)) {
            differ += 1;
            if differ <= 5 {
                println!("differs from the specification: x={:#010x}", b);
            }
        }
    }
    println!("exhaustive: {} bit patterns, {} differ from the f64 specification", 1u64 << 32, differ);
    if differ > 0 {
        exit(1);
    }
}
