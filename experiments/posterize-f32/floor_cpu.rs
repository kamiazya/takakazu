// Checks the generated functions floor_of and fract_of of experiments/posterize-f32 (crate
// `floor_fract`, built from the emitted out/floor_fract.rs, or from a mutant of it) on the CPU:
//
// 1. Against the test vectors of the Lean model (`lake exe generate floor-vectors`: lines
//    "x floor fract" of decimal bit patterns), under the equality of scripts/f32_results.rs
//    (equal bits on results that are not NaN, the sign of zero included; a NaN for a NaN,
//    whatever its bits). It prints how many results were NaN and how many of those differed in
//    bits.
// 2. Unless --vectors-only is given, on every one of the 2^32 f32 bit patterns:
//    a. against a specification computed in f64: a NaN for a NaN; floor(x) in f64; for a finite
//       x, the f64 difference x - floor(x) converted to f32. The difference is exact in f64 for
//       |x| >= 2^-30 (it needs at most 53 bits); below that it is within 2^-53 of 1, and its
//       conversion gives 1, the binary32 value nearest to 1 - |x| for |x| < 2^-25;
//    b. the rounding of x - floor_of(x) in binary32: its error, computed by TwoSum (an error-free
//       transformation under round-to-nearest-even), is nonzero exactly on the inputs predicted
//       by the pre-registration (finite negative x with |x| < 1/2 that is not a multiple of
//       2^-24), and fract_of(x) is 1 exactly on [-2^-25, 0); every finite result is in [0, 1].
//
// Usage: floor_cpu VECTORS_FILE [--vectors-only]. Exit code 0 if every check passed, 1 if one
// failed, 2 on a usage or input error.
use std::process::exit;

use floor_fract::{floor_of, fract_of};

#[path = "../../scripts/f32_results.rs"]
mod f32_results;
use f32_results::Agreement;

fn floor_spec(x: f32) -> f32 {
    if x.is_nan() {
        return f32::NAN;
    }
    (x as f64).floor() as f32
}

fn fract_spec(x: f32) -> f32 {
    if !x.is_finite() {
        return f32::NAN;
    }
    let d = x as f64;
    (d - d.floor()) as f32
}

/// The pre-registered inputs on which x - floor(x) rounds: finite, negative, |x| < 1/2, and |x|
/// not a multiple of 2^-24 (multiplying by 2^24 is exact in f64).
fn predicted_inexact(x: f32) -> bool {
    let a = (x as f64).abs();
    x.is_finite() && x < 0.0 && a < 0.5 && (a * 16777216.0).fract() != 0.0
}

/// The pre-registered inputs on which fract is 1: x in [-2^-25, 0).
fn predicted_one(x: f32) -> bool {
    x < 0.0 && x >= -(2.0f32).powi(-25)
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let vectors_only = match args.len() {
        2 => false,
        3 if args[2] == "--vectors-only" => true,
        _ => {
            eprintln!("usage: floor_cpu VECTORS_FILE [--vectors-only]");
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
    let (mut total, mut bad, mut bad_negative) = (0u64, 0u64, 0u64);
    let mut vectors = Agreement::default();
    for line in text.lines() {
        let fields: Vec<&str> = line.split(' ').collect();
        let parse = |s: &str| -> u32 {
            s.parse().unwrap_or_else(|_| {
                eprintln!("bad vector line: {}", line);
                exit(2);
            })
        };
        if fields.len() != 3 {
            eprintln!("bad vector line: {}", line);
            exit(2);
        }
        let x = f32::from_bits(parse(fields[0]));
        let f = f32::from_bits(parse(fields[1]));
        let r = f32::from_bits(parse(fields[2]));
        total += 1;
        let ok_floor = vectors.compare_f32(floor_of(x), f);
        let ok_fract = vectors.compare_f32(fract_of(x), r);
        if !(ok_floor && ok_fract) {
            bad += 1;
            if x.is_sign_negative() {
                bad_negative += 1;
            }
            if bad <= 5 {
                println!(
                    "mismatch: x={:#010x} expected {:#010x} {:#010x} got {:#010x} {:#010x}",
                    x.to_bits(), f.to_bits(), r.to_bits(), floor_of(x).to_bits(), fract_of(x).to_bits()
                );
            }
        }
    }
    if total == 0 {
        eprintln!("no vectors in {}", args[1]);
        exit(2);
    }
    println!("{}", vectors.line("reference vectors"));
    if bad > 0 {
        println!("reference vectors mismatched: {} of {}, {} of them negative", bad, total, bad_negative);
        exit(1);
    }
    println!("reference vectors matched by the compiled floor_of and fract_of: {} of {}", total, total);
    if vectors_only {
        return;
    }
    let (mut differ, mut finite, mut inexact, mut inexact_off, mut ones, mut ones_off, mut out_of_range) =
        (0u64, 0u64, 0u64, 0u64, 0u64, 0u64, 0u64);
    let mut exhaustive = Agreement::default();
    for b in 0..=u32::MAX {
        let x = f32::from_bits(b);
        let ok_floor = exhaustive.compare_f32(floor_of(x), floor_spec(x));
        let ok_fract = exhaustive.compare_f32(fract_of(x), fract_spec(x));
        if !(ok_floor && ok_fract) {
            differ += 1;
            if differ <= 5 {
                println!("differs from the specification: x={:#010x}", b);
            }
        }
        if !x.is_finite() {
            continue;
        }
        finite += 1;
        // TwoSum of x and -floor_of(x): s is the rounded difference, e its exact error.
        let (a, c) = (x, -floor_of(x));
        let s = a + c;
        let bb = s - a;
        let e = (a - (s - bb)) + (c - bb);
        if e != 0.0 {
            inexact += 1;
        }
        if (e != 0.0) != predicted_inexact(x) {
            inexact_off += 1;
            if inexact_off <= 5 {
                println!("rounding differs from the prediction: x={:#010x}", b);
            }
        }
        let r = fract_of(x);
        if r == 1.0 {
            ones += 1;
        }
        if (r == 1.0) != predicted_one(x) {
            ones_off += 1;
        }
        if !(0.0..=1.0).contains(&r) {
            out_of_range += 1;
        }
    }
    println!("{}", exhaustive.line("exhaustive results"));
    println!("exhaustive: {} bit patterns, {} differ from the f64 specification", 1u64 << 32, differ);
    println!(
        "fract rounding: {} inexact of {} finite bit patterns, {} differ from the prediction",
        inexact, finite, inexact_off
    );
    println!("fract equal to 1: {} bit patterns, {} differ from the prediction", ones, ones_off);
    println!("fract outside [0, 1]: {} finite bit patterns", out_of_range);
    if differ > 0 || inexact_off > 0 || ones_off > 0 || out_of_range > 0 {
        exit(1);
    }
}
