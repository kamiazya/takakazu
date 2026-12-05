// Checks the generated exp_f32 (crate `exp_f32`, built from the emitted out/exp_f32.rs) against
// the test vectors computed from the IR's semantics (`lake exe generate vectors`: lines "x z",
// decimal bit patterns, z the IR program's value or "none"), checks Rust's f32::trunc and
// `as u32` against the conversion vectors of the Lean model (`lake exe generate
// convert-vectors`: lines "x t c", t = Evidentc.Binary32.trunc x, c = Evidentc.Binary32.toU32 x
// or "none"), and checks exp_f32 against the proven error bound on every f32 value x with
// |x| <= 87, with f64::exp as the reference. The vectors and the trunc values are compared under
// the equality of scripts/f32_results.rs (equal bits on results that are not NaN, the sign of zero
// included; a NaN for a NaN, whatever its bits), with the counts of NaN results and of those that
// differed in bits.
//
// Usage: vectors_cpu VECTORS_FILE CONVERT_VECTORS_FILE. Exit code 0 if every check passed, 1 if
// one failed, 2 on a usage or input error.
use std::process::exit;

use exp_f32::exp_f32;

#[path = "../../scripts/f32_results.rs"]
mod f32_results;
use f32_results::Agreement;

/// The bit pattern of 87.0: every pattern from 0 to it, with either sign, is a value of the
/// domain |x| <= 87.
const MAX_BITS: u32 = 0x42AE_0000;

fn read(path: &str, width: usize) -> Vec<Vec<Option<u32>>> {
    let text = std::fs::read_to_string(path).unwrap_or_else(|e| {
        eprintln!("cannot read {path}: {e}");
        exit(2);
    });
    let rows: Vec<Vec<Option<u32>>> = text
        .lines()
        .map(|line| {
            let row: Vec<Option<u32>> = line
                .split_whitespace()
                .map(|w| {
                    if w == "none" {
                        None
                    } else {
                        Some(w.parse().unwrap_or_else(|_| {
                            eprintln!("{path}: not a u32: {w}");
                            exit(2);
                        }))
                    }
                })
                .collect();
            if row.len() != width || row[0].is_none() {
                eprintln!("{path}: expected {width} fields: {line}");
                exit(2);
            }
            row
        })
        .collect();
    if rows.is_empty() {
        eprintln!("{path}: no vectors");
        exit(2);
    }
    rows
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() != 3 {
        eprintln!("usage: vectors_cpu VECTORS_FILE CONVERT_VECTORS_FILE");
        exit(2);
    }
    if let Err(e) = f32_results::self_test() {
        eprintln!("scripts/f32_results.rs: {e}");
        exit(2);
    }
    if exp_f32(0.0) != 1.0 {
        println!("known value: exp_f32(0) = {}, expected 1", exp_f32(0.0));
        exit(1);
    }

    // Every vector is compared (and counted), not only up to the first that differs.
    let mut vectors = Agreement::default();
    let mut none = 0;
    for row in read(&args[1], 2) {
        let x = row[0].unwrap();
        let Some(want) = row[1] else {
            none += 1;
            continue;
        };
        let z = exp_f32(f32::from_bits(x));
        if !vectors.compare(z.to_bits(), want) && vectors.mismatched <= 5 {
            println!("mismatch: x={x:#010x}: Rust {:#010x}, Lean {want:#010x}", z.to_bits());
        }
    }
    println!("{}", vectors.line("reference vectors"));
    if vectors.mismatched > 0 {
        exit(1);
    }
    println!("reference vectors matched by the compiled Rust exp_f32: {} ({none} without a value skipped)", vectors.compared);

    let mut truncs = Agreement::default();
    let mut converted = 0;
    for row in read(&args[2], 3) {
        let x = f32::from_bits(row[0].unwrap());
        let t = row[1].unwrap_or_else(|| {
            eprintln!("convert vectors: no trunc value");
            exit(2);
        });
        if !truncs.compare(x.trunc().to_bits(), t) && truncs.mismatched <= 5 {
            println!("trunc mismatch: x={:#010x}: f32::trunc {:#010x}, Lean {t:#010x}", x.to_bits(), x.trunc().to_bits());
        }
        if let Some(c) = row[2] {
            if x as u32 != c {
                println!("as u32 mismatch: x={:#010x}: Rust {}, Lean {c}", x.to_bits(), x as u32);
                exit(1);
            }
            converted += 1;
        }
    }
    println!("{}", truncs.line("trunc vectors"));
    if truncs.mismatched > 0 {
        exit(1);
    }
    println!(
        "convert vectors matched by f32::trunc: {}, and by as u32 where the model has a value: {converted}",
        truncs.compared
    );

    // The proven bound 6u, plus 2^-40 for the reference f64::exp, whose precision the standard
    // library does not specify.
    let u = (-24f64).exp2();
    let tol = 6.0 * u + (-40f64).exp2();
    let mut count = 0u64;
    let mut outside = 0u64;
    let mut worst = 0f64;
    for sign in [0u32, 0x8000_0000] {
        for b in 0..=MAX_BITS {
            let x = f32::from_bits(sign | b);
            let z = exp_f32(x);
            let r = f64::from(x).exp();
            let err = (f64::from(z) - r).abs() / r;
            if !z.is_finite() || !(err <= tol) {
                outside += 1;
                if outside <= 5 {
                    println!("outside the bound: x={:#010x}: {z} against {r}", x.to_bits());
                }
            }
            if err.is_finite() {
                worst = worst.max(err);
            }
            count += 1;
        }
    }
    println!("bound: {count} values, {outside} outside 6u + 2^-40, largest relative error {:.4} u", worst / u);
    if outside > 0 {
        exit(1);
    }
}
