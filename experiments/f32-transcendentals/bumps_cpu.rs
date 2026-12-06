// Checks the generated bumps_f32 (crate `bumps_f32`, built from the emitted out/bumps_f32.rs, or
// from a changed copy of the vectors) against the test vectors computed from the IR's semantics
// (`lake exe generate bumps-vectors`: lines "a b z", decimal bit patterns, z the IR program's
// value or "none"), under the equality of scripts/f32_results.rs (equal bits on results that are
// not NaN, the sign of zero included; a NaN for a NaN, whatever its bits), with the counts of NaN
// results and of those that differed in bits. An input on which the IR program has no value (a
// conversion or a bit cast of exp without a value) is skipped and counted: the Rust function
// is not called on it, and nothing is claimed of its result there.
//
// Usage: bumps_cpu VECTORS_FILE. Exit code 0 if every check passed, 1 if one failed, 2 on a
// usage or input error.
use std::process::exit;

use bumps_f32::bumps_f32;

#[path = "../../scripts/f32_results.rs"]
mod f32_results;
use f32_results::Agreement;

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() != 2 {
        eprintln!("usage: bumps_cpu VECTORS_FILE");
        exit(2);
    }
    if let Err(e) = f32_results::self_test() {
        eprintln!("scripts/f32_results.rs: {e}");
        exit(2);
    }
    let path = &args[1];
    let text = std::fs::read_to_string(path).unwrap_or_else(|e| {
        eprintln!("cannot read {path}: {e}");
        exit(2);
    });
    let parse = |w: &str| -> u32 {
        w.parse().unwrap_or_else(|_| {
            eprintln!("{path}: not a u32: {w}");
            exit(2);
        })
    };
    // Every vector is compared (and counted), not only up to the first that differs.
    let mut agree = Agreement::default();
    let mut none = 0;
    for line in text.lines() {
        let row: Vec<&str> = line.split_whitespace().collect();
        if row.len() != 3 {
            eprintln!("{path}: expected 3 fields: {line}");
            exit(2);
        }
        let (a, b) = (parse(row[0]), parse(row[1]));
        if row[2] == "none" {
            none += 1;
            continue;
        }
        let want = parse(row[2]);
        let z = bumps_f32(f32::from_bits(a), f32::from_bits(b)).to_bits();
        if !agree.compare(z, want) && agree.mismatched <= 5 {
            println!("mismatch: a={a:#010x} b={b:#010x}: Rust {z:#010x}, Lean {want:#010x}");
        }
    }
    if agree.compared == 0 {
        eprintln!("{path}: no vectors with a value");
        exit(2);
    }
    println!("{}", agree.line("bumps vectors"));
    if agree.mismatched > 0 {
        exit(1);
    }
    println!("vectors matched by the compiled Rust bumps_f32: {} ({none} without a value skipped)", agree.compared);
}
