// Checks the generated exponent_f32 (crate `exponent_f32`, built from the emitted
// out/exponent_f32.rs, or from a mutant of it) in one of two modes:
//
// * `vectors FILE`: against the test vectors computed from the IR's semantics (`lake exe
//   generate bits-vectors`: lines "x z", decimal bit patterns, z the value of the IR program, or
//   "x none" where the IR program has no value), under the equality of scripts/f32_results.rs
//   (equal bits on results that are not NaN, the sign of zero included; a NaN for a NaN, whatever
//   its bits). The inputs without an IR value are counted and not compared;
// * `exponent`: on every f32 bit pattern with the sign bit clear, against a reference that does
//   not read the bits of x: for a positive normal x, floor(f64::log2(x)), which must also satisfy
//   2^z <= x < 2^(z+1) with f64::powi; -127 for +0 and the positive subnormals; 128 for +inf and
//   the NaNs with the sign bit clear. The classes are those of f32::classify.
//
// Usage: bits_cpu (vectors FILE | exponent). Exit code 0 if every check passed, 1 if one failed,
// 2 on a usage or input error.
use std::num::FpCategory;
use std::process::exit;

use exponent_f32::exponent_f32;

#[path = "../../scripts/f32_results.rs"]
mod f32_results;
use f32_results::Agreement;

fn vectors(path: &str) {
    let text = std::fs::read_to_string(path).unwrap_or_else(|e| {
        eprintln!("cannot read {path}: {e}");
        exit(2);
    });
    let mut agree = Agreement::default();
    let mut without = 0u64;
    for line in text.lines() {
        let row: Vec<&str> = line.split_whitespace().collect();
        if row.len() != 2 {
            eprintln!("{path}: expected 2 fields: {line}");
            exit(2);
        }
        let parse = |w: &str| -> u32 {
            w.parse().unwrap_or_else(|_| {
                eprintln!("{path}: not a u32: {w}");
                exit(2);
            })
        };
        let x = parse(row[0]);
        if row[1] == "none" {
            without += 1;
            continue;
        }
        let want = parse(row[1]);
        let z = exponent_f32(f32::from_bits(x)).to_bits();
        if !agree.compare(z, want) && agree.mismatched <= 5 {
            println!("mismatch: x={x:#010x}: Rust {z:#010x}, Lean {want:#010x}");
        }
    }
    if agree.compared == 0 {
        eprintln!("{path}: no vectors");
        exit(2);
    }
    println!("{}", agree.line("bits vectors"));
    println!("bits vectors without an IR value: {without}");
    if agree.mismatched > 0 {
        exit(1);
    }
    println!("vectors matched by the compiled Rust exponent_f32: {}", agree.compared);
}

/// Counts of one part of the inputs: positive normal, zero or subnormal, infinite or NaN, and
/// mismatched.
#[derive(Default, Clone, Copy)]
struct Counts {
    normal: u64,
    low: u64,
    high: u64,
    mismatched: u64,
    first: Option<u32>,
}

fn check(b: u32) -> (usize, bool) {
    let x = f32::from_bits(b);
    let z = exponent_f32(x);
    match x.classify() {
        FpCategory::Normal => {
            let r = f64::from(x).log2().floor();
            let ok = z.fract() == 0.0 && f64::from(z) == r && {
                let e = z as i32;
                2f64.powi(e) <= f64::from(x) && f64::from(x) < 2f64.powi(e + 1)
            };
            (0, ok)
        }
        FpCategory::Zero | FpCategory::Subnormal => (1, z == -127.0),
        FpCategory::Infinite | FpCategory::Nan => (2, z == 128.0),
    }
}

fn exponent() {
    let n: u64 = 1 << 31;
    let threads = std::thread::available_parallelism().map_or(1, |p| p.get()) as u64;
    let parts: Vec<Counts> = std::thread::scope(|scope| {
        let handles: Vec<_> = (0..threads)
            .map(|t| {
                scope.spawn(move || {
                    let mut c = Counts::default();
                    for i in (n * t / threads)..(n * (t + 1) / threads) {
                        let b = i as u32;
                        let (class, ok) = check(b);
                        match class {
                            0 => c.normal += 1,
                            1 => c.low += 1,
                            _ => c.high += 1,
                        }
                        if !ok {
                            c.mismatched += 1;
                            c.first.get_or_insert(b);
                        }
                    }
                    c
                })
            })
            .collect();
        handles.into_iter().map(|h| h.join().unwrap()).collect()
    });
    let mut c = Counts::default();
    for p in parts {
        c.normal += p.normal;
        c.low += p.low;
        c.high += p.high;
        c.mismatched += p.mismatched;
        if c.first.is_none() {
            c.first = p.first;
        }
    }
    println!(
        "exponent: {} values with the sign bit clear: {} normal, {} zero or subnormal, {} infinite or NaN; {} mismatched",
        c.normal + c.low + c.high,
        c.normal,
        c.low,
        c.high,
        c.mismatched
    );
    if let Some(b) = c.first {
        println!("first mismatch: x={b:#010x}: Rust {:#010x}", exponent_f32(f32::from_bits(b)).to_bits());
        exit(1);
    }
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    match args.iter().map(String::as_str).collect::<Vec<_>>().as_slice() {
        ["vectors", path] => vectors(path),
        ["exponent"] => exponent(),
        _ => {
            eprintln!("usage: bits_cpu (vectors FILE | exponent)");
            exit(2);
        }
    }
}
