// Checks the generated log_f32 (crate `log_f32`, built from the emitted out/log_f32.rs) against
// the test vectors computed from the IR's semantics (`lake exe generate log-vectors`: lines
// "x z", decimal bit patterns, z the IR program's value), compared under the equality of
// scripts/f32_results.rs (equal bits on results that are not NaN, the sign of zero included; a
// NaN for a NaN, whatever its bits), and checks log_f32 against the proven error bound
// (ExpF32.LogBound.log_f32_error of experiments/exp-f32: |z - ln x| <= 5.5 u |ln x|,
// u = 2^-24) on every positive normal f32 value, with f64::ln as the reference.
//
// Usage: log_cpu VECTORS_FILE   the vectors, then the bound
//        log_cpu --bound-only   the bound only (for the negative controls, mutated copies of
//                               the emitted function, whose vectors differ)
// Exit code 0 if every check passed, 1 if one failed, 2 on a usage or input error.
use std::process::exit;
use std::thread;

use log_f32::log_f32;

#[path = "../../scripts/f32_results.rs"]
mod f32_results;
use f32_results::Agreement;

/// The positive normal numbers: the bit patterns from 2^-126 to the largest finite value.
const MIN_NORMAL: u32 = 0x0080_0000;
const MAX_FINITE: u32 = 0x7F7F_FFFF;

fn read(path: &str) -> Vec<(u32, u32)> {
    let text = std::fs::read_to_string(path).unwrap_or_else(|e| {
        eprintln!("cannot read {path}: {e}");
        exit(2);
    });
    let rows: Vec<(u32, u32)> = text
        .lines()
        .map(|line| {
            let w: Vec<u32> = line
                .split_whitespace()
                .map(|w| {
                    w.parse().unwrap_or_else(|_| {
                        eprintln!("{path}: not a u32: {w}");
                        exit(2);
                    })
                })
                .collect();
            if w.len() != 2 {
                eprintln!("{path}: expected 2 fields: {line}");
                exit(2);
            }
            (w[0], w[1])
        })
        .collect();
    if rows.is_empty() {
        eprintln!("{path}: no vectors");
        exit(2);
    }
    rows
}

/// The count of inputs in `lo..=hi`, of those outside the bound, the largest relative error
/// and its input, and the first inputs outside the bound.
fn bound(lo: u32, hi: u32) -> (u64, u64, f64, u32, Vec<u32>) {
    let u = (-24f64).exp2();
    // The proven bound 5.5u, plus 2^-40 for the reference f64::ln, whose precision the standard
    // library does not specify, both relative to |ln x|.
    let tol = 5.5 * u + (-40f64).exp2();
    let (mut count, mut outside, mut worst, mut at) = (0u64, 0u64, 0f64, lo);
    let mut first = Vec::new();
    for b in lo..=hi {
        let x = f32::from_bits(b);
        let z = log_f32(x);
        let r = f64::from(x).ln();
        let d = (f64::from(z) - r).abs();
        if !z.is_finite() || !(d <= tol * r.abs()) {
            outside += 1;
            if first.len() < 5 {
                first.push(b);
            }
        }
        if r != 0.0 && d.is_finite() && d / r.abs() > worst {
            worst = d / r.abs();
            at = b;
        }
        count += 1;
    }
    (count, outside, worst / u, at, first)
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let vectors = match args.as_slice() {
        [_, flag] if flag == "--bound-only" => None,
        [_, path] => Some(path.clone()),
        _ => {
            eprintln!("usage: log_cpu (VECTORS_FILE | --bound-only)");
            exit(2);
        }
    };
    if let Err(e) = f32_results::self_test() {
        eprintln!("scripts/f32_results.rs: {e}");
        exit(2);
    }

    if let Some(path) = vectors {
        if log_f32(1.0).to_bits() != 0 {
            println!("known value: log_f32(1) = {}, expected +0", log_f32(1.0));
            exit(1);
        }
        // Every vector is compared (and counted), not only up to the first that differs.
        let mut agree = Agreement::default();
        for (x, want) in read(&path) {
            let z = log_f32(f32::from_bits(x));
            if !agree.compare(z.to_bits(), want) && agree.mismatched <= 5 {
                println!("mismatch: x={x:#010x}: Rust {:#010x}, Lean {want:#010x}", z.to_bits());
            }
        }
        println!("{}", agree.line("log vectors"));
        if agree.mismatched > 0 {
            exit(1);
        }
        println!("log vectors matched by the compiled Rust log_f32: {}", agree.compared);
    }

    // Every positive normal value, split among threads.
    let threads = thread::available_parallelism().map_or(4, |n| n.get()) as u32;
    let span = (MAX_FINITE - MIN_NORMAL) / threads + 1;
    let handles: Vec<_> = (0..threads)
        .map(|i| {
            let lo = MIN_NORMAL + i * span;
            let hi = if i + 1 == threads { MAX_FINITE } else { lo + span - 1 };
            thread::spawn(move || bound(lo, hi))
        })
        .collect();
    let (mut count, mut outside, mut worst, mut at, mut first) = (0u64, 0u64, 0f64, 0u32, Vec::new());
    for h in handles {
        let (c, o, w, a, f) = h.join().unwrap_or_else(|_| {
            eprintln!("a thread of the bound check panicked");
            exit(2);
        });
        count += c;
        outside += o;
        if w > worst {
            worst = w;
            at = a;
        }
        first.extend(f);
    }
    for b in first.iter().take(5) {
        let x = f32::from_bits(*b);
        println!("outside the bound: x={b:#010x}: {} against {}", log_f32(x), f64::from(x).ln());
    }
    println!(
        "log bound: {count} positive normal values, {outside} outside 5.5u, largest relative error {worst:.4} u at x={at:#010x}"
    );
    if outside > 0 {
        exit(1);
    }
}
