// Checks the generated sin_f32 and cos_f32 (crate `sincos_f32`, built from the emitted
// out/sincos_f32.rs, or from a mutant of it) in one of two modes:
//
// * `vectors FILE`: against the test vectors computed from the IR's semantics (`lake exe
//   generate sincos-vectors`: lines "x s c", decimal bit patterns, s and c the values of the IR
//   programs), under the equality of scripts/f32_results.rs (equal bits on results that are not
//   NaN, the sign of zero included; a NaN for a NaN, whatever its bits), with the counts of NaN
//   results and of those that differed in bits;
// * `bound`: against the proven error bound, 4.2u relative (ExpF32.SinCosBound.sin_f32_error and
//   cos_f32_error, in experiments/exp-f32), on every f32 value x with |x| <= pi, with f64::sin and f64::cos as the
//   references and a margin of 2^-40 relative for them. It prints the number of values outside
//   the bound for each function, and the largest relative error, in u = 2^-24 and in ULP of
//   the reference (the spacing of the f32 values at its magnitude).
//
// Usage: sincos_cpu (vectors FILE | bound). Exit code 0 if every check passed, 1 if one failed,
// 2 on a usage or input error.
use std::process::exit;

use sincos_f32::{cos_f32, sin_f32};

#[path = "../../scripts/f32_results.rs"]
mod f32_results;
use f32_results::Agreement;

/// The bit pattern of the largest f32 value below pi: every pattern from 0 to it, with either
/// sign, is a value of the domain |x| <= pi.
const MAX_BITS: u32 = 0x4049_0FDA;

/// The proven bound, in u.
const BOUND_U: f64 = 4.2;

fn vectors(path: &str) {
    let text = std::fs::read_to_string(path).unwrap_or_else(|e| {
        eprintln!("cannot read {path}: {e}");
        exit(2);
    });
    let mut sins = Agreement::default();
    let mut coss = Agreement::default();
    for line in text.lines() {
        let row: Vec<u32> = line
            .split_whitespace()
            .map(|w| {
                w.parse().unwrap_or_else(|_| {
                    eprintln!("{path}: not a u32: {w}");
                    exit(2);
                })
            })
            .collect();
        if row.len() != 3 {
            eprintln!("{path}: expected 3 fields: {line}");
            exit(2);
        }
        let x = f32::from_bits(row[0]);
        let (s, c) = (sin_f32(x).to_bits(), cos_f32(x).to_bits());
        if !sins.compare(s, row[1]) && sins.mismatched <= 5 {
            println!("sin mismatch: x={:#010x}: Rust {s:#010x}, Lean {:#010x}", row[0], row[1]);
        }
        if !coss.compare(c, row[2]) && coss.mismatched <= 5 {
            println!("cos mismatch: x={:#010x}: Rust {c:#010x}, Lean {:#010x}", row[0], row[2]);
        }
    }
    if sins.compared == 0 {
        eprintln!("{path}: no vectors");
        exit(2);
    }
    println!("{}", sins.line("sin vectors"));
    println!("{}", coss.line("cos vectors"));
    if sins.mismatched > 0 || coss.mismatched > 0 {
        exit(1);
    }
    println!("vectors matched by the compiled Rust sin_f32 and cos_f32: {}", sins.compared);
}

/// The spacing of the f32 values at the magnitude of `r` (2^-149 below the normal range).
fn ulp(r: f64) -> f64 {
    let e = ((r.abs().to_bits() >> 52) & 0x7ff) as i32 - 1023;
    f64::from(e.max(-126) - 23).exp2()
}

/// The measurement of one function against its reference on the domain.
#[derive(Default)]
struct Measure {
    outside: u64,
    worst_u: f64,
    worst_ulp: f64,
}

impl Measure {
    fn merge(&mut self, o: Measure) {
        self.outside += o.outside;
        self.worst_u = self.worst_u.max(o.worst_u);
        self.worst_ulp = self.worst_ulp.max(o.worst_ulp);
    }

    fn add(&mut self, name: &str, x: f32, z: f32, r: f64, tol: f64) {
        let d = (f64::from(z) - r).abs();
        let ok = z.is_finite() && (if r == 0.0 { z == 0.0 } else { d <= tol * r.abs() });
        if !ok {
            self.outside += 1;
            if self.outside <= 3 {
                println!("{name} outside the bound: x={:#010x}: {z} against {r}", x.to_bits());
            }
        }
        if r != 0.0 && d.is_finite() {
            self.worst_u = self.worst_u.max(d / r.abs() / (-24f64).exp2());
            self.worst_ulp = self.worst_ulp.max(d / ulp(r));
        }
    }
}

fn bound() {
    // The proven bound, plus 2^-40 for the references f64::sin and f64::cos, whose precision
    // the standard library does not specify.
    let tol = BOUND_U * (-24f64).exp2() + (-40f64).exp2();
    // The patterns 0..=MAX_BITS with either sign, split among threads; the counts and the
    // largest errors are merged.
    let n = (u64::from(MAX_BITS) + 1) * 2;
    let threads = std::thread::available_parallelism().map_or(1, |p| p.get()) as u64;
    let parts: Vec<(Measure, Measure)> = std::thread::scope(|scope| {
        let handles: Vec<_> = (0..threads)
            .map(|t| {
                scope.spawn(move || {
                    let (mut ms, mut mc) = (Measure::default(), Measure::default());
                    for i in (n * t / threads)..(n * (t + 1) / threads) {
                        let sign = if i % 2 == 0 { 0 } else { 0x8000_0000u32 };
                        let x = f32::from_bits(sign | (i / 2) as u32);
                        let xd = f64::from(x);
                        ms.add("sin", x, sin_f32(x), xd.sin(), tol);
                        mc.add("cos", x, cos_f32(x), xd.cos(), tol);
                    }
                    (ms, mc)
                })
            })
            .collect();
        handles.into_iter().map(|h| h.join().expect("a thread of the measurement panicked")).collect()
    });
    let (mut ms, mut mc) = (Measure::default(), Measure::default());
    for (s, c) in parts {
        ms.merge(s);
        mc.merge(c);
    }
    println!(
        "bound sin: {n} values, {} outside 4.2u + 2^-40, largest relative error {:.4} u, {:.4} ULP",
        ms.outside, ms.worst_u, ms.worst_ulp
    );
    println!(
        "bound cos: {n} values, {} outside 4.2u + 2^-40, largest relative error {:.4} u, {:.4} ULP",
        mc.outside, mc.worst_u, mc.worst_ulp
    );
    if ms.outside > 0 || mc.outside > 0 {
        exit(1);
    }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if let Err(e) = f32_results::self_test() {
        eprintln!("scripts/f32_results.rs: {e}");
        exit(2);
    }
    match args.iter().map(String::as_str).collect::<Vec<_>>()[1..] {
        ["vectors", path] => vectors(path),
        ["bound"] => bound(),
        _ => {
            eprintln!("usage: sincos_cpu (vectors FILE | bound)");
            exit(2);
        }
    }
}
