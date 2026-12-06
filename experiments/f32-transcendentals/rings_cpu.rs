// Checks the generated rings_f32 (crate `rings_f32`, built from the emitted out/rings_f32.rs, or
// from a mutant of it) in one of two modes:
//
// * `vectors FILE`: against the test vectors computed from the IR's semantics (`lake exe
//   generate rings-vectors`: lines "x z", decimal bit patterns, z the value of the IR program),
//   under the equality of scripts/f32_results.rs (equal bits on results that are not NaN, the
//   sign of zero included; a NaN for a NaN, whatever its bits), with the counts of NaN results
//   and of those that differed in bits;
// * `bound`: against the proven error bound, |z - sin(ln x)| <= 4.2u + 5.5u |ln x|
//   (ExpF32.RingsBound.rings_f32_error, in experiments/exp-f32), on every f32 value x with
//   1/16 <= x <= 16, with f64::sin(f64::ln(x)) as the reference and f64::ln(x) in the bound,
//   and a margin of 2^-40 for them. It prints the number of values outside the bound and the
//   largest errors: absolute in u = 2^-24, in ULP of the reference (the spacing of the f32
//   values at its magnitude), and relative in u (where the reference is not zero), each with
//   the input where it occurred.
//
// Usage: rings_cpu (vectors FILE | bound). Exit code 0 if every check passed, 1 if one failed,
// 2 on a usage or input error.
use std::process::exit;

use rings_f32::rings_f32;

#[path = "../../scripts/f32_results.rs"]
mod f32_results;
use f32_results::Agreement;

/// The bit patterns of 1/16 and 16: every pattern between them is a value of the range.
const LO_BITS: u32 = 0x3D80_0000;
const HI_BITS: u32 = 0x4180_0000;

fn vectors(path: &str) {
    let text = std::fs::read_to_string(path).unwrap_or_else(|e| {
        eprintln!("cannot read {path}: {e}");
        exit(2);
    });
    let mut agree = Agreement::default();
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
        if row.len() != 2 {
            eprintln!("{path}: expected 2 fields: {line}");
            exit(2);
        }
        let z = rings_f32(f32::from_bits(row[0])).to_bits();
        if !agree.compare(z, row[1]) && agree.mismatched <= 5 {
            println!("mismatch: x={:#010x}: Rust {z:#010x}, Lean {:#010x}", row[0], row[1]);
        }
    }
    if agree.compared == 0 {
        eprintln!("{path}: no vectors");
        exit(2);
    }
    println!("{}", agree.line("rings vectors"));
    if agree.mismatched > 0 {
        exit(1);
    }
    println!("vectors matched by the compiled Rust rings_f32: {}", agree.compared);
}

/// The spacing of the f32 values at the magnitude of `r` (2^-149 below the normal range).
fn ulp(r: f64) -> f64 {
    let e = ((r.abs().to_bits() >> 52) & 0x7ff) as i32 - 1023;
    f64::from(e.max(-126) - 23).exp2()
}

/// A largest error and the input where it occurred.
#[derive(Default, Clone, Copy)]
struct Worst {
    value: f64,
    at: u32,
}

impl Worst {
    fn see(&mut self, v: f64, x: u32) {
        if v > self.value {
            *self = Worst { value: v, at: x };
        }
    }
    fn merge(&mut self, o: Worst) {
        self.see(o.value, o.at);
    }
}

#[derive(Default)]
struct Measure {
    outside: u64,
    abs_u: Worst,
    ulp: Worst,
    rel_u: Worst,
}

fn bound() {
    let u = (-24f64).exp2();
    let margin = (-40f64).exp2();
    let n = u64::from(HI_BITS - LO_BITS) + 1;
    let threads = std::thread::available_parallelism().map_or(1, |p| p.get()) as u64;
    let parts: Vec<Measure> = std::thread::scope(|scope| {
        let handles: Vec<_> = (0..threads)
            .map(|t| {
                scope.spawn(move || {
                    let mut m = Measure::default();
                    for i in (n * t / threads)..(n * (t + 1) / threads) {
                        let bits = LO_BITS + i as u32;
                        let x = f32::from_bits(bits);
                        let l = f64::from(x).ln();
                        let r = l.sin();
                        let z = rings_f32(x);
                        let d = (f64::from(z) - r).abs();
                        let tol = (4.2 + 5.5 * l.abs()) * u + margin;
                        if !(z.is_finite() && d <= tol) {
                            m.outside += 1;
                            if m.outside <= 3 {
                                println!("outside the bound: x={bits:#010x}: {z} against {r}");
                            }
                        }
                        if d.is_finite() {
                            m.abs_u.see(d / u, bits);
                            m.ulp.see(d / ulp(r), bits);
                            if r != 0.0 {
                                m.rel_u.see(d / r.abs() / u, bits);
                            }
                        }
                    }
                    m
                })
            })
            .collect();
        handles.into_iter().map(|h| h.join().expect("a thread of the measurement panicked")).collect()
    });
    let mut m = Measure::default();
    for p in parts {
        m.outside += p.outside;
        m.abs_u.merge(p.abs_u);
        m.ulp.merge(p.ulp);
        m.rel_u.merge(p.rel_u);
    }
    println!(
        "rings bound: {n} values, {} outside 4.2u + 5.5u |ln x| + 2^-40, largest absolute error {:.4} u (x={:#010x}), {:.4} ULP (x={:#010x}), largest relative error {:.4} u (x={:#010x})",
        m.outside, m.abs_u.value, m.abs_u.at, m.ulp.value, m.ulp.at, m.rel_u.value, m.rel_u.at
    );
    if m.outside > 0 {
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
            eprintln!("usage: rings_cpu (vectors FILE | bound)");
            exit(2);
        }
    }
}
