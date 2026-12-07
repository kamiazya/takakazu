// Checks the generated atan2_f32 (crate `atan2_f32`, built from the emitted out/atan2_f32.rs,
// or from a mutant of it) in one of four modes:
//
// * `vectors FILE`: against the test vectors computed from the IR's semantics (`lake exe
//   generate atan2-vectors`: lines "y x z", decimal bit patterns, z the value of the IR program),
//   under the equality of scripts/f32_results.rs (equal bits on results that are not NaN, the
//   sign of zero included; a NaN for a NaN, whatever its bits);
// * `special`: on the 625 pairs of the special set V x V (S4 of PREREGISTRATION-atan2.md): on the
//   pairs with a zero, an infinity or a NaN, against the values of its section 4 (a table of
//   cases written here, independently of the program) and against Rust's f32::atan2; on the pairs
//   of two finite nonzero values, against the bound, with the number whose bits differ
//   from f32::atan2 as information;
// * `bound`: against the bound |z - theta| <= C u |theta| + 2^-149 with C = 4.1 (the
//   constant, Main.lean atan2C, proven by ExpF32.Atan2Bound.atan2_f32_error), with Rust's f64::atan2 of the
//   inputs as the reference theta and a margin of 2^-40 |theta| for it, on S1 (x = 1 and every
//   finite y >= +0), S2 (x = -1 and the same y) and S3 (five sets of pseudo-random pairs, drawn
//   with SplitMix64);
// * `mutant`: `special` (section 4 only) and the bound on S3, for the negative controls.
//
// The largest relative error is reported over the pairs with |theta| >= 2^-100, in u = 2^-24.
//
// Usage: atan2_cpu (vectors FILE | special | bound | mutant). Exit code 0 if every check passed,
// 1 if one failed, 2 on a usage or input error.
use std::hint::black_box;
use std::process::exit;

use atan2_f32::atan2_f32;

#[path = "../../scripts/f32_results.rs"]
mod f32_results;
use f32_results::{same, Agreement};

/// The constant C of the bound (proven: `ExpF32.Atan2Bound.atan2_f32_error` in experiments/exp-f32; README.md).
const BOUND_C: f64 = 4.1;

/// The high parts of pi/4, pi/2, 3pi/4 and pi (section 4).
const PIO4_HI: u32 = 0x3F49_0FDB;
const PIO2_HI: u32 = 0x3FC9_0FDB;
const TPIO4_HI: u32 = 0x4016_CBE4;
const PI_HI: u32 = 0x4049_0FDB;

/// The special set V of S4, the 23 values that its list names (the pre-registration counts 25;
/// see README.md, deviations): +-0, +-2^-149, +-(2^-126 - 2^-149), +-2^-126, +-0.5, +-1, +-2,
/// +-2^126, +-(2^128 - 2^104), +-inf and the NaNs 0x7FC00000, 0xFFC00000, 0x7F800001.
const V: [u32; 23] = [
    0x0000_0000, 0x8000_0000, 0x0000_0001, 0x8000_0001, 0x007F_FFFF, 0x807F_FFFF, 0x0080_0000,
    0x8080_0000, 0x3F00_0000, 0xBF00_0000, 0x3F80_0000, 0xBF80_0000, 0x4000_0000, 0xC000_0000,
    0x7E80_0000, 0xFE80_0000, 0x7F7F_FFFF, 0xFF7F_FFFF, 0x7F80_0000, 0xFF80_0000, 0x7FC0_0000,
    0xFFC0_0000, 0x7F80_0001,
];

fn is_nan(w: u32) -> bool {
    f32_results::is_nan(w)
}

fn is_inf(w: u32) -> bool {
    w & 0x7FFF_FFFF == 0x7F80_0000
}

fn is_zero(w: u32) -> bool {
    w & 0x7FFF_FFFF == 0
}

/// The value of section 4 at a pair with a zero, an infinity or a NaN, written from N1570
/// F.10.1.4; None for two finite nonzero values.
fn special_value(y: u32, x: u32) -> Option<u32> {
    let s = y & 0x8000_0000;
    let xneg = x & 0x8000_0000 != 0;
    if is_nan(x) {
        Some(x)
    } else if is_nan(y) {
        Some(y)
    } else if is_zero(y) {
        Some(s | if xneg { PI_HI } else { 0 })
    } else if is_inf(y) {
        Some(s | if is_inf(x) { if xneg { TPIO4_HI } else { PIO4_HI } } else { PIO2_HI })
    } else if is_zero(x) {
        Some(s | PIO2_HI)
    } else if is_inf(x) {
        Some(s | if xneg { PI_HI } else { 0 })
    } else {
        None
    }
}

fn read_rows(path: &str) -> Vec<[u32; 3]> {
    let text = std::fs::read_to_string(path).unwrap_or_else(|e| {
        eprintln!("cannot read {path}: {e}");
        exit(2);
    });
    let mut rows = Vec::new();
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
        rows.push([row[0], row[1], row[2]]);
    }
    if rows.is_empty() {
        eprintln!("{path}: no vectors");
        exit(2);
    }
    rows
}

fn vectors(path: &str) {
    let mut agree = Agreement::default();
    for [y, x, z] in read_rows(path) {
        let got = atan2_f32(f32::from_bits(y), f32::from_bits(x)).to_bits();
        if !agree.compare(got, z) && agree.mismatched <= 5 {
            println!("mismatch: y={y:#010x} x={x:#010x}: Rust {got:#010x}, Lean {z:#010x}");
        }
    }
    println!("{}", agree.line("atan2 vectors"));
    if agree.mismatched > 0 {
        exit(1);
    }
    println!("vectors matched by the compiled Rust atan2_f32: {}", agree.compared);
}

/// The measurement of one set of pairs against the reference.
#[derive(Default, Clone, Copy)]
struct Measure {
    pairs: u64,
    outside: u64,
    excluded: u64,
    worst_u: f64,
    worst_at: (u32, u32),
}

impl Measure {
    fn merge(&mut self, o: Measure) {
        self.pairs += o.pairs;
        self.outside += o.outside;
        self.excluded += o.excluded;
        if o.worst_u > self.worst_u {
            self.worst_u = o.worst_u;
            self.worst_at = o.worst_at;
        }
    }

    /// One pair: outside the bound when the result is not finite or too far from f64::atan2.
    /// A pair of two zeros is not in the domain of the bound, and is counted as excluded.
    fn add(&mut self, yb: u32, xb: u32) {
        if is_zero(yb) && is_zero(xb) {
            self.excluded += 1;
            return;
        }
        self.pairs += 1;
        let (y, x) = (f32::from_bits(yb), f32::from_bits(xb));
        let z = atan2_f32(y, x);
        let r = f64::from(y).atan2(f64::from(x));
        let d = (f64::from(z) - r).abs();
        let tol = (BOUND_C * (-24f64).exp2() + (-40f64).exp2()) * r.abs() + (-149f64).exp2();
        if !(z.is_finite() && d <= tol) {
            self.outside += 1;
            if self.outside <= 3 {
                println!("outside the bound: y={yb:#010x} x={xb:#010x}: {z:e} against {r:e}");
            }
        }
        if r.abs() >= (-100f64).exp2() && d.is_finite() {
            let e = d / r.abs() / (-24f64).exp2();
            if e > self.worst_u {
                self.worst_u = e;
                self.worst_at = (yb, xb);
            }
        }
    }

    fn line(&self, label: &str) -> String {
        format!(
            "{label}: {} pairs, {} outside {BOUND_C}u|theta| + 2^-149 + 2^-40|theta|, {} pairs of zeros excluded, largest relative error {:.4} u (y={:#010x} x={:#010x})",
            self.pairs, self.outside, self.excluded, self.worst_u, self.worst_at.0, self.worst_at.1
        )
    }
}

/// SplitMix64.
struct SplitMix64(u64);

impl SplitMix64 {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }
}

/// The seed of the part `i` of S3.
const SEED: u64 = 0x6174_6E32_0000_0000;

/// The sizes of the parts (a) to (e) of S3.
const S3_SIZES: [u64; 5] = [1 << 26, 1 << 27, 1 << 24, 1 << 24, 1 << 22];

fn sign_of(w: u64) -> u32 {
    ((w & 1) as u32) << 31
}

/// A finite bit pattern: a sign and a magnitude below that of +inf.
fn finite(w: u64) -> u32 {
    sign_of(w) | ((w >> 1) % 0x7F80_0000) as u32
}

/// A bit pattern with the exponent field `e`, a sign and a mantissa from `w`.
fn with_exp(w: u64, e: u64) -> u32 {
    sign_of(w) | ((e as u32) << 23) | ((w >> 1) as u32 & 0x7F_FFFF)
}

/// A normal bit pattern, its exponent field uniform in 1..=254.
fn normal(w: u64) -> u32 {
    with_exp(w, 1 + (w >> 40) % 254)
}

/// A nonzero subnormal bit pattern.
fn subnormal(w: u64) -> u32 {
    sign_of(w) | (1 + (w >> 1) % 0x7F_FFFF) as u32
}

/// The pair `j` (from 0) of the part `i` of S3, drawn from `g`; the parts are described in
/// PREREGISTRATION-atan2.md, section 7, and README.md.
fn s3_pair(i: usize, g: &mut SplitMix64) -> (u32, u32) {
    match i {
        // (a) uniform finite bit patterns
        0 => {
            let y = finite(g.next());
            (y, finite(g.next()))
        }
        // (b) exponents that differ by at most 2, the exponent of x uniform in the normal range
        1 => {
            let w1 = g.next();
            let ex = 1 + (w1 >> 40) % 254;
            let x = with_exp(w1, ex);
            let w2 = g.next();
            let ey = (ex + (w2 >> 40) % 5).saturating_sub(2).clamp(1, 254);
            (with_exp(w2, ey), x)
        }
        // (c) both exponents 125, 126 or 127 (fields 252 to 254): the scaling
        2 => {
            let w1 = g.next();
            let w2 = g.next();
            (with_exp(w1, 252 + (w1 >> 40) % 3), with_exp(w2, 252 + (w2 >> 40) % 3))
        }
        // (d) both subnormal, or one subnormal and one normal
        3 => {
            let k = g.next() % 3;
            let (w1, w2) = (g.next(), g.next());
            match k {
                0 => (subnormal(w1), subnormal(w2)),
                1 => (subnormal(w1), normal(w2)),
                _ => (normal(w1), subnormal(w2)),
            }
        }
        // (e) y within 8 bit patterns of x/2 (the fold) or of x (the diagonal), either sign
        _ => {
            let w1 = g.next();
            let x = with_exp(w1, 2 + (w1 >> 40) % 252);
            let w2 = g.next();
            // An offset from -8 to 8 bit patterns; the magnitude of x is at least 2^-125.
            let k = ((w2 >> 40) % 17) as u32;
            let half = if (w2 >> 1) & 1 == 1 { 1u32 << 23 } else { 0 };
            (sign_of(w2) | ((x & 0x7FFF_FFFF) - half + k - 8), x)
        }
    }
}

/// The pairs `start..end` of the part `i` of S3. Each pair of the part `i` takes the same
/// number of draws, so the generator jumps to the state after the earlier pairs.
fn s3_part(i: usize, start: u64, end: u64) -> impl Iterator<Item = (u32, u32)> {
    let draws: u64 = if i == 3 { 3 } else { 2 };
    let mut g = SplitMix64((SEED + i as u64).wrapping_add(start.wrapping_mul(draws).wrapping_mul(0x9E37_79B9_7F4A_7C15)));
    (start..end).map(move |_| s3_pair(i, &mut g))
}

/// Runs `f` on the indices `0..n` split among threads, and merges the measures.
fn parallel(n: u64, f: impl Fn(u64, u64) -> Measure + Sync) -> Measure {
    let threads = std::thread::available_parallelism().map_or(1, |p| p.get()) as u64;
    let parts: Vec<Measure> = std::thread::scope(|scope| {
        let f = &f;
        let handles: Vec<_> = (0..threads)
            .map(|t| scope.spawn(move || f(n * t / threads, n * (t + 1) / threads)))
            .collect();
        handles.into_iter().map(|h| h.join().expect("a thread of the measurement panicked")).collect()
    });
    let mut m = Measure::default();
    for p in parts {
        m.merge(p);
    }
    m
}

/// The sweep of S1 (`x = 1`) or S2 (`x = -1`): every finite `y >= +0`.
fn sweep(x: u32) -> Measure {
    parallel(0x7F80_0000, |a, b| {
        let mut m = Measure::default();
        for y in a..b {
            m.add(y as u32, x);
        }
        m
    })
}

fn s3(total: &mut Measure) -> bool {
    let names = ["S3 (a)", "S3 (b)", "S3 (c)", "S3 (d)", "S3 (e)"];
    let mut ok = true;
    for (i, &n) in S3_SIZES.iter().enumerate() {
        let m = parallel(n, |a, b| {
            let mut m = Measure::default();
            for (y, x) in s3_part(i, a, b) {
                m.add(y, x);
            }
            m
        });
        println!("{}", m.line(names[i]));
        ok &= m.outside == 0;
        total.merge(m);
    }
    ok
}

fn bound() {
    let mut total = Measure::default();
    let s1 = sweep(0x3F80_0000);
    println!("{}", s1.line("S1"));
    let s2 = sweep(0xBF80_0000);
    println!("{}", s2.line("S2"));
    total.merge(s1);
    total.merge(s2);
    s3(&mut total);
    println!("{}", total.line("bound total"));
    if total.outside > 0 {
        exit(1);
    }
}

/// S4: the special pairs. With `rust`, also against f32::atan2.
fn special(rust: bool) -> bool {
    let (mut sec4, mut vs_rust, mut finite) = (Agreement::default(), Agreement::default(), Measure::default());
    let (mut finite_differ, mut finite_pairs) = (0u64, 0u64);
    for &y in &V {
        for &x in &V {
            // black_box: the values of the libm function are those of a call at run time, not
            // of a constant folded by the compiler.
            let (yf, xf) = (black_box(f32::from_bits(y)), black_box(f32::from_bits(x)));
            let z = atan2_f32(yf, xf).to_bits();
            let r = yf.atan2(xf).to_bits();
            match special_value(y, x) {
                Some(want) => {
                    if !sec4.compare(z, want) && sec4.mismatched <= 5 {
                        println!("special value: y={y:#010x} x={x:#010x}: Rust {z:#010x}, section 4 {want:#010x}");
                    }
                    if rust && !vs_rust.compare(r, want) && vs_rust.mismatched <= 5 {
                        println!("f32::atan2 differs from section 4: y={y:#010x} x={x:#010x}: {r:#010x}, section 4 {want:#010x}");
                    }
                }
                None => {
                    finite_pairs += 1;
                    finite_differ += u64::from(!same(z, r));
                }
            }
            // The pairs of finite values, not both zero, are in the domain of the bound.
            if !is_nan(y) && !is_nan(x) && !is_inf(y) && !is_inf(x) {
                finite.add(y, x);
            }
        }
    }
    println!("{}", sec4.line("S4 against section 4"));
    if rust {
        println!("{}", vs_rust.line("S4 f32::atan2 against section 4"));
        println!(
            "S4 finite nonzero pairs with other bits than f32::atan2: {finite_differ} of {finite_pairs}"
        );
        for (y, x) in [(0x3F80_0000u32, 0x8000_0001u32), (0x7F7F_FFFF, 0xBF80_0000), (0x7F7F_FFFF, 0x8000_0001)] {
            let (yf, xf) = (black_box(f32::from_bits(y)), black_box(f32::from_bits(x)));
            println!(
                "S4 y={y:#010x} x={x:#010x}: atan2_f32 {:#010x}, f32::atan2 {:#010x}",
                atan2_f32(yf, xf).to_bits(),
                yf.atan2(xf).to_bits()
            );
        }
    }
    println!("{}", finite.line("S4 bound"));
    sec4.mismatched == 0 && vs_rust.mismatched == 0 && finite.outside == 0
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if let Err(e) = f32_results::self_test() {
        eprintln!("scripts/f32_results.rs: {e}");
        exit(2);
    }
    match args.iter().map(String::as_str).collect::<Vec<_>>()[1..] {
        ["vectors", path] => vectors(path),
        ["special"] => {
            if !special(true) {
                exit(1);
            }
        }
        ["bound"] => bound(),
        ["mutant"] => {
            let ok = special(false);
            let mut total = Measure::default();
            let ok3 = s3(&mut total);
            println!("{}", total.line("mutant S3 total"));
            if !(ok && ok3) {
                exit(1);
            }
        }
        ["pairs", part, n] => {
            // The first n pairs of the part (0 to 4) of S3, as the generator prints them.
            let (i, n): (usize, u64) = (part.parse().unwrap_or(9), n.parse().unwrap_or(0));
            if i > 4 {
                eprintln!("part must be 0 to 4");
                exit(2);
            }
            for (y, x) in s3_part(i, 0, n) {
                println!("{y} {x}");
            }
        }
        _ => {
            eprintln!("usage: atan2_cpu (vectors FILE | special | bound | mutant | pairs PART N)");
            exit(2);
        }
    }
}
