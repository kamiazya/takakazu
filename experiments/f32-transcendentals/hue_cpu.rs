// Checks the generated hue kernel (crate `hue_f32`, built from the emitted out/hue_f32.rs, or from
// a mutant of it: `hue_cos_f32(a, b)` and `hue_sin_f32(a, b)`, cos and sin of the guarded
// atan2(b, a)) in one of two modes:
//
// * `vectors FILE`: against the test vectors computed from the IR's semantics (`lake exe
//   generate hue-vectors`: lines "a b c s", decimal bit patterns), under the equality of
//   scripts/f32_results.rs (equal bits on results that are not NaN; a NaN for a NaN);
// * `bound`: on S5 (PREREGISTRATION-atan2.md, section 10), against the absolute bound
//   BOUND_U u + 2^-149, plus a margin of 2^-40 for the reference (BOUND_U = 18, the integer above
//   4.2 + pi C for the C = 4.1 of atan2; the bound is proven in ExpF32.HueBound, README.md),
//   where the program's guard 10^-12 < a*a + b*b holds (computed in f32, as the program does),
//   with the reference a / hypot(a, b) and b / hypot(a, b) in f64; where it does not, the
//   results must be 1 and 0 exactly. S5 is drawn with SplitMix64 from the seed
//   0x6875650000000000 plus the index of the part: (a) 2^26 pairs with a and b uniform on the grid
//   k 2^-24 of [-0.5, 0.5), k an integer (24-bit values); (b) 2^22 pairs of uniform finite bit
//   patterns; (c) 2^20 pairs with a^2 + b^2 within a factor of 2 of 10^-12 (the squared radius
//   uniform in [10^-12 / 2, 2 10^-12] and the angle uniform, computed in f64 and rounded to f32).
//
// Usage: hue_cpu (vectors FILE | bound). Exit code 0 if every check passed, 1 if one failed, 2
// on a usage or input error.
use std::process::exit;

use hue_f32::{hue_cos_f32, hue_sin_f32};

#[path = "../../scripts/f32_results.rs"]
mod f32_results;
use f32_results::Agreement;

/// The constant of the bound, in u: 4.2 + pi C rounded up to an integer.
const BOUND_U: f64 = 18.0;

/// The seed of the part `i` of S5.
const SEED: u64 = 0x6875_6500_0000_0000;

/// The sizes of the parts (a) to (c) of S5.
const S5_SIZES: [u64; 3] = [1 << 26, 1 << 22, 1 << 20];

fn read_rows(path: &str) -> Vec<[u32; 4]> {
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
        if row.len() != 4 {
            eprintln!("{path}: expected 4 fields: {line}");
            exit(2);
        }
        rows.push([row[0], row[1], row[2], row[3]]);
    }
    if rows.is_empty() {
        eprintln!("{path}: no vectors");
        exit(2);
    }
    rows
}

fn vectors(path: &str) {
    let (mut ac, mut as_) = (Agreement::default(), Agreement::default());
    for [a, b, c, s] in read_rows(path) {
        let (af, bf) = (f32::from_bits(a), f32::from_bits(b));
        let (gc, gs) = (hue_cos_f32(af, bf).to_bits(), hue_sin_f32(af, bf).to_bits());
        if !ac.compare(gc, c) && ac.mismatched <= 5 {
            println!("mismatch: cos a={a:#010x} b={b:#010x}: Rust {gc:#010x}, Lean {c:#010x}");
        }
        if !as_.compare(gs, s) && as_.mismatched <= 5 {
            println!("mismatch: sin a={a:#010x} b={b:#010x}: Rust {gs:#010x}, Lean {s:#010x}");
        }
    }
    println!("{}", ac.line("hue cos vectors"));
    println!("{}", as_.line("hue sin vectors"));
    if ac.mismatched + as_.mismatched > 0 {
        exit(1);
    }
    println!("vectors matched by the compiled Rust hue_cos_f32 and hue_sin_f32: {}", ac.compared);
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

/// A value of the grid k 2^-24 in [-0.5, 0.5): k = (w >> 40) - 2^23.
fn grid(w: u64) -> f32 {
    ((w >> 40) as i64 - (1 << 23)) as f32 / 16_777_216.0
}

/// A finite bit pattern: a sign and a magnitude below that of +inf.
fn finite(w: u64) -> f32 {
    f32::from_bits((((w & 1) as u32) << 31) | ((w >> 1) % 0x7F80_0000) as u32)
}

/// A uniform f64 in [0, 1) from 53 bits of `w`.
fn unit(w: u64) -> f64 {
    (w >> 11) as f64 / 9_007_199_254_740_992.0
}

/// The pair of the part `i` of S5, drawn from `g` (two draws each).
fn s5_pair(i: usize, g: &mut SplitMix64) -> (f32, f32) {
    let (w1, w2) = (g.next(), g.next());
    match i {
        0 => (grid(w1), grid(w2)),
        1 => (finite(w1), finite(w2)),
        _ => {
            let r = (1e-12 * (0.5 + 1.5 * unit(w1))).sqrt();
            let phi = std::f64::consts::TAU * unit(w2);
            ((r * phi.cos()) as f32, (r * phi.sin()) as f32)
        }
    }
}

/// The measurement of a set of pairs.
#[derive(Default, Clone, Copy)]
struct Measure {
    pairs: u64,
    guarded: u64,
    outside: u64,
    worst: [f64; 2],
    worst_at: [(u32, u32); 2],
}

impl Measure {
    fn merge(&mut self, o: Measure) {
        self.pairs += o.pairs;
        self.guarded += o.guarded;
        self.outside += o.outside;
        for k in 0..2 {
            if o.worst[k] > self.worst[k] {
                self.worst[k] = o.worst[k];
                self.worst_at[k] = o.worst_at[k];
            }
        }
    }

    fn add(&mut self, a: f32, b: f32) {
        self.pairs += 1;
        let zs = [hue_cos_f32(a, b), hue_sin_f32(a, b)];
        let guard = 1e-12_f32 < a * a + b * b;
        let tol = BOUND_U * (-24f64).exp2() + (-149f64).exp2() + (-40f64).exp2();
        let refs = if guard {
            let h = f64::from(a).hypot(f64::from(b));
            [f64::from(a) / h, f64::from(b) / h]
        } else {
            [1.0, 0.0]
        };
        let mut out = false;
        for k in 0..2 {
            let z = f64::from(zs[k]);
            let d = (z - refs[k]).abs();
            out |= if guard { !(zs[k].is_finite() && d <= tol) } else { z.to_bits() != refs[k].to_bits() };
            if d / (-24f64).exp2() > self.worst[k] {
                self.worst[k] = d / (-24f64).exp2();
                self.worst_at[k] = (a.to_bits(), b.to_bits());
            }
        }
        self.guarded += u64::from(guard);
        if out {
            self.outside += 1;
            if self.outside <= 3 {
                println!("outside the bound: a={:#010x} b={:#010x}: {:e} {:e}", a.to_bits(), b.to_bits(), zs[0], zs[1]);
            }
        }
    }

    fn line(&self, label: &str) -> String {
        format!(
            "{label}: {} pairs, {} with the guard, {} outside {BOUND_U}u + 2^-149 + 2^-40, largest absolute error cos {:.4} u (a={:#010x} b={:#010x}), sin {:.4} u (a={:#010x} b={:#010x})",
            self.pairs, self.guarded, self.outside, self.worst[0], self.worst_at[0].0, self.worst_at[0].1,
            self.worst[1], self.worst_at[1].0, self.worst_at[1].1
        )
    }
}

/// Runs the part `i` of S5 split among threads; each thread jumps the generator to its start.
fn part(i: usize, n: u64) -> Measure {
    let threads = std::thread::available_parallelism().map_or(1, |p| p.get()) as u64;
    let parts: Vec<Measure> = std::thread::scope(|scope| {
        let handles: Vec<_> = (0..threads)
            .map(|t| {
                scope.spawn(move || {
                    let (start, end) = (n * t / threads, n * (t + 1) / threads);
                    let mut g = SplitMix64((SEED + i as u64).wrapping_add(start.wrapping_mul(2).wrapping_mul(0x9E37_79B9_7F4A_7C15)));
                    let mut m = Measure::default();
                    for _ in start..end {
                        let (a, b) = s5_pair(i, &mut g);
                        m.add(a, b);
                    }
                    m
                })
            })
            .collect();
        handles.into_iter().map(|h| h.join().expect("a thread of the measurement panicked")).collect()
    });
    let mut m = Measure::default();
    for p in parts {
        m.merge(p);
    }
    m
}

fn bound() {
    let names = ["S5 (a)", "S5 (b)", "S5 (c)"];
    let mut total = Measure::default();
    for (i, &n) in S5_SIZES.iter().enumerate() {
        let m = part(i, n);
        println!("{}", m.line(names[i]));
        total.merge(m);
    }
    println!("{}", total.line("hue bound total"));
    if total.outside > 0 {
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
        ["pairs", part, n] => {
            // The first n pairs of the part (0 or 1) of S5, as the generator prints them.
            let (i, n): (usize, u64) = (part.parse().unwrap_or(9), n.parse().unwrap_or(0));
            if i > 1 {
                eprintln!("part must be 0 or 1");
                exit(2);
            }
            let mut g = SplitMix64(SEED + i as u64);
            for _ in 0..n {
                let (a, b) = s5_pair(i, &mut g);
                println!("{} {}", a.to_bits(), b.to_bits());
            }
        }
        _ => {
            eprintln!("usage: hue_cpu (vectors FILE | bound | pairs PART N)");
            exit(2);
        }
    }
}
