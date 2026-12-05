// Checks the hand-written Rust prototype (crate `exact_sum`, prototype/exact_sum.rs) against
// the test vectors of `lake exe generate vectors` (lines "n x1 .. xn = w0 .. w9 flags result",
// n decimal, the rest hexadecimal), against the host's f32 arithmetic, and compares it with
// ordinary f32 summation in several orders.
//
// 1. Vectors: for each list, the accumulator in 6 orders and partitions (in order, reversed, a
//    pseudo-random permutation, and chunks of 1, 7 and 64 inputs, each accumulated on its own
//    and merged pairwise as a tree) must give the words, flags and result of the vector.
// 2. Pairs: on PAIRS pseudo-random pairs of bit patterns, exact_sum([a, b]) must agree with the
//    host's a + b under the equality of scripts/f32_results.rs (the same bits on results that
//    are not NaN, the sign of zero included; a NaN for a NaN, whatever its bits).
// 3. Exact in f64: on SHORT lists of 1 to 16 finite values whose biased exponents lie in a
//    window of 25, so that their sum is exact in f64 (at most 24 + 24 + 4 significant bits),
//    exact_sum must agree with the host's conversion of the f64 sum to f32 under that equality.
// Both print how many results were NaN on both sides and how many of those differed in bits.
// 4. Ordinary sums: on LISTS pseudo-random lists of each of two families (finite values of any
//    exponent, and values that cancel up to a few small ones, as in the vectors), the ordinary
//    f32 sum in order, reversed, pairwise and by chunks of 64, and the accumulator in the same
//    four orders and partitions. Counts the lists on which the ordinary sums differ from each
//    other and from the exact one; the accumulator must give the same bits in all four.
//
// Usage: vectors_cpu VECTORS_FILE, or vectors_cpu --pairs-control NAME, which runs the pairs
// only, with one of the host's results changed, as a control of the equality: other_nan (the
// first NaN to another NaN), nan_to_value (the first NaN to +0) or value_to_nan (the first
// result that is not a NaN to the NaN 0x7FC00000). Exit code 0 if every check passed, 1 if one
// failed, 2 on a usage or input error.
use std::process::exit;

use exact_sum::{exact_sum, Acc};

const PAIRS: u64 = 1 << 22;
const SHORT: u64 = 1 << 20;
const LISTS: u64 = 4096;

#[path = "../../scripts/f32_results.rs"]
mod f32_results;
use f32_results::{same_f32 as same, Agreement};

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

/// A finite value from the draw `r`: random sign and fraction, biased exponent in
/// [lo, lo + span), at most 254.
fn finite_of(r: u64, lo: u32, span: u32) -> f32 {
    let sign = (r >> 63) as u32;
    let e = (lo + ((r >> 23) % span as u64) as u32).min(254);
    f32::from_bits((sign << 31) | (e << 23) | (r as u32 & 0x7F_FFFF))
}

fn acc_of(xs: &[f32]) -> Acc {
    let mut a = Acc::ZERO;
    a.extend_from_slice(xs);
    a
}

/// Chunks of `size` inputs, each accumulated on its own, merged pairwise as a tree.
fn acc_chunked(xs: &[f32], size: usize) -> Acc {
    let mut level: Vec<Acc> = xs.chunks(size).map(acc_of).collect();
    if level.is_empty() {
        return Acc::ZERO;
    }
    while level.len() > 1 {
        level = level
            .chunks(2)
            .map(|p| {
                let mut a = p[0];
                if p.len() == 2 {
                    a.merge(&p[1]);
                }
                a
            })
            .collect();
    }
    level[0]
}

/// Ordinary pairwise sum (recursive halves).
fn pairwise(xs: &[f32]) -> f32 {
    match xs.len() {
        0 => 0.0,
        1 => xs[0],
        n => pairwise(&xs[..n / 2]) + pairwise(&xs[n / 2..]),
    }
}

fn ordinary(xs: &[f32]) -> f32 {
    match xs.split_first() {
        None => 0.0,
        Some((&x, rest)) => rest.iter().fold(x, |s, &y| s + y),
    }
}

fn shuffled(xs: &[f32], rng: &mut SplitMix64) -> Vec<f32> {
    let mut v = xs.to_vec();
    for i in (1..v.len()).rev() {
        let j = (rng.next() % (i as u64 + 1)) as usize;
        v.swap(i, j);
    }
    v
}

fn parse_hex(w: &str) -> u32 {
    u32::from_str_radix(w, 16).unwrap_or_else(|_| {
        eprintln!("input error: {w}");
        exit(2)
    })
}

fn check_vectors(path: &str) -> u64 {
    let text = std::fs::read_to_string(path).unwrap_or_else(|e| {
        eprintln!("cannot read {path}: {e}");
        exit(2)
    });
    let mut rng = SplitMix64(0x5045_524D);
    let mut count = 0;
    for line in text.lines() {
        let (left, right) = line.split_once(" = ").unwrap_or_else(|| {
            eprintln!("input error: {line}");
            exit(2)
        });
        let mut ws = left.split_whitespace();
        let n: usize = ws.next().and_then(|w| w.parse().ok()).unwrap_or(usize::MAX);
        let xs: Vec<f32> = ws.map(|w| f32::from_bits(parse_hex(w))).collect();
        let out: Vec<u32> = right.split_whitespace().map(parse_hex).collect();
        if xs.len() != n || out.len() != 12 {
            eprintln!("input error: {line}");
            exit(2);
        }
        let mut rev = xs.clone();
        rev.reverse();
        let ways = [
            ("in order", acc_of(&xs)),
            ("reversed", acc_of(&rev)),
            ("permuted", acc_of(&shuffled(&xs, &mut rng))),
            ("chunks of 1", acc_chunked(&xs, 1)),
            ("chunks of 7", acc_chunked(&xs, 7)),
            ("chunks of 64", acc_chunked(&xs, 64)),
        ];
        for (name, a) in ways {
            let got: Vec<u32> =
                a.words.iter().copied().chain([a.flags, a.round().to_bits()]).collect();
            if got != out {
                println!("vector mismatch ({name}) on {n} inputs: got {got:08x?}, want {out:08x?}");
                exit(1);
            }
        }
        count += 1;
    }
    count
}

/// The pairs against the host's a + b; with `control`, the first host result that it selects is
/// changed first (see the usage above).
fn check_pairs(control: Option<&str>) -> Agreement {
    let mut rng = SplitMix64(0x5041_4952);
    let mut pairs = Agreement::default();
    let mut changed = false;
    for _ in 0..PAIRS {
        let r = rng.next();
        let a = f32::from_bits(r as u32);
        let b = f32::from_bits((r >> 32) as u32);
        let got = exact_sum(&[a, b]);
        let mut host = (a + b).to_bits();
        if !changed {
            let nan = f32_results::is_nan(host);
            let to = match control {
                Some("other_nan") if nan => Some(0xFFC0_0001),
                Some("nan_to_value") if nan => Some(0),
                Some("value_to_nan") if !nan => Some(0x7FC0_0000),
                _ => None,
            };
            if let Some(w) = to {
                host = w;
                changed = true;
            }
        }
        if !pairs.compare(got.to_bits(), host) && pairs.mismatched <= 5 {
            println!("pair mismatch: {:08x} + {:08x}: got {:08x}, host {:08x}",
                a.to_bits(), b.to_bits(), got.to_bits(), host);
        }
    }
    if control.is_some() && !changed {
        eprintln!("the control found no host result to change");
        exit(2);
    }
    println!("{}", pairs.line("pairs"));
    pairs
}

fn check_short() -> u64 {
    let mut rng = SplitMix64(0x5348_4F52);
    let mut short = Agreement::default();
    for _ in 0..SHORT {
        let r = rng.next();
        let n = (r % 16 + 1) as usize;
        let lo = ((r >> 8) % 231) as u32;
        let xs: Vec<f32> = (0..n).map(|_| finite_of(rng.next(), lo, 25)).collect();
        let s64 = xs.iter().skip(1).fold(xs[0] as f64, |s, &x| s + x as f64);
        let want = s64 as f32;
        let got = exact_sum(&xs);
        if !short.compare_f32(got, want) && short.mismatched <= 5 {
            println!("short-list mismatch on {:08x?}: got {:08x}, host {:08x}",
                xs.iter().map(|x| x.to_bits()).collect::<Vec<_>>(), got.to_bits(), want.to_bits());
        }
    }
    println!("{}", short.line("short lists"));
    if short.mismatched > 0 {
        exit(1);
    }
    SHORT
}

/// Lists of a family: finite values of any exponent, or values that cancel.
fn family_list(cancel: bool, rng: &mut SplitMix64) -> Vec<f32> {
    let r = rng.next();
    if !cancel {
        let n = (r % 1024 + 1) as usize;
        return (0..n).map(|_| finite_of(rng.next(), 0, 255)).collect();
    }
    let k = (r % 512 + 1) as usize;
    let small = ((r >> 32) % 3 + 1) as usize;
    let big: Vec<f32> = (0..k).map(|_| finite_of(rng.next(), 150, 105)).collect();
    let mut xs = big.clone();
    xs.extend(big.iter().map(|x| -x));
    xs.extend((0..small).map(|_| finite_of(rng.next(), 0, 150)));
    shuffled(&xs, rng)
}

fn compare_ordinary() -> bool {
    let mut ok = true;
    for (name, cancel, seed) in [("finite", false, 0x4F52_4431u64), ("cancelling", true, 0x4F52_4432)] {
        let mut rng = SplitMix64(seed);
        let (mut differ, mut from_exact, mut exact_differ) = (0u64, 0u64, 0u64);
        for _ in 0..LISTS {
            let xs = family_list(cancel, &mut rng);
            let mut rev = xs.clone();
            rev.reverse();
            let chunked = xs.chunks(64).map(ordinary).fold(0.0f32, |s, c| s + c);
            let sums = [ordinary(&xs), ordinary(&rev), pairwise(&xs), chunked];
            let exact = [acc_of(&xs), acc_of(&rev), acc_chunked(&xs, 1), acc_chunked(&xs, 64)];
            let e = exact[0].round();
            if sums.iter().any(|&s| !same(s, sums[0])) {
                differ += 1;
            }
            if !same(sums[0], e) {
                from_exact += 1;
            }
            if exact.iter().any(|a| *a != exact[0] || !same(a.round(), e)) {
                exact_differ += 1;
            }
        }
        println!("ordinary sums, {name} lists: {LISTS} lists, {differ} with different ordinary sums across 4 orders, {from_exact} with the ordinary sum in order different from the exact sum, {exact_differ} with different exact sums across 4 orders");
        if exact_differ != 0 || differ == 0 {
            ok = false;
        }
    }
    ok
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if let Err(e) = f32_results::self_test() {
        eprintln!("scripts/f32_results.rs: {e}");
        exit(2);
    }
    if args.len() == 3 && args[1] == "--pairs-control" {
        if !["other_nan", "nan_to_value", "value_to_nan"].contains(&args[2].as_str()) {
            eprintln!("unknown control: {}", args[2]);
            exit(2);
        }
        exit(i32::from(check_pairs(Some(&args[2])).mismatched > 0));
    }
    if args.len() != 2 {
        eprintln!("usage: vectors_cpu VECTORS_FILE | vectors_cpu --pairs-control NAME");
        exit(2);
    }
    let n = check_vectors(&args[1]);
    println!("reference vectors matched in 6 orders and partitions: {n}");
    let pairs = check_pairs(None);
    if pairs.mismatched > 0 {
        exit(1);
    }
    println!("pairs equal to the host f32 sum: {}, 0 mismatched", pairs.compared);
    println!("short lists equal to the host f64 sum converted to f32: {}, 0 mismatched", check_short());
    if !compare_ordinary() {
        println!("the exact sums differ across orders, or no ordinary sums differ");
        exit(1);
    }
}
