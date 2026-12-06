// Tests the emitted Rust of experiments/fixed-point on the CPU, and measures it.
//
// Usage: vectors_cpu VECTORS_FILE
//
// 1. Against the model: every line of `generate vectors` must hold for the compiled functions:
//    `k x0 .. x4 floor nearest` (fir_floor and fir_nearest on the i32 bits of the encoded
//    inputs), `f b0 .. b4 r` (fir_f32 on binary32 bit patterns, under the equality of
//    scripts/f32_results.rs: equal bits on results that are not NaN, the sign of zero included,
//    and a NaN for a NaN whatever its bits; the counts are printed as "binary32 vectors: C
//    results compared, N both NaN (D of them with different bits), M mismatched"), and `e a d X`
//    (the encoder `encode` below, nearest-even of a * 2^13 / d, against FixedPoint.Plan.encode).
// 2. A comparison, measured, not proven: on pseudo-random input vectors a_i / d in [-4, 4]
//    (SplitMix64; half with d = 2^20, half with d = 10^6), the fixed-point results of the
//    encoded inputs against the exact value of the filter, checked exactly against the
//    tolerance 3/2000 in i128 arithmetic, and the largest errors of fir_floor, fir_nearest and
//    fir_f32 (the inputs rounded to the nearest binary32 from the exact rationals; its error
//    measured in binary64 against the exact value converted to binary64). rn32 is checked
//    against the conversion through binary64 where that rounds once (d = 2^20).
//
// Exit code 0 if every comparison held and no result missed the tolerance, 1 otherwise, 2 on
// a usage error.
use fixed_point::*;
use std::process::exit;

#[path = "../../scripts/f32_results.rs"]
mod f32_results;
use f32_results::Agreement;

/// The numerators of the coefficients, over 35.
const B: [i128; 5] = [-3, 12, 17, 12, -3];

/// a / d with 13 fractional bits, rounded to nearest-even (FixedPoint.Plan.encode).
fn encode(a: i64, d: u64) -> i64 {
    let n = i128::from(a) * 8192;
    let d = i128::from(d);
    let (q, r) = (n.div_euclid(d), n.rem_euclid(d));
    let up = 2 * r > d || (2 * r == d && q.rem_euclid(2) == 1);
    (q + i128::from(up)) as i64
}

/// The binary32 value nearest to a / d (ties to even), for 2^-100 < |a / d| < 2^100.
fn rn32(a: i64, d: u64) -> f32 {
    if a == 0 {
        return 0.0;
    }
    let num = u128::from(a.unsigned_abs());
    let den = u128::from(d);
    // k such that 2^23 <= num * 2^k / den < 2^24, num * 2^k or den * 2^-k kept in u128
    let mut k: i32 = 0;
    let scaled = |k: i32| -> (u128, u128) {
        if k >= 0 {
            ((num << k) / den, (num << k) % den)
        } else {
            (num / (den << -k), num % (den << -k))
        }
    };
    while scaled(k).0 >= 1 << 24 {
        k -= 1;
    }
    while scaled(k).0 < 1 << 23 {
        k += 1;
    }
    let (mut q, r) = scaled(k);
    let half = if k >= 0 { den } else { den << -k };
    if 2 * r > half || (2 * r == half && q % 2 == 1) {
        q += 1;
    }
    let v = (q as f64) * (2f64).powi(-k);
    let v = v as f32; // exact: q < 2^25 and a power of two
    if a < 0 {
        -v
    } else {
        v
    }
}

fn splitmix64(s: &mut u64) -> u64 {
    *s = s.wrapping_add(0x9e37_79b9_7f4a_7c15);
    let mut z = *s;
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}

fn parse<T: std::str::FromStr>(s: &str, line: &str) -> T {
    s.parse().unwrap_or_else(|_| {
        eprintln!("bad field {s:?} in line: {line}");
        exit(2)
    })
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() != 2 {
        eprintln!("usage: vectors_cpu VECTORS_FILE");
        exit(2);
    }
    if let Err(e) = f32_results::self_test() {
        eprintln!("scripts/f32_results.rs: {e}");
        exit(2);
    }
    let text = std::fs::read_to_string(&args[1]).unwrap_or_else(|e| {
        eprintln!("{}: {e}", args[1]);
        exit(2)
    });

    // 1. Against the model.
    let (mut nk, mut nf, mut ne, mut mismatches) = (0usize, 0usize, 0usize, 0usize);
    let mut binary32 = Agreement::default();
    for line in text.lines() {
        let f: Vec<&str> = line.split(' ').collect();
        match f[0] {
            "k" if f.len() == 8 => {
                nk += 1;
                let x: Vec<u32> = f[1..6].iter().map(|s| parse::<i32>(s, line) as u32).collect();
                let fl = fir_floor(x[0], x[1], x[2], x[3], x[4]) as i32;
                let nr = fir_nearest(x[0], x[1], x[2], x[3], x[4]) as i32;
                if fl != parse::<i32>(f[6], line) || nr != parse::<i32>(f[7], line) {
                    mismatches += 1;
                    if mismatches <= 5 {
                        println!("  mismatch: {line}: floor {fl}, nearest {nr}");
                    }
                }
            }
            "f" if f.len() == 7 => {
                nf += 1;
                let x: Vec<f32> = f[1..6].iter().map(|s| f32::from_bits(parse(s, line))).collect();
                let r = fir_f32(x[0], x[1], x[2], x[3], x[4]).to_bits();
                if !binary32.compare(r, parse::<u32>(f[6], line)) {
                    mismatches += 1;
                    if mismatches <= 5 {
                        println!("  mismatch: {line}: fir_f32 {r}");
                    }
                }
            }
            "e" if f.len() == 4 => {
                ne += 1;
                let x = encode(parse(f[1], line), parse(f[2], line));
                if x != parse::<i64>(f[3], line) {
                    mismatches += 1;
                    if mismatches <= 5 {
                        println!("  mismatch: {line}: encode {x}");
                    }
                }
            }
            _ => {
                eprintln!("unknown line: {line}");
                exit(2);
            }
        }
    }
    println!("{}", binary32.line("binary32 vectors"));
    println!("vectors: {nk} kernel inputs, {nf} binary32 inputs, {ne} rationals, {mismatches} mismatches");

    // 2. The comparison.
    let count = 1usize << 20;
    let mut s = 0x4649_5845_4450_4f49u64;
    let (mut above, mut out_of_domain, mut rn32_mismatches) = (0usize, 0usize, 0usize);
    let (mut max_floor, mut max_nearest, mut max_f32) = (0f64, 0f64, 0f64);
    for i in 0..count {
        let d: u64 = if i % 2 == 0 { 1 << 20 } else { 1_000_000 };
        let a: Vec<i64> = (0..5)
            .map(|_| (splitmix64(&mut s) % (8 * d + 1)) as i64 - 4 * d as i64)
            .collect();
        let exact: i128 = (0..5).map(|j| B[j] * i128::from(a[j])).sum();
        let x: Vec<i64> = a.iter().map(|&ai| encode(ai, d)).collect();
        out_of_domain += x.iter().filter(|v| v.abs() > 32768).count();
        let w: Vec<u32> = x.iter().map(|&v| v as i32 as u32).collect();
        let den = 8192 * 35 * i128::from(d);
        for (y, max) in [
            (fir_floor(w[0], w[1], w[2], w[3], w[4]) as i32, &mut max_floor),
            (fir_nearest(w[0], w[1], w[2], w[3], w[4]) as i32, &mut max_nearest),
        ] {
            // |y / 2^13 - exact / (35 d)| = |y * 35 d - 2^13 * exact| / (2^13 * 35 d)
            let num = (i128::from(y) * 35 * i128::from(d) - 8192 * exact).abs();
            if 2000 * num > 3 * den {
                above += 1;
            }
            *max = max.max(num as f64 / den as f64);
        }
        let xf: Vec<f32> = a.iter().map(|&ai| rn32(ai, d)).collect();
        if d == 1 << 20 {
            // a / 2^20 is exact in binary64, so one conversion to f32 rounds once: a self-check
            // of rn32.
            rn32_mismatches += a.iter().zip(&xf).filter(|(&ai, &v)| (ai as f64 / d as f64) as f32 != v).count();
        }
        let r = fir_f32(xf[0], xf[1], xf[2], xf[3], xf[4]) as f64;
        let e = (r - exact as f64 / (35.0 * d as f64)).abs();
        max_f32 = max_f32.max(e);
    }
    println!("comparison: {count} input vectors, {above} results above the tolerance, {out_of_domain} encoded inputs above 32768");
    println!("rn32 self-check: {rn32_mismatches} mismatches with the binary64 route on the inputs with d = 2^20");
    println!("fixed floor max error: {max_floor:.3e}");
    println!("fixed nearest max error: {max_nearest:.3e}");
    println!("binary32 max error: {max_f32:.3e}");

    if mismatches != 0 || above != 0 || out_of_domain != 0 || rn32_mismatches != 0 {
        println!("FAILED");
        exit(1);
    }
    println!("all vectors matched, and every fixed-point result met the tolerance");
}
