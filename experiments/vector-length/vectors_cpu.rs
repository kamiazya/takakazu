// Checks the generated vector_length (crate `vector_length`, built from the emitted
// out/vector_length.rs) against the test vectors computed from the IR's semantics
// (`lake exe generate vectors`: lines "x y z", decimal bit patterns, z the IR program's value),
// checks Rust's f32::sqrt against the square-root vectors of the Lean model
// (`lake exe generate sqrt-vectors`: lines "x z", z = Evidentc.Binary32.sqrt x), and checks
// vector_length against the proven error bound on BOUND_COUNT pseudo-random pairs of its
// domain, 2^-62 <= |x|, |y| < 2^62, with sqrt(x^2 + y^2) evaluated in f64 as the reference.
// Results are compared under the equality of scripts/f32_results.rs (equal bits on results that
// are not NaN, the sign of zero included; a NaN for a NaN, whatever its bits). For the vectors and
// the square-root vectors it prints how many results were NaN and how many of those differed in
// bits.
//
// Usage: vectors_cpu VECTORS_FILE SQRT_VECTORS_FILE. Exit code 0 if every check passed, 1 if
// one failed, 2 on a usage or input error.
use std::process::exit;

use vector_length::vector_length;

#[path = "../../scripts/f32_results.rs"]
mod f32_results;
use f32_results::Agreement;

const BOUND_COUNT: u64 = 1 << 26;

fn read(path: &str, width: usize) -> Vec<Vec<u32>> {
    let text = std::fs::read_to_string(path).unwrap_or_else(|e| {
        eprintln!("cannot read {path}: {e}");
        exit(2);
    });
    let rows: Vec<Vec<u32>> = text
        .lines()
        .map(|line| {
            let row: Vec<u32> = line
                .split_whitespace()
                .map(|w| {
                    w.parse().unwrap_or_else(|_| {
                        eprintln!("{path}: not a u32: {w}");
                        exit(2);
                    })
                })
                .collect();
            if row.len() != width {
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

/// SplitMix64, to spread the pairs of the bound test.
fn splitmix64(s: &mut u64) -> u64 {
    *s = s.wrapping_add(0x9e37_79b9_7f4a_7c15);
    let mut z = *s;
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}

/// A value with a random sign and trailing significand and a biased exponent from 65 to 188,
/// so 2^-62 <= |x| < 2^62.
fn domain_value(r: u64) -> f32 {
    let sign = ((r >> 63) as u32) << 31;
    let exp = 65 + ((r >> 32) % 124) as u32;
    f32::from_bits(sign | (exp << 23) | (r as u32 & 0x007F_FFFF))
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() != 3 {
        eprintln!("usage: vectors_cpu VECTORS_FILE SQRT_VECTORS_FILE");
        exit(2);
    }
    if let Err(e) = f32_results::self_test() {
        eprintln!("scripts/f32_results.rs: {e}");
        exit(2);
    }
    if vector_length(3.0, 4.0) != 5.0 {
        println!("known value: vector_length(3, 4) = {}, expected 5", vector_length(3.0, 4.0));
        exit(1);
    }

    // Every vector is compared (and counted), not only up to the first that differs.
    let mut vectors = Agreement::default();
    for row in read(&args[1], 3) {
        let z = vector_length(f32::from_bits(row[0]), f32::from_bits(row[1]));
        if !vectors.compare(z.to_bits(), row[2]) && vectors.mismatched <= 5 {
            println!("mismatch: x={:#010x} y={:#010x}: Rust {:#010x}, Lean {:#010x}", row[0], row[1], z.to_bits(), row[2]);
        }
    }
    println!("{}", vectors.line("reference vectors"));

    let mut sqrts = Agreement::default();
    for row in read(&args[2], 2) {
        let z = f32::from_bits(row[0]).sqrt();
        if !sqrts.compare(z.to_bits(), row[1]) && sqrts.mismatched <= 5 {
            println!("sqrt mismatch: x={:#010x}: f32::sqrt {:#010x}, Lean {:#010x}", row[0], z.to_bits(), row[1]);
        }
    }
    println!("{}", sqrts.line("sqrt vectors"));
    if vectors.mismatched > 0 || sqrts.mismatched > 0 {
        exit(1);
    }
    println!("reference vectors matched by the compiled Rust vector_length: {}", vectors.compared);
    println!("sqrt vectors matched by f32::sqrt: {}", sqrts.compared);

    // The proven bound (2u + u^2), plus 2^-50 for the f64 reference's own error (below
    // 2^-51 relative: one rounding of the sum, whose products are exact in f64, and one of
    // the square root).
    let u = (-24f64).exp2();
    let tol = 2.0 * u + u * u + (-50f64).exp2();
    let mut seed = 0u64;
    let mut worst = 0f64;
    let mut outside = 0u64;
    for _ in 0..BOUND_COUNT {
        let x = domain_value(splitmix64(&mut seed));
        let y = domain_value(splitmix64(&mut seed));
        let z = vector_length(x, y);
        let r = ((x as f64) * (x as f64) + (y as f64) * (y as f64)).sqrt();
        let err = ((z as f64) - r).abs() / r;
        if !z.is_finite() || err > tol {
            outside += 1;
            if outside <= 5 {
                println!("outside the bound: x={:#010x} y={:#010x}: {z} against {r}", x.to_bits(), y.to_bits());
            }
        }
        worst = worst.max(err);
    }
    println!("bound: {BOUND_COUNT} pairs, {outside} outside (2u + u^2) + 2^-50, largest relative error {:.4} u", worst / u);
    if outside > 0 {
        exit(1);
    }
}
