// Checks the emitted beer_lambert (crate `assumed_ops`, built from out/assumed_ops.rs) against the
// vectors of the IR program (`lake exe generate vectors`: lines "paper wash v k y pw", decimal f32
// bit patterns, y = 0.0 - v * k and pw = paper * wash in the IR's semantics). The call of exp is
// the assumed operation, so the vectors cannot hold its result: for each line, the compiled
// beer_lambert(paper, wash, v, k) must equal pw * exp_native(y) computed here from the Lean values
// of y and pw, under the equality of scripts/f32_results.rs (the same bits on results that are not
// NaN, a NaN for a NaN). On the lines in the model's domain (finite paper, wash in [2^-8, 1], finite
// v, k >= 0 with v * k <= 16), the result must also be within 21u relative of paper * wash *
// e^(-v k) computed in f64 (claim channel_error_bound_rust, under the assumed bound of exp).
//
// Usage: vectors_cpu VECTORS_FILE. Prints "vectors: C results compared, N both NaN (D of them with
// different bits), M mismatched", then "domain: L lines in the model's domain, O outside 21u,
// largest error E u", and exits with 0 if nothing mismatched and nothing is outside 21u, 1
// otherwise, 2 on a usage or input error.
use std::process::exit;

use assumed_ops::{beer_lambert, exp_native};

#[path = "../../scripts/f32_results.rs"]
mod f32_results;
use f32_results::Agreement;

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
        eprintln!("cannot read {}: {e}", args[1]);
        exit(2);
    });
    let u = 2f64.powi(-24);
    let mut agree = Agreement::default();
    let (mut domain, mut outside, mut worst) = (0u64, 0u64, 0f64);
    for line in text.lines() {
        let w: Vec<u32> = line
            .split(' ')
            .map(|s| {
                s.parse().unwrap_or_else(|_| {
                    eprintln!("not a u32: {s}");
                    exit(2)
                })
            })
            .collect();
        if w.len() != 6 {
            eprintln!("expected 6 words: {line}");
            exit(2);
        }
        let [p, wa, v, k, y, pw] = [w[0], w[1], w[2], w[3], w[4], w[5]].map(f32::from_bits);
        let z = beer_lambert(p, wa, v, k);
        let want = pw * exp_native(y);
        if !agree.compare_f32(z, want) {
            println!("  mismatch: {line}: got {:08x}, want {:08x}", z.to_bits(), want.to_bits());
        }
        let fin = [p, wa, v, k].iter().all(|x| x.is_finite());
        let range = |x: f32| (1.0 / 256.0..=1.0).contains(&x);
        if fin && range(p) && range(wa) && v >= 0.0 && k >= 0.0 && (v as f64) * (k as f64) <= 16.0 {
            domain += 1;
            let r = (p as f64) * (wa as f64) * (-(v as f64) * (k as f64)).exp();
            let e = ((z as f64) - r).abs() / r;
            worst = worst.max(e / u);
            if !z.is_finite() || !(e <= 21.0 * u) {
                outside += 1;
                println!("  outside 21u: {line}: {:08x}", z.to_bits());
            }
        }
    }
    println!("{}", agree.line("vectors"));
    println!("domain: {domain} lines in the model's domain, {outside} outside 21u, largest error {worst:.4} u");
    exit(if agree.mismatched == 0 && outside == 0 { 0 } else { 1 });
}
