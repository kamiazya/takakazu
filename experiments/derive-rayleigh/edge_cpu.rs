// Evaluates the generated function at 11 visible wavelengths (415–685 nm) and at edge inputs,
// and on every f32 input from 1 to 10^6 (nm) compares it with the formula k / (x / 1000)^4
// evaluated in f64 (claim rust_error_within_bound).
#[path = "out/rayleigh.rs"]
mod rayleigh;

fn main() {
    for nm in [415, 445, 475, 505, 535, 550, 565, 595, 625, 655, 685] {
        println!("{nm},{:.16e}", rayleigh::rayleigh(nm as f32));
    }
    let edges: [(&str, f32); 6] = [
        ("min_subnormal", f32::from_bits(1)),
        ("min_positive_normal", f32::MIN_POSITIVE),
        ("1e-6", 1e-6),
        ("1e-3", 1e-3),
        ("1e30", 1e30),
        ("max", f32::MAX),
    ];
    for (name, x) in edges {
        let y = rayleigh::rayleigh(x);
        println!("edge,{name},{x:e},{y:e},finite={}", y.is_finite());
    }
    // Every f32 input in [1, 10^6]: the relative error against the formula in f64 must be at
    // most the proven bound (1 + u)^2 / (1 - u)^7 - 1 (DeriveRayleigh.sky_f32_error). The f64
    // reference has a relative error below 2^-49 (five f64 roundings of at most 2^-53 each;
    // the error of λ counts four times through λ^4, so the first-order error is 9·2^-53), which
    // is added to the bound.
    let u = 2f64.powi(-24);
    let bound = (1.0 + u).powi(2) / (1.0 - u).powi(7) - 1.0 + 2f64.powi(-49);
    let (lo, hi) = (1.0f32.to_bits(), 1.0e6f32.to_bits());
    let (mut count, mut over, mut max_rel) = (0u64, 0u64, 0f64);
    for bits in lo..=hi {
        let x = f32::from_bits(bits);
        let y = rayleigh::rayleigh(x);
        let lam = f64::from(x) / 1000.0;
        let exact = 0.00124062f64 / (lam * lam * (lam * lam));
        let rel = ((f64::from(y) - exact) / exact).abs();
        if !y.is_finite() || !(rel <= bound) {
            over += 1;
        }
        max_rel = max_rel.max(rel);
        count += 1;
    }
    println!("exhaustive,count={count},over_bound={over},max_rel_over_u={:.6}", max_rel / u);
}
