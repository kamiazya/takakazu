// Checks the generated functions of experiments/two-sum (crate `two_sum`, built from the
// emitted out/two_sum.rs) on the CPU:
//
// 1. Against the test vectors of the Lean model (`lake exe generate vectors`: lines
//    "a b s fast two p fma dekker" of decimal bit patterns): Rust's a + b and a * b, the three
//    emitted functions, and fma(a, b, -p) computed with f32::mul_add, must agree with the model
//    under the equality of scripts/f32_results.rs (equal bits on results that are not NaN, the
//    sign of zero included; a NaN for a NaN, whatever its bits). It prints how many of the
//    compared words were NaN and how many of those differed in bits.
// 2. On pseudo-random pairs (four kinds: any bit patterns, finite operands with close exponents,
//    an operand and nearly its negation, operands with exponents for normal products), the
//    exact relations a + b = s + e and a * b = p + e, checked in 640-bit two's complement integer
//    arithmetic on the values in units of 2^-149 (every finite f32 value is an integer number of
//    them, and every product an integer number of 2^-298): for two_sum_err on the pairs with the
//    hypotheses of TwoSum.twoSum_exact, for fast_two_sum_err on those of
//    TwoSum.fastTwoSum_exact, for f32::mul_add on those of TwoSum.twoProd_exact, and for
//    dekker_two_prod_err on a tested domain (finite a, b and p, the exponent condition of
//    twoProd_exact, |a|, |b| < 2^115, so that 4097 * a cannot overflow, and |p| < 2^126, so that
//    ah * bh cannot overflow, which it does near the largest finite product). Every such pair
//    must meet its relation. Two negative controls must fail on some pairs: fast_two_sum_err
//    with |a| < |b|, and the unfused error term a * b - p (which a compiler that contracted the
//    expression into a fused multiply-add would make exact).
//
// Usage: vectors_cpu VECTORS_FILE [RANDOM_COUNT]. Exit code 0 if every check passed, 1 if one
// failed, 2 on a usage or input error.
use std::process::exit;

use two_sum::{dekker_two_prod_err, fast_two_sum_err, two_sum_err};

#[path = "../../scripts/f32_results.rs"]
mod f32_results;
use f32_results::Agreement;

/// 640-bit two's complement integers, least significant limb first.
type Wide = [u64; 10];

/// The sign, the integer significand and the exponent of a finite value: |x| = m * 2^k units
/// of 2^-149.
fn parts(x: f32) -> (bool, u128, u32) {
    let b = x.to_bits();
    let e = (b >> 23) & 0xFF;
    let t = (b & 0x7F_FFFF) as u128;
    let neg = b >> 31 == 1;
    if e == 0 {
        (neg, t, 0)
    } else {
        (neg, t | 0x80_0000, e - 1)
    }
}

fn wide(neg: bool, m: u128, k: u32) -> Wide {
    let mut w = [0u64; 10];
    let (i, off) = ((k / 64) as usize, k % 64);
    let lo = m << off; // m < 2^49, so m << 63 fits in 128 bits
    w[i] = lo as u64;
    if i + 1 < 10 {
        w[i + 1] = (lo >> 64) as u64;
    }
    if neg {
        let mut carry = 1u64;
        for limb in w.iter_mut() {
            let (v, c) = (!*limb).overflowing_add(carry);
            *limb = v;
            carry = c as u64;
        }
    }
    w
}

fn add(a: &Wide, b: &Wide) -> Wide {
    let mut w = [0u64; 10];
    let mut carry = 0u64;
    for i in 0..10 {
        let (v1, c1) = a[i].overflowing_add(b[i]);
        let (v2, c2) = v1.overflowing_add(carry);
        w[i] = v2;
        carry = (c1 as u64) + (c2 as u64);
    }
    w
}

/// The value of a finite f32 in units of 2^-149, scaled by 2^shift.
fn val(x: f32, shift: u32) -> Wide {
    let (n, m, k) = parts(x);
    wide(n, m, k + shift)
}

/// a + b = s + e exactly (all finite).
fn sum_exact(a: f32, b: f32, s: f32, e: f32) -> bool {
    e.is_finite() && add(&val(a, 0), &val(b, 0)) == add(&val(s, 0), &val(e, 0))
}

/// a * b = p + e exactly (all finite), in units of 2^-298.
fn prod_exact(a: f32, b: f32, p: f32, e: f32) -> bool {
    let (na, ma, ka) = parts(a);
    let (nb, mb, kb) = parts(b);
    e.is_finite() && wide(na != nb, ma * mb, ka + kb) == add(&val(p, 149), &val(e, 149))
}

/// The exponent of the spacing at a magnitude of n units: log2(n) - 23, at least 0.
fn ulp_exp(x: f32) -> u32 {
    let (_, m, k) = parts(x);
    let n_log2 = if m == 0 { 0 } else { 127 - m.leading_zeros() + k };
    n_log2.saturating_sub(23)
}

fn units_le(b: f32, a: f32) -> bool {
    b.abs() <= a.abs()
}

/// splitmix64, a fixed pseudo-random sequence.
struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }
}

fn with_exp(r: u32, e: u32) -> f32 {
    f32::from_bits((r & 0x807F_FFFF) | (e << 23))
}

fn pair(i: u64, rng: &mut Rng) -> (f32, f32) {
    let r = rng.next();
    let (r1, r2) = (r as u32, (r >> 32) as u32);
    let r3 = rng.next() as u32;
    let ea = ((r1 >> 23) & 0xFF) % 255;
    match i % 4 {
        0 => (f32::from_bits(r1), f32::from_bits(r2)),
        1 => (with_exp(r1, ea), with_exp(r2, (ea + r3 % 53).saturating_sub(26).min(254))),
        2 => {
            let a = with_exp(r1, ea);
            (a, f32::from_bits((a.to_bits() ^ 0x8000_0000) ^ (r2 & 0x3FF)))
        }
        _ => (with_exp(r1, 64 + r3 % 126), with_exp(r2, 64 + (r3 >> 8) % 126)),
    }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() < 2 || args.len() > 3 {
        eprintln!("usage: vectors_cpu VECTORS_FILE [RANDOM_COUNT]");
        exit(2);
    }
    let count: u64 = args.get(2).map_or(1 << 24, |c| c.parse().unwrap_or_else(|_| exit(2)));
    if let Err(e) = f32_results::self_test() {
        eprintln!("scripts/f32_results.rs: {e}");
        exit(2);
    }
    let text = std::fs::read_to_string(&args[1]).unwrap_or_else(|e| {
        eprintln!("cannot read {}: {e}", args[1]);
        exit(2);
    });
    let mut ok = true;
    let mut matched = 0u64;
    let mut words = Agreement::default();
    for line in text.lines() {
        let w: Vec<u32> = line.split_whitespace().map(|t| t.parse().unwrap_or_else(|_| exit(2))).collect();
        if w.len() != 8 {
            eprintln!("expected 8 fields: {line}");
            exit(2);
        }
        let (a, b) = (f32::from_bits(w[0]), f32::from_bits(w[1]));
        let p = a * b;
        let got = [a + b, fast_two_sum_err(a, b), two_sum_err(a, b), p, a.mul_add(b, -p), dekker_two_prod_err(a, b)];
        // Every word is compared (and counted), not only up to the first that differs.
        let agree = got.iter().zip(&w[2..]).fold(true, |ok, (g, m)| words.compare(g.to_bits(), *m) && ok);
        if agree {
            matched += 1;
        } else {
            ok = false;
            if matched < 5 {
                eprintln!("mismatch: a={:#010x} b={:#010x} rust={:x?} model={:x?}", w[0], w[1],
                    got.iter().map(|g| g.to_bits()).collect::<Vec<_>>(), &w[2..]);
            }
        }
    }
    println!("{}", words.line("reference vector words"));
    println!("reference vectors matched by a + b, the three functions, a * b and mul_add: {matched} pairs");
    if matched as usize != text.lines().count() {
        ok = false;
    }

    let mut rng = Rng(0x2545_F491_4F6C_DD1D);
    let (mut two_h, mut two_bad) = (0u64, 0u64);
    let (mut fast_h, mut fast_bad, mut rev_h, mut rev_bad) = (0u64, 0u64, 0u64, 0u64);
    let (mut prod_h, mut prod_bad, mut unfused_bad) = (0u64, 0u64, 0u64);
    let (mut dk_h, mut dk_bad) = (0u64, 0u64);
    for i in 0..count {
        let (a, b) = pair(i, &mut rng);
        let s = a + b;
        if a.is_finite() && b.is_finite() && s.is_finite() {
            if (s - b).is_finite() {
                two_h += 1;
                if !sum_exact(a, b, s, two_sum_err(a, b)) {
                    two_bad += 1;
                }
            }
            if units_le(b, a) {
                fast_h += 1;
                if !sum_exact(a, b, s, fast_two_sum_err(a, b)) {
                    fast_bad += 1;
                }
            } else {
                rev_h += 1;
                if !sum_exact(a, b, s, fast_two_sum_err(a, b)) {
                    rev_bad += 1;
                }
            }
        }
        let p = a * b;
        if a.is_finite() && b.is_finite() && p.is_finite() && ulp_exp(a) + ulp_exp(b) >= 149 {
            prod_h += 1;
            if !prod_exact(a, b, p, a.mul_add(b, -p)) {
                prod_bad += 1;
            }
            if !prod_exact(a, b, p, a * b - p) {
                unfused_bad += 1;
            }
            if a.abs() < 2f32.powi(115) && b.abs() < 2f32.powi(115) && p.abs() < 2f32.powi(126) {
                dk_h += 1;
                if !prod_exact(a, b, p, dekker_two_prod_err(a, b)) {
                    dk_bad += 1;
                    if dk_bad <= 5 {
                        eprintln!("dekker fails: a={:#010x} b={:#010x}", a.to_bits(), b.to_bits());
                    }
                }
            }
        }
    }
    println!("random pairs: {count}");
    println!("two_sum_err: {two_h} pairs with the hypotheses of two_sum_exact, {two_bad} relation failures");
    println!("fast_two_sum_err: {fast_h} pairs with the hypotheses of fast_two_sum_exact, {fast_bad} relation failures");
    println!("fast_two_sum_err with |a| < |b| (negative control): {rev_bad} of {rev_h} pairs fail");
    println!("mul_add: {prod_h} pairs with the hypotheses of two_prod_fma_exact, {prod_bad} relation failures");
    println!("unfused a * b - p (negative control): {unfused_bad} of {prod_h} pairs fail");
    println!("dekker_two_prod_err: {dk_h} pairs in the tested domain, {dk_bad} relation failures");
    if two_bad + fast_bad + prod_bad + dk_bad != 0 || rev_bad == 0 || unfused_bad == 0 {
        ok = false;
    }
    if !ok {
        println!("FAILED");
        exit(1);
    }
}
