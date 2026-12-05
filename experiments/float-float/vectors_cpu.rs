// Tests the emitted Rust of experiments/float-float on the CPU, and measures it.
//
// Usage: vectors_cpu VECTORS_FILE
//
// 1. Against the model: every line of `generate vectors` (xh xl yh yl, then the bits of
//    FloatFloat.add, FloatFloat.mulDekker and FloatFloat.mulFma) must have the bits of the
//    compiled ff_add_hi, ff_add_lo, ff_mul_hi, ff_mul_lo and of `mul_fma` below (the product
//    with f32::mul_add for TwoProd), under the equality of scripts/f32_results.rs (equal bits on
//    results that are not NaN, zero signs included; a NaN for a NaN, whatever its bits). It
//    prints how many of the compared words were NaN and how many of those differed in bits.
// 2. The bounds on pseudo-random inputs (SplitMix64, the four kinds of `generate vectors`),
//    checked exactly in 640-bit integer arithmetic: for normalized operands with
//    |xh| + |yh| <= 2^125, ff_add is normalized and within 2^-45 relative of the exact sum
//    (FloatFloat.add_error); for normalized operands with 2^-100 <= |xh * yh| <= 2^120,
//    mul_fma is normalized and within 2^-44 relative of the exact product
//    (FloatFloat.mulFma_error), and so is ff_mul where also |xh|, |yh| < 2^115 and
//    |xh * yh| < 2^126 (the domain on which experiments/two-sum tests Dekker's TwoProd).
//    Negative controls: the sloppy addition must miss the bound, and the naive addition must
//    return pairs that are not normalized, on some of those inputs.
// 3. A measurement, not a test: a sum and a dot product of pseudo-random f32 values in f32,
//    f64, float-float and exactly (a 640-bit fixed-point accumulator); the relative error of
//    each against the exact result, and the time per element (which varies between runs).
//
// Exit code 0 if every comparison and bound held and the controls failed, 1 otherwise, 2 on
// a usage error.
use float_float::*;
use std::cmp::Ordering;
use std::hint::black_box;
use std::process::exit;
use std::time::Instant;

#[path = "../../scripts/f32_results.rs"]
mod f32_results;
use f32_results::Agreement;

fn two_sum(a: f32, b: f32) -> (f32, f32) {
    let s = a + b;
    let ap = s - b;
    let bp = s - ap;
    (s, (a - ap) + (b - bp))
}

/// The product with TwoProd by the fused multiply-add (FloatFloat.mulFma).
fn mul_fma(xh: f32, xl: f32, yh: f32, yl: f32) -> (f32, f32) {
    let ch = xh * yh;
    let cl1 = xh.mul_add(yh, -ch);
    let tl1 = xh * yl;
    let tl2 = xl * yh;
    let cl2 = tl1 + tl2;
    let cl3 = cl1 + cl2;
    two_sum(ch, cl3)
}

/// The sloppy addition (FloatFloat.addSloppy), a negative control.
fn add_sloppy(xh: f32, xl: f32, yh: f32, yl: f32) -> (f32, f32) {
    let (sh, sl) = two_sum(xh, yh);
    let v = xl + yl;
    let w = sl + v;
    two_sum(sh, w)
}

/// High and low parts added separately (FloatFloat.addNaive), a negative control.
fn add_naive(xh: f32, xl: f32, yh: f32, yl: f32) -> (f32, f32) {
    (xh + yh, xl + yl)
}

fn ff_add(xh: f32, xl: f32, yh: f32, yl: f32) -> (f32, f32) {
    (ff_add_hi(xh, xl, yh, yl), ff_add_lo(xh, xl, yh, yl))
}

fn ff_mul(xh: f32, xl: f32, yh: f32, yl: f32) -> (f32, f32) {
    (ff_mul_hi(xh, xl, yh, yl), ff_mul_lo(xh, xl, yh, yl))
}

/// FloatFloat.Normalized: finite parts and hi + lo rounding to hi.
fn normalized(h: f32, l: f32) -> bool {
    h.is_finite() && l.is_finite() && (h + l).is_finite() && h + l == h
}

const LIMBS: usize = 10;

/// A signed integer below 2^640 in magnitude: sign and magnitude, least significant limb first.
#[derive(Clone, Copy)]
struct Int {
    neg: bool,
    mag: [u64; LIMBS],
}

fn cmp_mag(a: &[u64; LIMBS], b: &[u64; LIMBS]) -> Ordering {
    for i in (0..LIMBS).rev() {
        match a[i].cmp(&b[i]) {
            Ordering::Equal => continue,
            o => return o,
        }
    }
    Ordering::Equal
}

fn add_mag(a: &[u64; LIMBS], b: &[u64; LIMBS]) -> [u64; LIMBS] {
    let mut r = [0u64; LIMBS];
    let mut carry = 0u64;
    for i in 0..LIMBS {
        let (v1, c1) = a[i].overflowing_add(b[i]);
        let (v2, c2) = v1.overflowing_add(carry);
        r[i] = v2;
        carry = (c1 as u64) + (c2 as u64);
    }
    assert!(carry == 0, "overflow of the 640-bit integers");
    r
}

/// a - b for a >= b.
fn sub_mag(a: &[u64; LIMBS], b: &[u64; LIMBS]) -> [u64; LIMBS] {
    let mut r = [0u64; LIMBS];
    let mut borrow = 0u64;
    for i in 0..LIMBS {
        let (v1, b1) = a[i].overflowing_sub(b[i]);
        let (v2, b2) = v1.overflowing_sub(borrow);
        r[i] = v2;
        borrow = (b1 | b2) as u64;
    }
    r
}

impl Int {
    fn zero() -> Int {
        Int { neg: false, mag: [0; LIMBS] }
    }

    /// m * 2^k.
    fn of(neg: bool, m: u128, k: u32) -> Int {
        let mut mag = [0u64; LIMBS];
        let (i, off) = ((k / 64) as usize, k % 64);
        let lo = m << off;
        let hi = if off == 0 { 0 } else { m >> (128 - off) };
        mag[i] = lo as u64;
        if i + 1 < LIMBS {
            mag[i + 1] = (lo >> 64) as u64;
        }
        if i + 2 < LIMBS {
            mag[i + 2] = hi as u64;
        }
        Int { neg, mag }
    }

    /// The value of a finite f32 in units of 2^-149, times 2^shift.
    fn f32(x: f32, shift: u32) -> Int {
        let b = x.to_bits();
        let e = (b >> 23) & 0xFF;
        let t = (b & 0x7F_FFFF) as u128;
        let neg = b >> 31 == 1;
        if e == 0 { Int::of(neg, t, shift) } else { Int::of(neg, t | 0x80_0000, e - 1 + shift) }
    }

    /// The value of a finite f64 that is a multiple of 2^-(149 + shift), in those units.
    fn f64(x: f64, shift: u32) -> Int {
        if x == 0.0 {
            return Int::zero();
        }
        let b = x.to_bits();
        let e = ((b >> 52) & 0x7FF) as i64;
        let t = (b & 0xF_FFFF_FFFF_FFFF) as u128;
        let neg = b >> 63 == 1;
        let (m, k) = if e == 0 { (t, -1074i64) } else { (t | (1 << 52), e - 1075) };
        let k = k + 149 + shift as i64;
        if k >= 0 {
            Int::of(neg, m, k as u32)
        } else {
            assert!(m % (1u128 << (-k)) == 0, "an f64 below the unit");
            Int::of(neg, m >> (-k), 0)
        }
    }

    fn add(&self, o: &Int) -> Int {
        if self.neg == o.neg {
            Int { neg: self.neg, mag: add_mag(&self.mag, &o.mag) }
        } else if cmp_mag(&self.mag, &o.mag) != Ordering::Less {
            Int { neg: self.neg, mag: sub_mag(&self.mag, &o.mag) }
        } else {
            Int { neg: o.neg, mag: sub_mag(&o.mag, &self.mag) }
        }
    }

    fn neg(&self) -> Int {
        Int { neg: !self.neg, mag: self.mag }
    }

    fn sub(&self, o: &Int) -> Int {
        self.add(&o.neg())
    }

    fn mul(&self, o: &Int) -> Int {
        let mut acc = [0u64; 2 * LIMBS];
        for i in 0..LIMBS {
            let mut carry = 0u128;
            for j in 0..LIMBS {
                let t = (self.mag[i] as u128) * (o.mag[j] as u128) + acc[i + j] as u128 + carry;
                acc[i + j] = t as u64;
                carry = t >> 64;
            }
            acc[i + LIMBS] = carry as u64;
        }
        assert!(acc[LIMBS..].iter().all(|&l| l == 0), "overflow of the 640-bit integers");
        let mut r = [0u64; LIMBS];
        r.copy_from_slice(&acc[..LIMBS]);
        Int { neg: self.neg != o.neg, mag: r }
    }

    fn shl(&self, k: u32) -> Int {
        let mut r = [0u64; LIMBS];
        let (w, b) = ((k / 64) as usize, k % 64);
        for i in (w..LIMBS).rev() {
            let lo = self.mag[i - w] << b;
            let carry = if b == 0 || i - w == 0 { 0 } else { self.mag[i - w - 1] >> (64 - b) };
            r[i] = lo | carry;
        }
        Int { neg: self.neg, mag: r }
    }

    /// An approximation as f64, in the units of the integer.
    fn approx(&self) -> f64 {
        let m: f64 = self.mag.iter().enumerate().map(|(i, &l)| l as f64 * 2f64.powi(64 * i as i32)).sum();
        if self.neg { -m } else { m }
    }
}

/// 2^k |z - s| <= |s|.
fn within(k: u32, z: &Int, s: &Int) -> bool {
    cmp_mag(&z.sub(s).shl(k).mag, &s.mag) != Ordering::Greater
}

fn pair(h: f32, l: f32) -> Int {
    Int::f32(h, 0).add(&Int::f32(l, 0))
}

fn splitmix64(s: &mut u64) -> u64 {
    *s = s.wrapping_add(0x9e37_79b9_7f4a_7c15);
    let mut z = *s;
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}

fn with_exp(r: u32, e: u32) -> f32 {
    f32::from_bits((r & 0x807F_FFFF) | (e << 23))
}

/// Inputs in the four kinds of `generate vectors`.
fn random_input(i: usize, seed: &mut u64) -> [f32; 4] {
    let r = splitmix64(seed);
    let (r1, r2) = (r as u32, (r >> 32) as u32);
    let r = splitmix64(seed);
    let (r3, r4) = (r as u32, (r >> 32) as u32);
    let r5 = splitmix64(seed) as u32;
    let ea = 50 + ((r5 >> 23) & 0xFF) % 150;
    let eb = (ea + r5 % 11).saturating_sub(5);
    let lo = |r: u32, e: u32| with_exp(r, e.saturating_sub(24 + r5 % 20));
    let (x, y) = match i % 4 {
        0 => (two_sum(with_exp(r1, ea), lo(r2, ea)), two_sum(with_exp(r3, eb), lo(r4, eb))),
        1 => {
            let a = with_exp(r1, ea);
            (two_sum(a, lo(r2, ea)), two_sum(f32::from_bits((a.to_bits() ^ 0x8000_0000) ^ (r3 & 0x3FF)), lo(r4, ea)))
        }
        2 => {
            let (e1, e2) = (64 + r5 % 126, 64 + (r5 >> 8) % 126);
            (two_sum(with_exp(r1, e1), lo(r2, e1)), two_sum(with_exp(r3, e2), lo(r4, e2)))
        }
        _ => (two_sum(f32::from_bits(r1), f32::from_bits(r2)), two_sum(f32::from_bits(r3), f32::from_bits(r4))),
    };
    [x.0, x.1, y.0, y.1]
}

fn check_vectors(path: &str) -> u64 {
    let text = std::fs::read_to_string(path).unwrap_or_else(|e| {
        eprintln!("{path}: {e}");
        exit(2)
    });
    let mut n = 0u64;
    let mut words = Agreement::default();
    for line in text.lines() {
        let w: Vec<f32> = line
            .split_whitespace()
            .map(|f| f32::from_bits(f.parse::<u32>().unwrap_or_else(|_| {
                eprintln!("not a u32: {f}");
                exit(2)
            })))
            .collect();
        if w.len() != 10 {
            eprintln!("expected 10 fields: {line}");
            exit(2);
        }
        let (xh, xl, yh, yl) = (w[0], w[1], w[2], w[3]);
        let a = ff_add(xh, xl, yh, yl);
        let m = ff_mul(xh, xl, yh, yl);
        let f = mul_fma(xh, xl, yh, yl);
        let got = [a.0, a.1, m.0, m.1, f.0, f.1];
        n += 1;
        let before = words.mismatched;
        for k in 0..6 {
            words.compare_f32(got[k], w[4 + k]);
        }
        if words.mismatched > before && before < 5 {
            println!("mismatch: {line} -> {:?}", got.map(|v| v.to_bits()));
        }
    }
    println!("{}", words.line("reference vector words"));
    println!("vectors: {n} inputs, {} mismatched words", words.mismatched);
    words.mismatched
}

#[derive(Default)]
struct Bounds {
    inputs: u64,
    add: u64,
    add_bad: u64,
    fma: u64,
    fma_bad: u64,
    dekker: u64,
    dekker_bad: u64,
    sloppy_bad: u64,
    naive_bad: u64,
}

fn check_random(count: usize) -> Bounds {
    let mut b = Bounds::default();
    let mut seed = 0x5eed_f10a_7f10_a7u64;
    let two125 = Int::of(false, 1, 125 + 149);
    for i in 0..count {
        let [xh, xl, yh, yl] = random_input(i, &mut seed);
        b.inputs += 1;
        if !(normalized(xh, xl) && normalized(yh, yl)) {
            continue;
        }
        let (x, y) = (pair(xh, xl), pair(yh, yl));
        // add_error: |xh| + |yh| <= 2^125.
        let hs = Int::f32(xh.abs(), 0).add(&Int::f32(yh.abs(), 0));
        if cmp_mag(&hs.mag, &two125.mag) != Ordering::Greater {
            b.add += 1;
            let s = x.add(&y);
            let (zh, zl) = ff_add(xh, xl, yh, yl);
            if !(normalized(zh, zl) && within(45, &pair(zh, zl), &s)) {
                b.add_bad += 1;
                if b.add_bad <= 5 {
                    println!("add bound fails: {:08x?}", [xh, xl, yh, yl].map(f32::to_bits));
                }
            }
            let (sh, sl) = add_sloppy(xh, xl, yh, yl);
            if !(normalized(sh, sl) && within(45, &pair(sh, sl), &s)) {
                b.sloppy_bad += 1;
            }
            let (nh, nl) = add_naive(xh, xl, yh, yl);
            if !normalized(nh, nl) {
                b.naive_bad += 1;
            }
        }
        // mulFma_error: 2^-100 <= |xh * yh| <= 2^120 (the f64 product of two f32 is exact).
        let p = (xh as f64 * yh as f64).abs();
        if p >= 2f64.powi(-100) && p <= 2f64.powi(120) {
            let exact = x.mul(&y);
            b.fma += 1;
            let (zh, zl) = mul_fma(xh, xl, yh, yl);
            if !(normalized(zh, zl) && within(44, &pair(zh, zl).shl(149), &exact)) {
                b.fma_bad += 1;
                if b.fma_bad <= 5 {
                    println!("mul_fma bound fails: {:08x?}", [xh, xl, yh, yl].map(f32::to_bits));
                }
            }
            if xh.abs() < 2f32.powi(115) && yh.abs() < 2f32.powi(115) && p < 2f64.powi(126) {
                b.dekker += 1;
                let (zh, zl) = ff_mul(xh, xl, yh, yl);
                if !(normalized(zh, zl) && within(44, &pair(zh, zl).shl(149), &exact)) {
                    b.dekker_bad += 1;
                    if b.dekker_bad <= 5 {
                        println!("ff_mul bound fails: {:08x?}", [xh, xl, yh, yl].map(f32::to_bits));
                    }
                }
            }
        }
    }
    println!("random: {} inputs", b.inputs);
    println!("ff_add: {} inputs with the hypotheses of add_error, {} failures", b.add, b.add_bad);
    println!("mul_fma: {} inputs with the hypotheses of mulFma_error, {} failures", b.fma, b.fma_bad);
    println!("ff_mul: {} inputs in the domain of Dekker's TwoProd, {} failures", b.dekker, b.dekker_bad);
    println!("control add_sloppy: misses the bound on {} of {} inputs", b.sloppy_bad, b.add);
    println!("control add_naive: not normalized on {} of {} inputs", b.naive_bad, b.add);
    b
}

/// |computed - exact| / |exact|, approximately, for values in the same units.
fn rel(computed: &Int, exact: &Int) -> f64 {
    (computed.sub(exact).approx() / exact.approx()).abs()
}

fn bench(n: usize, reps: usize) {
    let mut seed = 0xbe9c_4000_0000_0001u64;
    let mut val = || {
        let r = splitmix64(&mut seed);
        let m = (r as u32 >> 8) as f32 / 16_777_216.0; // [0, 1)
        let e = ((r >> 32) % 41) as i32 - 20;
        let s = if (r >> 40) & 1 == 1 { -1.0 } else { 1.0 };
        s * m * 2f32.powi(e)
    };
    let a: Vec<f32> = (0..n).map(|_| val()).collect();
    let b: Vec<f32> = (0..n).map(|_| val()).collect();

    let sum_f32 = |a: &[f32]| a.iter().fold(0f32, |s, &x| s + x);
    let sum_f64 = |a: &[f32]| a.iter().fold(0f64, |s, &x| s + x as f64);
    let sum_ff = |a: &[f32]| a.iter().fold((0f32, 0f32), |(h, l), &x| ff_add(h, l, x, 0.0));
    let sum_exact = |a: &[f32]| a.iter().fold(Int::zero(), |s, &x| s.add(&Int::f32(x, 0)));
    let dot_f32 = |a: &[f32], b: &[f32]| a.iter().zip(b).fold(0f32, |s, (&x, &y)| s + x * y);
    let dot_f64 = |a: &[f32], b: &[f32]| a.iter().zip(b).fold(0f64, |s, (&x, &y)| s + x as f64 * y as f64);
    let dot_ff = |a: &[f32], b: &[f32]| {
        a.iter().zip(b).fold((0f32, 0f32), |(h, l), (&x, &y)| {
            let (ph, pl) = ff_mul(x, 0.0, y, 0.0);
            ff_add(h, l, ph, pl)
        })
    };
    let dot_exact = |a: &[f32], b: &[f32]| a.iter().zip(b).fold(Int::zero(), |s, (&x, &y)| s.add(&Int::f32(x, 0).mul(&Int::f32(y, 0))));

    // Accuracy, in units of 2^-149 for sums and 2^-298 for dot products.
    let es = sum_exact(&a);
    let ed = dot_exact(&a, &b);
    let s32 = Int::f32(sum_f32(&a), 0);
    let s64 = Int::f64(sum_f64(&a), 0);
    let sff = sum_ff(&a);
    let d32 = Int::f32(dot_f32(&a, &b), 149);
    let d64 = Int::f64(dot_f64(&a, &b), 149);
    let dff = dot_ff(&a, &b);
    println!("bench: {n} values, {reps} repetitions");
    println!(
        "accuracy sum: f32 {:.3e}, f64 {:.3e}, float-float {:.3e}",
        rel(&s32, &es), rel(&s64, &es), rel(&pair(sff.0, sff.1), &es)
    );
    println!(
        "accuracy dot: f32 {:.3e}, f64 {:.3e}, float-float {:.3e}",
        rel(&d32, &ed), rel(&d64, &ed), rel(&pair(dff.0, dff.1).shl(149), &ed)
    );

    // Time per element, the smallest of `reps` runs.
    let time = |f: &dyn Fn() -> f64| {
        let mut best = f64::INFINITY;
        for _ in 0..reps {
            let t = Instant::now();
            black_box(f());
            best = best.min(t.elapsed().as_secs_f64());
        }
        best * 1e9 / n as f64
    };
    let ts = [
        time(&|| sum_f32(black_box(&a)) as f64),
        time(&|| sum_f64(black_box(&a))),
        time(&|| sum_ff(black_box(&a)).0 as f64),
        time(&|| sum_exact(black_box(&a)).approx()),
    ];
    let td = [
        time(&|| dot_f32(black_box(&a), black_box(&b)) as f64),
        time(&|| dot_f64(black_box(&a), black_box(&b))),
        time(&|| dot_ff(black_box(&a), black_box(&b)).0 as f64),
        time(&|| dot_exact(black_box(&a), black_box(&b)).approx()),
    ];
    println!("time sum (ns per value): f32 {:.2}, f64 {:.2}, float-float {:.2}, exact {:.2}", ts[0], ts[1], ts[2], ts[3]);
    println!("time dot (ns per value): f32 {:.2}, f64 {:.2}, float-float {:.2}, exact {:.2}", td[0], td[1], td[2], td[3]);
    println!(
        "time relative to f32: sum f64 {:.1}x, float-float {:.1}x, exact {:.1}x; dot f64 {:.1}x, float-float {:.1}x, exact {:.1}x",
        ts[1] / ts[0], ts[2] / ts[0], ts[3] / ts[0], td[1] / td[0], td[2] / td[0], td[3] / td[0]
    );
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
    let mut failed = check_vectors(&args[1]) > 0;
    let b = check_random(1 << 22);
    if b.add_bad + b.fma_bad + b.dekker_bad > 0 {
        failed = true;
    }
    if b.sloppy_bad == 0 || b.naive_bad == 0 {
        println!("FAILED: a negative control did not fail");
        failed = true;
    }
    bench(1 << 16, 50);
    if failed {
        println!("FAILED");
        exit(1);
    }
    println!("all checks passed");
}
