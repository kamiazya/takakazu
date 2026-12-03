//! Adaptive sign predicates on f32 values: a hand-written prototype of the Lean model
//! AdaptivePredicates (experiments/adaptive-predicates). Not generated from the model and not
//! proven; checked against the model's test vectors by vectors_cpu.rs.
//!
//! orient2d is the sign of (b.x - a.x)(c.y - a.y) - (b.y - a.y)(c.x - a.x), in stages:
//! 1. the filter: the expression in f32 rounded to nearest, and the bound
//!    e = (C * (|p| + |q|)) + A, also in f32, with C = 2^-22 + 2^-40 and A = 2^-147; when every
//!    coordinate has magnitude at most 2^60 and e < |det|, the sign of det;
//! 2. the exact stage: the expression in 576-bit two's complement integers on the coordinates
//!    in units of 2^-149 (every finite f32 value is an integer number of such units, below
//!    2^277), which holds the exact value times 2^298.
//!
//! The outcome distinguishes pos, neg, zero, undecided (a coordinate is NaN or infinite) and
//! exhausted (the budget of stages ran out). Wide-integer operations are counted in `Ops`.

/// The outcome of a predicate.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Outcome {
    Pos,
    Neg,
    Zero,
    Undecided,
    Exhausted,
}

/// A point with f32 coordinates.
#[derive(Clone, Copy, Debug)]
pub struct Point {
    pub x: f32,
    pub y: f32,
}

/// Operations counted on the wide integers of the exact stage.
#[derive(Clone, Copy, Debug, Default)]
pub struct Ops {
    /// Limbs subtracted (one per 64-bit limb of each subtraction).
    pub sub_limbs: u64,
    /// 64-bit limb products of the multiplications.
    pub mul_limbs: u64,
}

/// 2^-22 + 2^-40, the relative coefficient of the error bound.
pub const COEF_C: f32 = f32::from_bits(0x3480_0020);
/// 2^-147, the absolute term of the error bound.
pub const ABS_A: f32 = f32::from_bits(0x0000_0004);
/// 2^60, the largest magnitude of a coordinate that the filter accepts.
const RANGE: f32 = f32::from_bits(0x5D80_0000);

fn in_range(v: f32) -> bool {
    v.abs() <= RANGE
}

fn all_in_range(a: Point, b: Point, c: Point) -> bool {
    [a.x, a.y, b.x, b.y, c.x, c.y].iter().all(|&v| in_range(v))
}

fn all_finite(a: Point, b: Point, c: Point) -> bool {
    [a.x, a.y, b.x, b.y, c.x, c.y].iter().all(|v| v.is_finite())
}

/// The filter's arithmetic: (det, p, q).
pub fn det_fast(a: Point, b: Point, c: Point) -> (f32, f32, f32) {
    let p = (b.x - a.x) * (c.y - a.y);
    let q = (b.y - a.y) * (c.x - a.x);
    (p - q, p, q)
}

/// The error bound (C * (|p| + |q|)) + A, rounded to nearest.
pub fn err_bound(p: f32, q: f32) -> f32 {
    COEF_C * (p.abs() + q.abs()) + ABS_A
}

/// The filter (stage 1): pos, neg or undecided.
pub fn filter(a: Point, b: Point, c: Point) -> Outcome {
    if !all_in_range(a, b, c) {
        return Outcome::Undecided;
    }
    let (det, p, q) = det_fast(a, b, c);
    let e = err_bound(p, q);
    if det.is_finite() && e.is_finite() && e < det.abs() {
        if det.is_sign_negative() {
            Outcome::Neg
        } else {
            Outcome::Pos
        }
    } else {
        Outcome::Undecided
    }
}

const W: usize = 9;
type Wide = [u64; W];

/// A finite value in units of 2^-149, as a 576-bit two's complement integer.
fn wide_of(v: f32) -> Wide {
    let bits = v.to_bits();
    let e = (bits >> 23) & 0xFF;
    let f = (bits & 0x7F_FFFF) as u64;
    let (m, s) = if e == 0 { (f, 0) } else { (f | 0x80_0000, e - 1) };
    let mut w = [0u64; W];
    let (limb, off) = ((s / 64) as usize, s % 64);
    w[limb] = m << off;
    if off > 40 {
        w[limb + 1] = m >> (64 - off);
    }
    if bits >> 31 == 1 {
        w = wide_sub([0; W], w, &mut Ops::default());
    }
    w
}

fn wide_sub(x: Wide, y: Wide, ops: &mut Ops) -> Wide {
    let mut r = [0u64; W];
    let mut borrow = 0u64;
    for i in 0..W {
        let (d1, b1) = x[i].overflowing_sub(y[i]);
        let (d2, b2) = d1.overflowing_sub(borrow);
        r[i] = d2;
        borrow = (b1 | b2) as u64;
        ops.sub_limbs += 1;
    }
    r
}

/// The product modulo 2^576, which is the two's complement product when it fits.
fn wide_mul(x: Wide, y: Wide, ops: &mut Ops) -> Wide {
    let mut r = [0u64; W];
    for i in 0..W {
        let mut carry = 0u128;
        for j in 0..(W - i) {
            let t = (x[i] as u128) * (y[j] as u128) + r[i + j] as u128 + carry;
            r[i + j] = t as u64;
            carry = t >> 64;
            ops.mul_limbs += 1;
        }
    }
    r
}

fn wide_sign(x: Wide) -> Outcome {
    if x[W - 1] >> 63 == 1 {
        Outcome::Neg
    } else if x.iter().all(|&l| l == 0) {
        Outcome::Zero
    } else {
        Outcome::Pos
    }
}

/// The exact stage (stage 2), for finite coordinates: the sign of the exact orientation.
pub fn exact_sign(a: Point, b: Point, c: Point, ops: &mut Ops) -> Outcome {
    let (ax, ay, bx, by, cx, cy) = (wide_of(a.x), wide_of(a.y), wide_of(b.x), wide_of(b.y), wide_of(c.x), wide_of(c.y));
    let p = wide_mul(wide_sub(bx, ax, ops), wide_sub(cy, ay, ops), ops);
    let q = wide_mul(wide_sub(by, ay, ops), wide_sub(cx, ax, ops), ops);
    wide_sign(wide_sub(p, q, ops))
}

/// The adaptive orientation predicate with a budget of stages: the outcome and the number of
/// stages run.
pub fn orient2d(budget: u32, a: Point, b: Point, c: Point, ops: &mut Ops) -> (Outcome, u32) {
    if !all_finite(a, b, c) {
        return (Outcome::Undecided, 0);
    }
    if budget == 0 {
        return (Outcome::Exhausted, 0);
    }
    match filter(a, b, c) {
        Outcome::Undecided => {
            if budget == 1 {
                (Outcome::Exhausted, 1)
            } else {
                (exact_sign(a, b, c, ops), 2)
            }
        }
        r => (r, 1),
    }
}

/// The fixed-precision baseline: the exact stage on every finite input.
pub fn always_exact(a: Point, b: Point, c: Point, ops: &mut Ops) -> Outcome {
    if all_finite(a, b, c) {
        exact_sign(a, b, c, ops)
    } else {
        Outcome::Undecided
    }
}

/// The threshold predicate, the sign of x - t, and the number of stages run.
pub fn threshold(x: f32, t: f32) -> (Outcome, u32) {
    if !(x.is_finite() && t.is_finite()) {
        return (Outcome::Undecided, 0);
    }
    if in_range(x) && in_range(t) {
        let d = x - t;
        let r = if d == 0.0 {
            Outcome::Zero
        } else if d.is_sign_negative() {
            Outcome::Neg
        } else {
            Outcome::Pos
        };
        (r, 1)
    } else {
        // f32 comparison of finite values is exact.
        let r = if x > t {
            Outcome::Pos
        } else if x < t {
            Outcome::Neg
        } else {
            Outcome::Zero
        };
        (r, 2)
    }
}
