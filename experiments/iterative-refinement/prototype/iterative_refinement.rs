//! Iterative refinement of a 2×2 linear system with f32 entries: a hand-written prototype of
//! the Lean model IterativeRefinement (experiments/iterative-refinement). Not generated from
//! the model and not proven; checked against the model's test vectors by vectors_cpu.rs.
//!
//! The matrix is factored once in f32 (Gaussian elimination with partial pivoting). From
//! x = 0, each step computes the residual r = b - A x exactly, in integers on the entries in
//! units of 2^-149 (every finite f32 value is an integer number of such units), stops when x
//! passes the acceptance test ||r||inf * M <= tol * |det A| (exact, with M the largest
//! absolute row sum of adj(A)) or when ||r||inf did not decrease, and otherwise rounds r to
//! f32, solves for the correction d in f32 and sets x = x + d in f32. At most `budget` inner
//! solves run.
//!
//! The exact integers are sign and magnitude, the magnitude in 64-bit limbs; operations count
//! the limbs they touch (`Ops`), so that the cost of the exact part can be measured.

use std::cmp::Ordering;

/// The outcome of the refinement.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Outcome {
    Accepted,
    BudgetExhausted,
    NotConverging,
    IllConditioned,
    Invalid,
}

/// A 2×2 system A x = b with f32 entries.
#[derive(Clone, Copy, Debug)]
pub struct System {
    pub a11: f32,
    pub a12: f32,
    pub a21: f32,
    pub a22: f32,
    pub b1: f32,
    pub b2: f32,
}

/// The outcome, the last iterate ((+0, +0) when none was computed) and the number of inner
/// solves run.
#[derive(Clone, Copy, Debug)]
pub struct Refined {
    pub outcome: Outcome,
    pub x1: f32,
    pub x2: f32,
    pub steps: u32,
}

/// Operations counted.
#[derive(Clone, Copy, Debug, Default)]
pub struct Ops {
    /// Limb products of the exact multiplications (significant limbs only).
    pub mul_limbs: u64,
    /// Limbs added or subtracted by the exact additions and subtractions.
    pub add_limbs: u64,
    /// Exact residual evaluations.
    pub residuals: u64,
    /// Inner f32 solves (forward and back substitution).
    pub solves: u64,
}

const W: usize = 16;

/// An exact integer: sign and magnitude (little-endian 64-bit limbs).
#[derive(Clone, Copy, Debug)]
pub struct Int {
    neg: bool,
    mag: [u64; W],
}

fn len(m: &[u64; W]) -> usize {
    m.iter().rposition(|&l| l != 0).map_or(0, |i| i + 1)
}

fn cmp_mag(x: &[u64; W], y: &[u64; W]) -> Ordering {
    for i in (0..W).rev() {
        match x[i].cmp(&y[i]) {
            Ordering::Equal => continue,
            o => return o,
        }
    }
    Ordering::Equal
}

fn add_mag(x: &[u64; W], y: &[u64; W], ops: &mut Ops) -> [u64; W] {
    let mut r = [0u64; W];
    let mut carry = 0u64;
    let n = len(x).max(len(y));
    for i in 0..W.min(n + 1) {
        let (s1, c1) = x[i].overflowing_add(y[i]);
        let (s2, c2) = s1.overflowing_add(carry);
        r[i] = s2;
        carry = (c1 | c2) as u64;
        ops.add_limbs += 1;
    }
    r
}

/// x - y for x >= y.
fn sub_mag(x: &[u64; W], y: &[u64; W], ops: &mut Ops) -> [u64; W] {
    let mut r = [0u64; W];
    let mut borrow = 0u64;
    for i in 0..len(x) {
        let (d1, b1) = x[i].overflowing_sub(y[i]);
        let (d2, b2) = d1.overflowing_sub(borrow);
        r[i] = d2;
        borrow = (b1 | b2) as u64;
        ops.add_limbs += 1;
    }
    r
}

impl Int {
    pub const ZERO: Int = Int { neg: false, mag: [0; W] };

    pub fn is_zero(&self) -> bool {
        len(&self.mag) == 0
    }

    pub fn abs(&self) -> Int {
        Int { neg: false, mag: self.mag }
    }

    pub fn is_neg(&self) -> bool {
        self.neg && !self.is_zero()
    }

    /// A finite value in units of 2^-149, times 2^shift.
    pub fn of_f32(v: f32, shift: u32) -> Int {
        let bits = v.to_bits();
        let e = (bits >> 23) & 0xFF;
        let f = (bits & 0x7F_FFFF) as u64;
        let (m, s) = if e == 0 { (f, 0) } else { (f | 0x80_0000, e - 1) };
        let s = s + shift;
        let mut mag = [0u64; W];
        let (limb, off) = ((s / 64) as usize, s % 64);
        mag[limb] = m << off;
        if off > 40 {
            mag[limb + 1] = m >> (64 - off);
        }
        Int { neg: bits >> 31 == 1, mag }
    }

    pub fn add(&self, y: &Int, ops: &mut Ops) -> Int {
        if self.neg == y.neg {
            Int { neg: self.neg, mag: add_mag(&self.mag, &y.mag, ops) }
        } else if cmp_mag(&self.mag, &y.mag) != Ordering::Less {
            Int { neg: self.neg, mag: sub_mag(&self.mag, &y.mag, ops) }
        } else {
            Int { neg: y.neg, mag: sub_mag(&y.mag, &self.mag, ops) }
        }
    }

    pub fn sub(&self, y: &Int, ops: &mut Ops) -> Int {
        self.add(&Int { neg: !y.neg, mag: y.mag }, ops)
    }

    /// The product; the magnitudes here stay below 2^1024.
    pub fn mul(&self, y: &Int, ops: &mut Ops) -> Int {
        let (lx, ly) = (len(&self.mag), len(&y.mag));
        let mut r = [0u64; W];
        for i in 0..lx {
            let mut carry = 0u128;
            for j in 0..ly {
                let t = (self.mag[i] as u128) * (y.mag[j] as u128) + r[i + j] as u128 + carry;
                r[i + j] = t as u64;
                carry = t >> 64;
                ops.mul_limbs += 1;
            }
            if i + ly < W {
                r[i + ly] = carry as u64;
            }
        }
        Int { neg: self.neg != y.neg, mag: r }
    }

    /// Compares magnitudes.
    pub fn cmp_abs(&self, y: &Int) -> Ordering {
        cmp_mag(&self.mag, &y.mag)
    }

    fn bit(&self, i: u32) -> bool {
        (self.mag[(i / 64) as usize] >> (i % 64)) & 1 == 1
    }

    fn bit_len(&self) -> u32 {
        let n = len(&self.mag);
        if n == 0 {
            0
        } else {
            64 * (n as u32 - 1) + (64 - self.mag[n - 1].leading_zeros())
        }
    }

    /// The 64 bits of the magnitude from bit `i` up.
    fn bits_from(&self, i: u32) -> u64 {
        let (limb, off) = ((i / 64) as usize, i % 64);
        let lo = if limb < W { self.mag[limb] >> off } else { 0 };
        let hi = if off > 0 && limb + 1 < W { self.mag[limb + 1] << (64 - off) } else { 0 };
        lo | hi
    }

    /// Some bit of the magnitude below bit `i` is set.
    fn any_below(&self, i: u32) -> bool {
        (0..i).any(|k| self.bit(k))
    }
}

/// The value r / 2^298 rounded to nearest f32, ties to even (+0 for 0), as the Lean model's
/// roundMag with q = 2^149: the spacing is 2^(149 + s) units with s = log2(floor(|r| / 2^149))
/// - 23, truncated at 0; the magnitude bits are s * 2^23 + m, or +infinity on overflow.
pub fn round_res(r: &Int) -> f32 {
    if r.is_zero() {
        return 0.0;
    }
    let lb = r.bit_len();
    let s = lb.saturating_sub(149 + 24);
    let shift = 149 + s;
    let m0 = r.bits_from(shift);
    let half = r.bit(shift - 1);
    let rest = r.any_below(shift - 1);
    let m = if half && (rest || m0 % 2 == 1) { m0 + 1 } else { m0 };
    let mag = ((s as u64) * (1 << 23) + m).min(0x7F80_0000) as u32;
    f32::from_bits(if r.is_neg() { mag | 0x8000_0000 } else { mag })
}

/// The exact quantities of a system: the entries in units of 2^-149, b in units of 2^-298,
/// det A, and M (both scaled as in the model).
pub struct Exact {
    a: [Int; 4],
    b: [Int; 2],
    pub det: Int,
    pub inv_norm: Int,
}

impl Exact {
    pub fn of(s: &System, ops: &mut Ops) -> Exact {
        let a = [Int::of_f32(s.a11, 0), Int::of_f32(s.a12, 0), Int::of_f32(s.a21, 0), Int::of_f32(s.a22, 0)];
        let b = [Int::of_f32(s.b1, 149), Int::of_f32(s.b2, 149)];
        let det = a[0].mul(&a[3], ops).sub(&a[1].mul(&a[2], ops), ops);
        let r1 = a[3].abs().add(&a[1].abs(), ops);
        let r2 = a[2].abs().add(&a[0].abs(), ops);
        let inv_norm = if r1.cmp_abs(&r2) == Ordering::Less { r2 } else { r1 };
        Exact { a, b, det, inv_norm }
    }

    /// The residual b - A x, times 2^298.
    pub fn residual(&self, x1: f32, x2: f32, ops: &mut Ops) -> (Int, Int) {
        ops.residuals += 1;
        let (x1, x2) = (Int::of_f32(x1, 0), Int::of_f32(x2, 0));
        let r1 = self.b[0].sub(&self.a[0].mul(&x1, ops).add(&self.a[1].mul(&x2, ops), ops), ops);
        let r2 = self.b[1].sub(&self.a[2].mul(&x1, ops).add(&self.a[3].mul(&x2, ops), ops), ops);
        (r1, r2)
    }

    /// The exact solution (n1 / d, n2 / d) by Cramer's rule.
    pub fn solution(&self, ops: &mut Ops) -> (Int, Int, Int) {
        let b1 = Int { neg: self.b[0].neg, mag: shr149(&self.b[0].mag) };
        let b2 = Int { neg: self.b[1].neg, mag: shr149(&self.b[1].mag) };
        let n1 = b1.mul(&self.a[3], ops).sub(&self.a[1].mul(&b2, ops), ops);
        let n2 = self.a[0].mul(&b2, ops).sub(&self.a[2].mul(&b1, ops), ops);
        (n1, n2, self.det)
    }
}

fn shr149(m: &[u64; W]) -> [u64; W] {
    let x = Int { neg: false, mag: *m };
    let mut r = [0u64; W];
    for (i, l) in r.iter_mut().enumerate() {
        *l = x.bits_from(149 + 64 * i as u32);
    }
    r
}

fn max_abs(r: &(Int, Int)) -> Int {
    if r.0.cmp_abs(&r.1) == Ordering::Less { r.1.abs() } else { r.0.abs() }
}

/// The acceptance test ||r||inf * M <= |tol| * |det A|, on the exact integers.
pub fn accepts(e: &Exact, tol: f32, r: &(Int, Int), ops: &mut Ops) -> bool {
    let lhs = max_abs(r).mul(&e.inv_norm, ops);
    let rhs = Int::of_f32(tol, 0).abs().mul(&e.det.abs(), ops);
    lhs.cmp_abs(&rhs) != Ordering::Greater
}

/// An LU factorization of P A in f32.
#[derive(Clone, Copy, Debug)]
pub struct Factor {
    swap: bool,
    p1: f32,
    p2: f32,
    l: f32,
    u22: f32,
}

/// Gaussian elimination with partial pivoting; None when the multiplier or the second pivot
/// is not finite or the second pivot is zero.
pub fn factor(s: &System) -> Option<Factor> {
    let swap = s.a11.abs() < s.a21.abs();
    let (p1, p2, q1, q2) = if swap { (s.a21, s.a22, s.a11, s.a12) } else { (s.a11, s.a12, s.a21, s.a22) };
    let l = q1 / p1;
    let u22 = q2 - l * p2;
    if l.is_finite() && u22.is_finite() && u22 != 0.0 {
        Some(Factor { swap, p1, p2, l, u22 })
    } else {
        None
    }
}

/// The solution of L U d = P c in f32.
pub fn solve(f: &Factor, c1: f32, c2: f32, ops: &mut Ops) -> (f32, f32) {
    ops.solves += 1;
    let (cp, cq) = if f.swap { (c2, c1) } else { (c1, c2) };
    let d2 = (cq - f.l * cp) / f.u22;
    let d1 = (cp - f.p2 * d2) / f.p1;
    (d1, d2)
}

fn all_finite(s: &System, tol: f32) -> bool {
    [s.a11, s.a12, s.a21, s.a22, s.b1, s.b2, tol].iter().all(|v| v.is_finite())
}

/// The inputs are finite, tol is not negative (-0 is allowed) and det A is not 0; the exact
/// quantities when they are.
pub fn valid(s: &System, tol: f32, ops: &mut Ops) -> Option<Exact> {
    if !all_finite(s, tol) || tol < 0.0 {
        return None;
    }
    let e = Exact::of(s, ops);
    if e.det.is_zero() { None } else { Some(e) }
}

/// Iterative refinement with at most `budget` inner solves.
pub fn refine(budget: u32, s: &System, tol: f32, ops: &mut Ops) -> Refined {
    let done = |outcome, x1, x2, steps| Refined { outcome, x1, x2, steps };
    let Some(e) = valid(s, tol, ops) else {
        return done(Outcome::Invalid, 0.0, 0.0, 0);
    };
    let Some(f) = factor(s) else {
        return done(Outcome::IllConditioned, 0.0, 0.0, 0);
    };
    let (mut x1, mut x2) = (0.0f32, 0.0f32);
    let mut prev: Option<Int> = None;
    let mut k = 0;
    loop {
        let r = e.residual(x1, x2, ops);
        if accepts(&e, tol, &r, ops) {
            return done(Outcome::Accepted, x1, x2, k);
        }
        let n = max_abs(&r);
        if let Some(p) = prev {
            if p.cmp_abs(&n) != Ordering::Greater {
                return done(Outcome::NotConverging, x1, x2, k);
            }
        }
        if k == budget {
            return done(Outcome::BudgetExhausted, x1, x2, k);
        }
        let (d1, d2) = solve(&f, round_res(&r.0), round_res(&r.1), ops);
        let (y1, y2) = (x1 + d1, x2 + d2);
        if !(y1.is_finite() && y2.is_finite()) {
            return done(Outcome::NotConverging, x1, x2, k);
        }
        x1 = y1;
        x2 = y2;
        prev = Some(n);
        k += 1;
    }
}

/// The fixed-precision baseline in f32: one solve, with no test.
pub fn solve_f32(s: &System) -> Option<(f32, f32)> {
    let f = factor(s)?;
    Some(solve(&f, s.b1, s.b2, &mut Ops::default()))
}

/// |x - n / d| <= |tol| for x in units of 2^-149: |x * d - n * 2^149| <= |tol| * |d|, exactly.
pub fn within(x: f32, n: &Int, d: &Int, tol: f32, ops: &mut Ops) -> bool {
    let shifted = Int { neg: n.neg, mag: shl149(&n.mag) };
    let err = Int::of_f32(x, 0).mul(d, ops).sub(&shifted, ops);
    err.cmp_abs(&Int::of_f32(tol, 0).abs().mul(&d.abs(), ops)) != Ordering::Greater
}

fn shl149(m: &[u64; W]) -> [u64; W] {
    let mut r = [0u64; W];
    let (limbs, off) = (149 / 64, 149 % 64);
    for i in (limbs..W).rev() {
        let lo = m[i - limbs] << off;
        let carry = if i > limbs { m[i - limbs - 1] >> (64 - off) } else { 0 };
        r[i] = lo | carry;
    }
    r
}
