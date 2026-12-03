//! Intervals of f32 values with outward rounding: a hand-written prototype of the Lean model
//! RuntimeInterval (experiments/runtime-interval). Not generated from the model and not
//! proven; checked against the model's test vectors and the host's arithmetic by
//! vectors_cpu.rs.
//!
//! Rust has no control of the rounding direction: every f32 operation rounds to nearest, ties
//! to even. Rounding toward -inf is emulated from that result and an exact test of which side
//! of the exact value it lies on, then one step down (f32::next_down) when it lies above:
//! - a sum: the error term of TwoSum (Knuth), exact when the rounded sum does not overflow;
//! - a product: the product of the two values converted to f64, which is exact (at most 48
//!   significant bits, exponents within the range of f64);
//! - a quotient q = e / y: the product q * y in f64, exact, compared with e.
//!   Rounding toward +inf is the negation of rounding toward -inf of the negated value.
//!
//! The interval rules mirror RuntimeInterval.Defs: a range with a NaN endpoint, lo = +inf,
//! hi = -inf or lo > hi is empty; the lower bound of a result is the least of its corners
//! rounded toward -inf (a NaN corner counts as -inf, a corner 0 * inf as 0); the upper bound is
//! the negation of the lower bound of the negated operation; zero endpoints of a result are +0;
//! a divisor that contains 0 gives no member (it is [0, 0]), one interval or two half-lines.

use std::collections::VecDeque;

/// The empty set, or the real numbers between two endpoints.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Ival {
    Empty,
    Range(f32, f32),
}

/// The result of a division: no member, one interval, or the union of two.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum DivResult {
    Empty,
    One(Ival),
    Two(Ival, Ival),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Sign {
    Nan,
    Neg,
    Zero,
    Pos,
}

fn cls(x: f32) -> Sign {
    if x.is_nan() {
        Sign::Nan
    } else if x == 0.0 {
        Sign::Zero
    } else if x.is_sign_negative() {
        Sign::Neg
    } else {
        Sign::Pos
    }
}

/// A zero endpoint written as +0.
fn canon(x: f32) -> f32 {
    if x == 0.0 {
        0.0
    } else {
        x
    }
}

fn mk(lo: f32, hi: f32) -> Ival {
    Ival::Range(canon(lo), canon(hi))
}

/// x <= y for values that are not NaN, with -inf least and +inf greatest.
fn le(x: f32, y: f32) -> bool {
    x == f32::NEG_INFINITY || y == f32::INFINITY || (x.is_finite() && y.is_finite() && x <= y)
}

/// The lesser of two lower bounds; -inf if either is a NaN.
fn min_lo(x: f32, y: f32) -> f32 {
    if x.is_nan() || y.is_nan() {
        f32::NEG_INFINITY
    } else if le(x, y) {
        x
    } else {
        y
    }
}

/// A finite or infinite f64 rounded toward -inf to f32, when the f64 is the exact value.
fn down_from_f64(p: f64) -> f32 {
    let c = p as f32;
    if (c as f64) > p {
        c.next_down()
    } else {
        c
    }
}

/// a + b rounded toward -inf, for finite a and b.
pub fn add_down(a: f32, b: f32) -> f32 {
    let s = a + b;
    if s.is_infinite() {
        return if s > 0.0 { f32::MAX } else { f32::NEG_INFINITY };
    }
    let bb = s - a;
    let err = (a - (s - bb)) + (b - bb);
    if err < 0.0 {
        s.next_down()
    } else {
        s
    }
}

/// a + b rounded toward +inf, for finite a and b.
pub fn add_up(a: f32, b: f32) -> f32 {
    -add_down(-a, -b)
}

/// a * b rounded toward -inf (IEEE 754 multiplication of infinities, NaN for a NaN).
pub fn mul_down(a: f32, b: f32) -> f32 {
    if a.is_nan() || b.is_nan() {
        f32::NAN
    } else if a.is_infinite() || b.is_infinite() {
        if a == 0.0 || b == 0.0 {
            f32::NAN
        } else if a.is_sign_negative() != b.is_sign_negative() {
            f32::NEG_INFINITY
        } else {
            f32::INFINITY
        }
    } else {
        down_from_f64(a as f64 * b as f64)
    }
}

/// e / y rounded toward -inf (IEEE 754 division of infinities and by zero).
pub fn div_down(e: f32, y: f32) -> f32 {
    let neg = e.is_sign_negative() != y.is_sign_negative();
    if e.is_nan() || y.is_nan() {
        f32::NAN
    } else if e.is_infinite() {
        if y.is_infinite() {
            f32::NAN
        } else if neg {
            f32::NEG_INFINITY
        } else {
            f32::INFINITY
        }
    } else if y.is_infinite() {
        if neg {
            -0.0
        } else {
            0.0
        }
    } else if y == 0.0 {
        if e == 0.0 {
            f32::NAN
        } else if neg {
            f32::NEG_INFINITY
        } else {
            f32::INFINITY
        }
    } else {
        let q = e / y;
        if q.is_infinite() {
            return if q > 0.0 { f32::MAX } else { f32::NEG_INFINITY };
        }
        let qy = q as f64 * y as f64;
        let above = if y > 0.0 { qy > e as f64 } else { qy < e as f64 };
        if above {
            q.next_down()
        } else {
            q
        }
    }
}

fn norm(x: Ival) -> Ival {
    match x {
        Ival::Range(a, b)
            if !(a.is_nan() || b.is_nan() || a == f32::INFINITY || b == f32::NEG_INFINITY)
                && le(a, b) =>
        {
            x
        }
        _ => Ival::Empty,
    }
}

pub fn neg(x: Ival) -> Ival {
    match x {
        Ival::Empty => Ival::Empty,
        Ival::Range(a, b) => mk(-b, -a),
    }
}

fn lo_add(a: f32, c: f32) -> f32 {
    if a.is_finite() && c.is_finite() {
        add_down(a, c)
    } else {
        f32::NEG_INFINITY
    }
}

pub fn add(x: Ival, y: Ival) -> Ival {
    match (norm(x), norm(y)) {
        (Ival::Range(a, b), Ival::Range(c, d)) => mk(lo_add(a, c), -lo_add(-b, -d)),
        _ => Ival::Empty,
    }
}

pub fn sub(x: Ival, y: Ival) -> Ival {
    add(x, neg(y))
}

fn corner_lo(x: f32, y: f32) -> f32 {
    if x == 0.0 || y == 0.0 {
        0.0
    } else {
        mul_down(x, y)
    }
}

fn lo_mul(a: f32, b: f32, c: f32, d: f32) -> f32 {
    min_lo(min_lo(corner_lo(a, c), corner_lo(a, d)), min_lo(corner_lo(b, c), corner_lo(b, d)))
}

pub fn mul(x: Ival, y: Ival) -> Ival {
    match (norm(x), norm(y)) {
        (Ival::Range(a, b), Ival::Range(c, d)) => mk(lo_mul(a, b, c, d), -lo_mul(a, b, -d, -c)),
        _ => Ival::Empty,
    }
}

fn lo_div(e: f32, c: f32, d: f32) -> f32 {
    min_lo(div_down(e, c), div_down(e, d))
}

fn pieces(l: Option<Ival>, r: Option<Ival>) -> DivResult {
    match (l, r) {
        (Some(i), Some(j)) => DivResult::Two(i, j),
        (Some(i), None) | (None, Some(i)) => DivResult::One(i),
        (None, None) => DivResult::Empty,
    }
}

fn div_across(a: f32, b: f32, c: f32, d: f32) -> DivResult {
    let (cc, cd) = (cls(c), cls(d));
    if cls(a) == Sign::Pos {
        pieces(
            (cc == Sign::Neg).then(|| mk(f32::NEG_INFINITY, -div_down(-a, c))),
            (cd == Sign::Pos).then(|| mk(div_down(a, d), f32::INFINITY)),
        )
    } else if cls(b) == Sign::Neg {
        pieces(
            (cd == Sign::Pos).then(|| mk(f32::NEG_INFINITY, -div_down(-b, d))),
            (cc == Sign::Neg).then(|| mk(div_down(b, c), f32::INFINITY)),
        )
    } else {
        DivResult::One(Ival::Range(f32::NEG_INFINITY, f32::INFINITY))
    }
}

/// x / y for the members y != 0 of y.
pub fn div(x: Ival, y: Ival) -> DivResult {
    match (norm(x), norm(y)) {
        (Ival::Range(a, b), Ival::Range(c, d)) => match (cls(c), cls(d)) {
            (Sign::Pos, _) => DivResult::One(mk(lo_div(a, c, d), -lo_div(-b, c, d))),
            (_, Sign::Neg) => DivResult::One(mk(lo_div(b, c, d), -lo_div(-a, c, d))),
            (Sign::Zero, Sign::Zero) => DivResult::Empty,
            _ => div_across(a, b, c, d),
        },
        _ => DivResult::Empty,
    }
}

/// One interval that contains every piece: two pieces become the whole line.
pub fn hull(r: DivResult) -> Ival {
    match r {
        DivResult::Empty => Ival::Empty,
        DivResult::One(i) => i,
        DivResult::Two(_, _) => Ival::Range(f32::NEG_INFINITY, f32::INFINITY),
    }
}

/// A piece of the input box and an enclosure of the function on it.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Piece {
    pub lo: f32,
    pub hi: f32,
    pub enc: Ival,
}

/// The enclosure is empty, or its endpoints and w are finite and hi - lo <= w exactly
/// (hi - lo rounded toward +inf is at most w exactly when hi - lo is).
pub fn width_ok(w: f32, x: Ival) -> bool {
    match x {
        Ival::Empty => true,
        Ival::Range(a, b) => a.is_finite() && b.is_finite() && w.is_finite() && add_up(b, -a) <= w,
    }
}

fn mid(a: f32, b: f32) -> f32 {
    let m = (a + b) * 0.5;
    if m.is_nan() {
        0.0
    } else {
        m
    }
}

/// The outcome of a refinement.
#[derive(Clone, Debug, PartialEq)]
pub enum Refined {
    Met(Vec<Piece>),
    Unmet(Vec<Piece>, Vec<Piece>),
}

/// Enclose f on [lo, hi] to width w, examining at most budget pieces; also returns the
/// budget left.
pub fn refine(f: fn(Ival) -> Ival, lo: f32, hi: f32, w: f32, budget: u64) -> (Refined, u64) {
    let mut queue = VecDeque::from([Piece { lo, hi, enc: f(Ival::Range(lo, hi)) }]);
    let mut done = Vec::new();
    let mut fuel = budget;
    while fuel > 0 {
        let Some(p) = queue.pop_front() else { break };
        fuel -= 1;
        if width_ok(w, p.enc) {
            done.push(p);
        } else {
            let m = mid(p.lo, p.hi);
            queue.push_back(Piece { lo: p.lo, hi: m, enc: f(Ival::Range(p.lo, m)) });
            queue.push_back(Piece { lo: m, hi: p.hi, enc: f(Ival::Range(m, p.hi)) });
        }
    }
    let pending: Vec<Piece> = queue.into_iter().collect();
    if pending.is_empty() {
        (Refined::Met(done), fuel)
    } else {
        (Refined::Unmet(done, pending), fuel)
    }
}

const ONE: Ival = Ival::Range(1.0, 1.0);

/// x * (1 - x).
pub fn quad(x: Ival) -> Ival {
    mul(x, sub(ONE, x))
}

/// 1 / (1 + x * x), the hull of the division.
pub fn runge(x: Ival) -> Ival {
    hull(div(ONE, add(ONE, mul(x, x))))
}
