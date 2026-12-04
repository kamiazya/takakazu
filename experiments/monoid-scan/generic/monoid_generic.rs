//! A generic scan over a monoid, written by hand. It is not generated: the Rust AST of the
//! evidentc library has no generic parameters, traits or associated items, so this text is not
//! printed from an AST and no lowering theorem is about it. check.sh compares it with the Lean
//! model (MonoidScan.scan, MonoidScan.scanBlocked) on test vectors.
//!
//! check.sh builds the crate `monoid_generic` from this file followed by the output of
//! `lake exe generate lawful-impls`, which implements `LawfulMonoid` for the instances that
//! have a law theorem in the Lean model, and for no other type.
#![forbid(unsafe_code)]

/// An operation on `T` with a candidate identity. The bound states which items exist; it does
/// not state that `op` is associative or that `IDENTITY` is an identity, and rustc checks
/// neither.
pub trait Monoid {
    type T: Copy;
    const IDENTITY: Self::T;
    fn op(a: Self::T, b: Self::T) -> Self::T;
}

mod sealed {
    pub trait Sealed {}
}

/// A `Monoid` whose operation is associative with the right identity `IDENTITY`, according to
/// a theorem of the Lean model. The supertrait `sealed::Sealed` is in a private module, so no
/// other crate can implement this trait; its implementations are the generated ones at the end
/// of this crate.
pub trait LawfulMonoid: Monoid + sealed::Sealed {}

/// The sequential scan (MonoidScan.scan): the state after each element, from the incoming
/// state `s`, and the outgoing state. Needs no law.
pub fn scan_seq<M: Monoid>(s: M::T, xs: &[M::T]) -> (Vec<M::T>, M::T) {
    let mut state = s;
    let mut out = Vec::with_capacity(xs.len());
    for &x in xs {
        state = M::op(state, x);
        out.push(state);
    }
    (out, state)
}

/// The sequential scan of an array of `N` elements: the state after each element. The last one
/// is the outgoing state. Needs no law.
pub fn scan_array<M: Monoid, const N: usize>(s: M::T, xs: [M::T; N]) -> [M::T; N] {
    let mut state = s;
    let mut out = xs;
    for y in out.iter_mut() {
        state = M::op(state, *y);
        *y = state;
    }
    out
}

/// The blocked form (MonoidScan.scanBlocked) on blocks of `block` elements, the last one
/// shorter when `block` does not divide the length: the summary of every block is its fold
/// from `IDENTITY`; the incoming state of a block is the incoming state of the one before it
/// combined with that block's summary; and every block is scanned from its incoming state.
/// The three passes are separate loops, and the first and the third treat each block on its
/// own. Panics if `block` is 0.
///
/// Equal to `scan_seq` for a lawful monoid (Lean theorem MonoidScan.scanBlocked_eq_scan, about
/// the model, not about this function), hence the bound.
pub fn scan_blocked<M: LawfulMonoid>(s: M::T, xs: &[M::T], block: usize) -> (Vec<M::T>, M::T) {
    assert!(block > 0, "block must not be 0");
    let summaries: Vec<M::T> = xs
        .chunks(block)
        .map(|b| b.iter().fold(M::IDENTITY, |a, &x| M::op(a, x)))
        .collect();
    let mut incoming = Vec::with_capacity(summaries.len());
    let mut state = s;
    for &m in &summaries {
        incoming.push(state);
        state = M::op(state, m);
    }
    let mut out = Vec::with_capacity(xs.len());
    for (b, &t) in xs.chunks(block).zip(&incoming) {
        out.extend(scan_seq::<M>(t, b).0);
    }
    (out, state)
}

/// Xor on `u32`, identity 0.
pub struct Xor;

impl Monoid for Xor {
    type T = u32;
    const IDENTITY: u32 = 0;
    fn op(a: u32, b: u32) -> u32 {
        a ^ b
    }
}

/// Addition modulo 2^32 on `u32`, identity 0.
pub struct WrappingAdd;

impl Monoid for WrappingAdd {
    type T = u32;
    const IDENTITY: u32 = 0;
    fn op(a: u32, b: u32) -> u32 {
        a.wrapping_add(b)
    }
}

/// Subtraction modulo 2^32 on `u32`, with 0: not associative, so not a monoid. rustc accepts
/// this implementation of `Monoid`. It has no implementation of `LawfulMonoid`.
pub struct WrappingSub;

impl Monoid for WrappingSub {
    type T = u32;
    const IDENTITY: u32 = 0;
    fn op(a: u32, b: u32) -> u32 {
        a.wrapping_sub(b)
    }
}
