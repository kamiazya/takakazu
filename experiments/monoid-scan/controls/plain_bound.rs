//! Control: a plain trait bound does not establish a law.
//!
//! `scan_blocked_plain` is the blocked form of generic/monoid_generic.rs with the bound
//! `Monoid` in place of `LawfulMonoid`. `LocalSub` implements `Monoid` in this crate with an
//! operation that is not associative; rustc accepts the implementation and the call. On the
//! input of the Lean theorems MonoidScan.sub32_seq and MonoidScan.sub32_blocked (the state 100,
//! the words 1 to 8, blocks of 4) the blocked form then returns other states than the
//! sequential scan: the values of those theorems. With `Xor` the two agree on the same input
//! (MonoidScan.lawful_on_control).
//!
//! Exit code 0 when every value below is the expected one, 1 otherwise.
use monoid_generic::{scan_seq, Monoid, WrappingSub, Xor};

fn scan_blocked_plain<M: Monoid>(s: M::T, xs: &[M::T], block: usize) -> (Vec<M::T>, M::T) {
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

/// An implementation of `Monoid` outside the crate that defines the trait, with an operation
/// that is not associative.
struct LocalSub;

impl Monoid for LocalSub {
    type T = u32;
    const IDENTITY: u32 = 0;
    fn op(a: u32, b: u32) -> u32 {
        a.wrapping_sub(b)
    }
}

const STATE: u32 = 100;
const WORDS: [u32; 8] = [1, 2, 3, 4, 5, 6, 7, 8];

fn check(name: &str, got: (Vec<u32>, u32), want: (&[u32], u32)) -> bool {
    let ok = got.0 == want.0 && got.1 == want.1;
    println!("{name}: {:?} {}{}", got.0, got.1, if ok { "" } else { " UNEXPECTED" });
    ok
}

fn main() {
    let sub_seq: (&[u32], u32) = (&[99, 97, 94, 90, 85, 79, 72, 64], 64);
    let sub_blocked: (&[u32], u32) = (&[99, 97, 94, 90, 105, 99, 92, 84], 136);
    let xor_both: (&[u32], u32) = (&[101, 103, 100, 96, 101, 99, 100, 108], 108);
    let mut ok = true;
    ok &= check("LocalSub sequential", scan_seq::<LocalSub>(STATE, &WORDS), sub_seq);
    ok &= check("LocalSub blocked", scan_blocked_plain::<LocalSub>(STATE, &WORDS, 4), sub_blocked);
    ok &= check("WrappingSub sequential", scan_seq::<WrappingSub>(STATE, &WORDS), sub_seq);
    ok &= check("WrappingSub blocked", scan_blocked_plain::<WrappingSub>(STATE, &WORDS, 4), sub_blocked);
    ok &= check("Xor sequential", scan_seq::<Xor>(STATE, &WORDS), xor_both);
    ok &= check("Xor blocked", scan_blocked_plain::<Xor>(STATE, &WORDS, 4), xor_both);
    if !ok {
        std::process::exit(1);
    }
    println!("plain bound: the non-lawful implementations compile, and their blocked form differs from the sequential scan in 4 states and the outgoing state");
}
