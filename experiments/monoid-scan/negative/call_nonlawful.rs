//! Must not compile: the blocked scan of the crate is called with an implementation of
//! `Monoid` that has no implementation of `LawfulMonoid`.
use monoid_generic::{scan_blocked, WrappingSub};

fn main() {
    let (states, out) = scan_blocked::<WrappingSub>(100, &[1, 2, 3, 4, 5, 6, 7, 8], 4);
    println!("{states:?} {out}");
}
