//! Must not compile: a type of another crate implements `Monoid`, which rustc accepts, and
//! then `LawfulMonoid`, without the sealed supertrait.
use monoid_generic::{LawfulMonoid, Monoid};

pub struct LocalSub;

impl Monoid for LocalSub {
    type T = u32;
    const IDENTITY: u32 = 0;
    fn op(a: u32, b: u32) -> u32 {
        a.wrapping_sub(b)
    }
}

impl LawfulMonoid for LocalSub {}

fn main() {}
