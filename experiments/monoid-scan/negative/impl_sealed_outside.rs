//! Must not compile: a type of another crate tries to implement the sealed supertrait itself,
//! by its path in the crate.
use monoid_generic::{LawfulMonoid, Monoid};

pub struct LocalSub;

impl Monoid for LocalSub {
    type T = u32;
    const IDENTITY: u32 = 0;
    fn op(a: u32, b: u32) -> u32 {
        a.wrapping_sub(b)
    }
}

impl monoid_generic::sealed::Sealed for LocalSub {}
impl LawfulMonoid for LocalSub {}

fn main() {}
