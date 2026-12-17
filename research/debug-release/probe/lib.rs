// Probe: which crate's overflow-check setting applies to a library function called from a
// harness built with different flags. Three forms of the same two operations (a plain `+` and
// a shift by a run-time amount): a plain fn (the form the evidentc Rust printer emits), the same
// fn marked #[inline], and a generic fn.
use std::ops::{Add, Shr};

pub fn add_plain(a: u32, b: u32) -> u32 {
    a + b
}

pub fn shr_plain(x: u32, s: u32) -> u32 {
    x >> s
}

#[inline]
pub fn add_inline(a: u32, b: u32) -> u32 {
    a + b
}

#[inline]
pub fn shr_inline(x: u32, s: u32) -> u32 {
    x >> s
}

pub fn add_generic<T: Add<Output = T>>(a: T, b: T) -> T {
    a + b
}

pub fn shr_generic<T: Shr<u32, Output = T>>(x: T, s: u32) -> T {
    x >> s
}
