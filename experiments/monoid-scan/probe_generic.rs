//! The generic scan of generic/monoid_generic.rs at each instance and at four elements, with
//! the signatures of the emitted functions, so that count_ops.py can compare the optimized
//! LLVM IR of the two. Not part of any API.
use monoid_generic::{scan_array, WrappingAdd, WrappingSub, Xor};

pub fn scan4_xor(s: u32, x0: u32, x1: u32, x2: u32, x3: u32) -> [u32; 4] {
    scan_array::<Xor, 4>(s, [x0, x1, x2, x3])
}

pub fn scan4_wrapping_add(s: u32, x0: u32, x1: u32, x2: u32, x3: u32) -> [u32; 4] {
    scan_array::<WrappingAdd, 4>(s, [x0, x1, x2, x3])
}

pub fn scan4_wrapping_sub(s: u32, x0: u32, x1: u32, x2: u32, x3: u32) -> [u32; 4] {
    scan_array::<WrappingSub, 4>(s, [x0, x1, x2, x3])
}
