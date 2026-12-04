//! Run time of the scan of blocks of four words through the generic Rust (scan_array of
//! generic/monoid_generic.rs at each instance) and through the emitted Rust (scan4_*), for
//! measure.py. Prints, for each instance and each of the two, one line
//! `NAME (generic|emitted) NANOSECONDS CHECKSUM`; the two checksums of an instance are equal
//! when the two compute the same states. Not part of check.sh.
use monoid_generic::{scan_array, WrappingAdd, WrappingSub, Xor};
use std::hint::black_box;
use std::time::Instant;

const BLOCKS: u32 = 1 << 26;

fn run(name: &str, kind: &str, f: impl Fn(u32, [u32; 4]) -> [u32; 4]) {
    let mut x = 0x2545F491u32;
    let mut s = 1u32;
    let mut sum = 0u32;
    let start = Instant::now();
    for _ in 0..BLOCKS {
        x ^= x << 13;
        x ^= x >> 17;
        x ^= x << 5;
        let w = f(black_box(s), [x, x.rotate_left(7), x.rotate_left(13), x.rotate_left(21)]);
        s = w[3];
        sum = sum.wrapping_add(w[1]);
    }
    println!("{name} {kind} {} {}", start.elapsed().as_nanos(), sum ^ s);
}

fn main() {
    run("xor", "generic", scan_array::<Xor, 4>);
    run("xor", "emitted", |s, b| monoid_scan::scan4_xor(s, b[0], b[1], b[2], b[3]));
    run("wrapping_add", "generic", scan_array::<WrappingAdd, 4>);
    run("wrapping_add", "emitted", |s, b| monoid_scan::scan4_wrapping_add(s, b[0], b[1], b[2], b[3]));
    run("wrapping_sub", "generic", scan_array::<WrappingSub, 4>);
    run("wrapping_sub", "emitted", |s, b| monoid_scan::scan4_wrapping_sub(s, b[0], b[1], b[2], b[3]));
}
