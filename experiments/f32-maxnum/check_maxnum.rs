//! The Rust check of H4 and H5 (PREREGISTRATION.md, sections 4 and 6), written by hand, no
//! crates. Linked against a library `maxnum` with `max_num` and `min_num` (the generator's
//! `rust` output for H4, its `rust-builtin` output for H5), it runs both on every ordered pair
//! of the 21 bit patterns of section 6 and requires:
//! - both operands NaNs: a NaN;
//! - operands that compare equal (`x == y`, two zeros of either sign included): the first
//!   operand's bits;
//! - otherwise: the bits of `f32::max` / `f32::min`, computed in this program.
//! The expected values come from Rust's `f32::max` and `f32::min` and from that rule, not from
//! the Lean model. Prints a JSON object (every comparison) on standard output and a summary on
//! standard error. Exit code 0 when no comparison failed, 1 otherwise.
//!
//! Usage: check_maxnum LABEL

use maxnum::{max_num, min_num};

const PATTERNS: [u32; 21] = [
    0x00000000, // +0
    0x80000000, // -0
    0x00000001, // smallest positive subnormal
    0x80000001, // its negative
    0x007FFFFF, // largest subnormal
    0x00800000, // smallest normal
    0x3F800000, // 1.0
    0xBF800000, // -1.0
    0x3F000000, // 0.5
    0x3FC00000, // 1.5
    0x40000000, // 2.0
    0xC0000000, // -2.0
    0x7F7FFFFF, // largest finite
    0xFF7FFFFF, // its negative
    0x7F800000, // +inf
    0xFF800000, // -inf
    0x7FC00000, // quiet NaN
    0x7FC00001, // NaN with a payload
    0xFFC00000, // negative NaN
    0x7F800001, // signalling NaN
    0x3DCCCCCD, // 0.1
];

/// The expected result of `op` on `(a, b)` as text, and whether `got` meets it.
fn expect(a: u32, b: u32, builtin: f32, got: f32) -> (String, bool) {
    let (x, y) = (f32::from_bits(a), f32::from_bits(b));
    if x.is_nan() && y.is_nan() {
        ("nan".to_string(), got.is_nan())
    } else if x == y {
        (format!("0x{a:08x}"), got.to_bits() == a)
    } else {
        (format!("0x{:08x}", builtin.to_bits()), got.to_bits() == builtin.to_bits())
    }
}

fn main() {
    let label = std::env::args().nth(1).expect("usage: check_maxnum LABEL");
    let mut rows = Vec::new();
    let mut failed = 0;
    let mut zeros = Vec::new();
    for &a in &PATTERNS {
        for &b in &PATTERNS {
            let (x, y) = (f32::from_bits(a), f32::from_bits(b));
            let ops = [("max", f32::max(x, y), max_num(x, y)), ("min", f32::min(x, y), min_num(x, y))];
            for (op, builtin, got) in ops {
                let (want, ok) = expect(a, b, builtin, got);
                if !ok {
                    failed += 1;
                }
                let got_bits = got.to_bits();
                if x == 0.0 && y == 0.0 && a != b {
                    zeros.push(format!("{op}(0x{a:08x}, 0x{b:08x}) = 0x{got_bits:08x}"));
                }
                rows.push(format!(
                    "  [\"{op}\", \"0x{a:08x}\", \"0x{b:08x}\", \"{want}\", \"0x{got_bits:08x}\", {ok}]"
                ));
            }
        }
    }
    let pairs = PATTERNS.len() * PATTERNS.len();
    println!("{{\"label\": \"{label}\", \"pairs\": {pairs}, \"comparisons\": {}, \"failed\": {failed},", rows.len());
    println!(" \"columns\": [\"op\", \"x\", \"y\", \"expected\", \"observed\", \"ok\"],");
    println!(" \"rows\": [\n{}\n ]}}", rows.join(",\n"));
    eprintln!("{label}: {pairs} pairs, {} comparisons, {failed} failed", rows.len());
    eprintln!("{label}: two zeros of different sign: {}", zeros.join(", "));
    std::process::exit(if failed == 0 { 0 } else { 1 });
}
