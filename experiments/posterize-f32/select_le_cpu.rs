// Checks the generated functions step_of and select_le of experiments/posterize-f32 (crate
// `select_le`, built from the emitted out/select_le.rs) on the CPU, against an oracle written
// with Rust's own `<=` on f32, independent of the Lean model:
//
// - step_of(x) against `if 0.5 <= x { 1.0 } else { 0.0 }` on each value of INPUTS;
// - select_le(x, y) against `if x <= y { 1.0 } else { 0.0 }` on every ordered pair of INPUTS.
//
// Rust's `<=` on f32 is IEEE 754 compareQuietLessEqual (false when an operand is a NaN, true on
// two zeros of either sign). The results are compared by their bits (1.0 or +0; no NaN result).
// A control: on these inputs the oracle must differ from the same choice written with `<`
// (`x < y` for select_le, and `!(x < 0.5)`, the comparison with its operands exchanged, for
// step), so that the inputs tell `<=` from `<`.
//
// Usage: select_le_cpu. Exit code 0 if every check passed, 1 if one failed.
use std::process::exit;

use select_le::{select_le, step_of};

/// Both zeros, subnormals, 0.5 and its neighbours, ±1, the largest finite values, ±∞, a quiet
/// NaN, a quiet NaN with a payload, a negative NaN and a signalling NaN.
const INPUTS: [u32; 19] = [
    0x00000000, 0x80000000, 0x00000001, 0x80000001, 0x007FFFFF, 0x3EFFFFFF, 0x3F000000,
    0x3F000001, 0x3F800000, 0xBF800000, 0x7F7FFFFF, 0xFF7FFFFF, 0x7F800000, 0xFF800000,
    0x7FC00000, 0x7FC12345, 0xFFC00000, 0x7F800001, 0xBF000000,
];

fn oracle(le: bool) -> f32 {
    if le { 1.0 } else { 0.0 }
}

fn main() {
    if std::env::args().len() != 1 {
        eprintln!("usage: select_le_cpu");
        exit(2);
    }
    let (mut step_bad, mut step_ones, mut step_lt_differ) = (0u64, 0u64, 0u64);
    for &b in INPUTS.iter() {
        let x = f32::from_bits(b);
        let want = oracle(0.5 <= x);
        let got = step_of(x);
        if got.to_bits() != want.to_bits() {
            step_bad += 1;
            println!("step_of mismatch: x={:#010x} expected {:#010x} got {:#010x}", b, want.to_bits(), got.to_bits());
        }
        if want == 1.0 {
            step_ones += 1;
        }
        if oracle(!(x < 0.5)).to_bits() != want.to_bits() {
            step_lt_differ += 1;
        }
    }
    let (mut pairs, mut le_bad, mut le_ones, mut le_lt_differ) = (0u64, 0u64, 0u64, 0u64);
    for &a in INPUTS.iter() {
        for &b in INPUTS.iter() {
            let (x, y) = (f32::from_bits(a), f32::from_bits(b));
            pairs += 1;
            let want = oracle(x <= y);
            let got = select_le(x, y);
            if got.to_bits() != want.to_bits() {
                le_bad += 1;
                if le_bad <= 5 {
                    println!(
                        "select_le mismatch: x={:#010x} y={:#010x} expected {:#010x} got {:#010x}",
                        a, b, want.to_bits(), got.to_bits()
                    );
                }
            }
            if want == 1.0 {
                le_ones += 1;
            }
            if oracle(x < y).to_bits() != want.to_bits() {
                le_lt_differ += 1;
            }
        }
    }
    println!(
        "step_of: {} inputs, {} mismatched against the oracle, {} results 1.0; the oracle differs from !(x < 0.5) on {}",
        INPUTS.len(), step_bad, step_ones, step_lt_differ
    );
    println!(
        "select_le: {} ordered pairs, {} mismatched against the oracle, {} results 1.0; the oracle differs from x < y on {}",
        pairs, le_bad, le_ones, le_lt_differ
    );
    if step_bad > 0 || le_bad > 0 || step_lt_differ == 0 || le_lt_differ == 0 {
        exit(1);
    }
}
