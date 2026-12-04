// Conversions of experiments/conversions written with WGSL's own built-ins, for a run on a GPU
// (experiments/gpu-conformance/run-conversions.sh, by hand, not in CI). Hand-written, not
// generated and not proven. Every function takes and returns a u32 word: an f32 as its bits, an
// i32 as its two's complement bits.
//
// WGSL § 15.7.6 lets an inexact integer to float conversion take either neighbour, and makes a
// float to integer conversion of a NaN indeterminate; under the Finite Math Assumption
// (§ 15.7.2) an infinity may give an indeterminate value too, and a bitcast may flush a
// subnormal to zero. A run on one driver observes what that driver does there; it proves
// nothing about another.

// f32 to i32: toward zero, clamped to [-2^31, 2^31 - 128] (§ 15.7.6, § 17.1.2.5).
fn f32_to_i32(w: u32) -> u32 {
    return bitcast<u32>(i32(bitcast<f32>(w)));
}

// f32 to u32: toward zero, clamped to [0, 2^32 - 256] (§ 15.7.6, § 17.1.2.16).
fn f32_to_u32(w: u32) -> u32 {
    return u32(bitcast<f32>(w));
}

// u32 to f32 (§ 15.7.6, § 17.1.2.4): either neighbour when inexact.
fn u32_to_f32(w: u32) -> u32 {
    return bitcast<u32>(f32(w));
}

// i32 to f32 (§ 15.7.6, § 17.1.2.4): either neighbour when inexact.
fn i32_to_f32(w: u32) -> u32 {
    return bitcast<u32>(f32(bitcast<i32>(w)));
}

// The bitcast u32 to f32 and back (§ 17.2.1).
fn f32_bits_roundtrip(w: u32) -> u32 {
    return bitcast<u32>(bitcast<f32>(w));
}

// i16 (the low 16 bits) to i32, sign extension with extractBits (signed, § 17.5.25).
fn i16_to_i32(w: u32) -> u32 {
    return bitcast<u32>(extractBits(bitcast<i32>(w), 0u, 16u));
}
