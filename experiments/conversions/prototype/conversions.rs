//! Conversions between fixed-width integers, f32 and the fixed-point format Q15.16, written by
//! hand with Rust's own operators (`as`, `TryFrom`, `clamp`, `>>`, `f32::to_bits` and
//! `f32::from_bits`). Not generated from the model and not proven: vectors_cpu.rs compares
//! every function with the vectors that experiments/conversions generates from its Lean
//! definitions.
//!
//! Every function takes a 32-bit word and returns a 32-bit word (an f32 as its bits, an i32 or
//! i16 as its two's complement bits sign-extended to 32, a u16 or u8 zero-extended), or `None`
//! where a checked conversion fails or the WGSL model has no value. Functions whose input is
//! narrower than 32 bits read the low bits of the word. A Q15.16 number is an i32 word `r` of
//! value `r / 2^16`.

/// u8 to u32, zero extension (exact).
pub fn u8_to_u32(w: u32) -> u32 {
    u32::from(w as u8)
}

/// u16 to u32, zero extension (exact).
pub fn u16_to_u32(w: u32) -> u32 {
    u32::from(w as u16)
}

/// i8 to i32, sign extension (exact).
pub fn i8_to_i32(w: u32) -> u32 {
    i32::from(w as u8 as i8) as u32
}

/// i16 to i32, sign extension (exact).
pub fn i16_to_i32(w: u32) -> u32 {
    i32::from(w as u16 as i16) as u32
}

/// u32 to u16, wrapping: the low 16 bits.
pub fn u32_to_u16_wrapping(w: u32) -> u32 {
    u32::from(w as u16)
}

/// u32 to u16, saturating.
pub fn u32_to_u16_saturating(w: u32) -> u32 {
    w.min(0xFFFF)
}

/// u32 to u16, checked.
pub fn u32_to_u16_checked(w: u32) -> Option<u32> {
    u16::try_from(w).ok().map(u32::from)
}

/// u32 to u8, wrapping: the low 8 bits.
pub fn u32_to_u8_wrapping(w: u32) -> u32 {
    u32::from(w as u8)
}

/// u32 to u8, saturating.
pub fn u32_to_u8_saturating(w: u32) -> u32 {
    w.min(u32::from(u8::MAX))
}

/// u32 to u8, checked.
pub fn u32_to_u8_checked(w: u32) -> Option<u32> {
    u8::try_from(w).ok().map(u32::from)
}

/// i32 to i16, wrapping: the low 16 bits.
pub fn i32_to_i16_wrapping(w: u32) -> u32 {
    i32::from(w as i32 as i16) as u32
}

/// i32 to i16, saturating.
pub fn i32_to_i16_saturating(w: u32) -> u32 {
    (w as i32).clamp(i32::from(i16::MIN), i32::from(i16::MAX)) as u32
}

/// i32 to i16, checked.
pub fn i32_to_i16_checked(w: u32) -> Option<u32> {
    i16::try_from(w as i32).ok().map(|v| i32::from(v) as u32)
}

/// u32 to f32 (round to nearest, ties to even).
pub fn u32_to_f32(w: u32) -> u32 {
    (w as f32).to_bits()
}

/// i32 to f32 (round to nearest, ties to even).
pub fn i32_to_f32(w: u32) -> u32 {
    (w as i32 as f32).to_bits()
}

/// f32 to i32 with Rust's `as`: toward zero, NaN to 0, saturating.
pub fn f32_to_i32_as(w: u32) -> u32 {
    f32::from_bits(w) as i32 as u32
}

/// f32 to u32 with Rust's `as`: toward zero, NaN to 0, saturating.
pub fn f32_to_u32_as(w: u32) -> u32 {
    f32::from_bits(w) as u32
}

/// f32 to i32, checked: `None` for a NaN, an infinity, or a truncation outside the range. Every
/// f32 in [-2^31, 2^31) truncates into the range, and the comparisons are false for a NaN.
pub fn f32_to_i32_checked(w: u32) -> Option<u32> {
    let x = f32::from_bits(w);
    if x >= -2147483648.0 && x < 2147483648.0 {
        Some(x as i32 as u32)
    } else {
        None
    }
}

/// f32 to u32, checked: values in (-1, 2^32) truncate into the range.
pub fn f32_to_u32_checked(w: u32) -> Option<u32> {
    let x = f32::from_bits(w);
    if x > -1.0 && x < 4294967296.0 {
        Some(x as u32)
    } else {
        None
    }
}

/// f32 to i32 as the WGSL specification states it (§ 15.7.6): clamp to the i32 values that are
/// f32 values, [-2^31, 2^31 - 128], then truncate; `None` for a NaN or an infinity.
pub fn f32_to_i32_wgsl(w: u32) -> Option<u32> {
    let x = f32::from_bits(w);
    if x.is_finite() {
        Some(x.clamp(-2147483648.0, 2147483520.0) as i32 as u32)
    } else {
        None
    }
}

/// f32 to u32 as the WGSL specification states it: clamp to [0, 2^32 - 256], then truncate.
pub fn f32_to_u32_wgsl(w: u32) -> Option<u32> {
    let x = f32::from_bits(w);
    if x.is_finite() {
        Some(x.clamp(0.0, 4294967040.0) as u32)
    } else {
        None
    }
}

/// The bitcast u32 to f32 and back.
pub fn f32_bits_roundtrip(w: u32) -> u32 {
    f32::from_bits(w).to_bits()
}

/// i16 (the low 16 bits) to Q15.16.
pub fn i16_to_fix(w: u32) -> u32 {
    (i32::from(w as u16 as i16) << 16) as u32
}

/// Q7.8 (the low 16 bits, an i16 of value q / 2^8) to Q15.16.
pub fn q7_8_to_fix(w: u32) -> u32 {
    (i32::from(w as u16 as i16) << 8) as u32
}

/// Q15.16 to an integer, toward negative infinity (arithmetic shift).
pub fn fix_floor(w: u32) -> u32 {
    ((w as i32) >> 16) as u32
}

/// Q15.16 to f32: the i32 rounded to f32 (ties to even), times 2^-16 (exact).
pub fn fix_to_f32(w: u32) -> u32 {
    ((w as i32) as f32 * (1.0 / 65536.0)).to_bits()
}

/// f32 to Q15.16, checked: `x * 2^16` truncated, `None` for a NaN, an infinity or out of range.
pub fn f32_to_fix_checked(w: u32) -> Option<u32> {
    let y = f32::from_bits(w) * 65536.0;
    if y >= -2147483648.0 && y < 2147483648.0 {
        Some(y as i32 as u32)
    } else {
        None
    }
}

/// f32 to Q15.16, saturating (Rust's `as` on `x * 2^16`).
pub fn f32_to_fix_saturating(w: u32) -> u32 {
    (f32::from_bits(w) * 65536.0) as i32 as u32
}
