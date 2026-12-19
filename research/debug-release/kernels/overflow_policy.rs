// Copied verbatim from the Rust block of experiments/overflow-policy/README.md (section "The
// functions"), the two of the 13 emitted functions that the README prints. Not regenerated:
// generating needs a Lean build.

pub fn u32_checked_add(a: u32, b: u32) -> [u32; 2] {
    [if a.wrapping_add(b) < a { 0u32 } else { a.wrapping_add(b) }, if a.wrapping_add(b) < a { 0u32 } else { 1u32 }]
}

pub fn i32_saturating_add(a: u32, b: u32) -> u32 {
    if (((a ^ a.wrapping_add(b)) & (b ^ a.wrapping_add(b))) >> 31u32) == 0u32 { a.wrapping_add(b) } else { (a >> 31u32).wrapping_add(2147483647u32) }
}
