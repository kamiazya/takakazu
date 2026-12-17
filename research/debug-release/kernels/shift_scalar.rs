// The shift of heat_advance alone, `x >> (s & 31u32)`, as the safety-oracles research record
// (section S) modelled it, so its 42-input count can be compared with rustc directly.

pub fn shr_masked(x: u32, s: u32) -> u32 {
    x >> (s & 31u32)
}
