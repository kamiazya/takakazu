//! A public API written by hand over internal generated items.

/// `[t / g, t % g]` of the mix of the eight words of `a`, where `g` is `d`, or 1 when `d` is 0,
/// through the internal generated `guarded_div_rem`.
pub fn div_rem(a: [u32; 8], d: u32) -> [u32; 2] {
    crate::div::guarded_div_rem(a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7], d)
}

/// Two steps of the four-word state, through the internal generated `array_state_advance`.
pub fn advance_twice(state: &mut [u32; 4]) {
    crate::state::array_state_advance(state);
    crate::state::array_state_advance(state);
}
