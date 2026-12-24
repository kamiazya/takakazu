pub fn mix3(a: u32, b: u32, c: u32) -> u32 {
    (a ^ (b >> 7u32)).wrapping_mul(2654435769u32).wrapping_sub(c)
}