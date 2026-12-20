pub fn scale(x: u32) -> u32 {
    x.wrapping_mul(45875u32) >> 16u32
}
