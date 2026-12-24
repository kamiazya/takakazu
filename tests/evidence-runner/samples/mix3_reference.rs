// (a xor floor(b / 128)) * 2654435769 - c modulo 2^32, in 128-bit integers.
pub fn expected([a, b, c]: [u32; 3]) -> u32 {
    ((a as i128 ^ (b as i128 / 128)) * 2654435769 - c as i128).rem_euclid(1 << 32) as u32
}
