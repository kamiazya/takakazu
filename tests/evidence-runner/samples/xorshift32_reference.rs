// One step of xorshift32 (13, 17, 5) from its description, with the shifts as products and quotients modulo 2^32.
pub fn expected([state]: [u32; 1]) -> u32 {
    let mut x = state as u64;
    x ^= x * (1 << 13) % (1 << 32);
    x ^= x / (1 << 17);
    x ^= x * (1 << 5) % (1 << 32);
    x as u32
}
