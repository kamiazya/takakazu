pub fn prefix_xor(q: u32, s: u32) -> [u32; 2] {
    let x1 = q ^ (q << 1u32);
    let x2 = x1 ^ (x1 << 2u32);
    let x3 = x2 ^ (x2 << 4u32);
    let x4 = x3 ^ (x3 << 8u32);
    let x5 = x4 ^ (x4 << 16u32);
    let m = if s == 0u32 { x5 } else { x5 ^ 4294967295u32 };
    [m, m >> 31u32]
}
