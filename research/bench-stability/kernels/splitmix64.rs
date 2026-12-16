pub fn splitmix64_next(s_hi: u32, s_lo: u32) -> [u32; 4] {
    let cse_6 = s_lo.wrapping_add(2135587861u32);
    let x_hi = s_hi.wrapping_add(2654435769u32).wrapping_add(if cse_6 < s_lo { 1u32 } else { 0u32 });
    let x_lo = cse_6;
    let a_hi = x_hi ^ (x_hi >> 30u32);
    let a_lo = x_lo ^ ((x_lo >> 30u32) ^ (x_hi << 2u32));
    let cse_2 = (a_lo << 16u32) >> 16u32;
    let cse_0 = cse_2.wrapping_mul(7396u32);
    let cse_7 = a_lo >> 16u32;
    let cse_3 = cse_7.wrapping_mul(58809u32);
    let b_hi = cse_7.wrapping_mul(7396u32).wrapping_add(cse_0 >> 16u32).wrapping_add(cse_3 >> 16u32).wrapping_add((cse_2.wrapping_mul(58809u32) >> 16u32).wrapping_add((cse_0 << 16u32) >> 16u32).wrapping_add((cse_3 << 16u32) >> 16u32) >> 16u32).wrapping_add(a_hi.wrapping_mul(484763065u32)).wrapping_add(a_lo.wrapping_mul(3210233709u32));
    let b_lo = a_lo.wrapping_mul(484763065u32);
    let c_hi = b_hi ^ (b_hi >> 27u32);
    let c_lo = b_lo ^ ((b_lo >> 27u32) ^ (b_hi << 5u32));
    let cse_4 = (c_lo << 16u32) >> 16u32;
    let cse_1 = cse_4.wrapping_mul(4913u32);
    let cse_8 = c_lo >> 16u32;
    let cse_5 = cse_8.wrapping_mul(4587u32);
    let d_hi = cse_8.wrapping_mul(4913u32).wrapping_add(cse_1 >> 16u32).wrapping_add(cse_5 >> 16u32).wrapping_add((cse_4.wrapping_mul(4587u32) >> 16u32).wrapping_add((cse_1 << 16u32) >> 16u32).wrapping_add((cse_5 << 16u32) >> 16u32) >> 16u32).wrapping_add(c_hi.wrapping_mul(321982955u32)).wrapping_add(c_lo.wrapping_mul(2496678331u32));
    let d_lo = c_lo.wrapping_mul(321982955u32);
    [x_hi, x_lo, d_hi ^ (d_hi >> 31u32), d_lo ^ ((d_lo >> 31u32) ^ (d_hi << 1u32))]
}
