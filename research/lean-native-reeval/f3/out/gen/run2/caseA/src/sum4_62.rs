// F3.CaseA.twoWords via LeanNativeFrontend.M3.r3Program (Evidentc.Ir.ArrayProgram)
pub fn sum4_62(a_hi: u32, a_lo: u32, b_hi: u32, b_lo: u32, c_hi: u32, c_lo: u32, d_hi: u32, d_lo: u32) -> [u32; 2] {
    let s1_lo = a_lo.wrapping_add(b_lo);
    let s1_hi = a_hi.wrapping_add(b_hi).wrapping_add(if s1_lo < a_lo { 1u32 } else { 0u32 });
    let s2_lo = s1_lo.wrapping_add(c_lo);
    let s2_hi = s1_hi.wrapping_add(c_hi).wrapping_add(if s2_lo < s1_lo { 1u32 } else { 0u32 });
    let s3_lo = s2_lo.wrapping_add(d_lo);
    [s2_hi.wrapping_add(d_hi).wrapping_add(if s3_lo < s2_lo { 1u32 } else { 0u32 }), s3_lo]
}
