#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Px { pub r: u32, pub g: u32, pub b: u32 }
// F3.CaseD.lumaW via F3.CaseD.lumaProgram (Evidentc.Ir.Program)
pub fn luma_kernel(r: u32, g: u32, b: u32) -> u32 {
    (r & 255u32).wrapping_mul(2u32).wrapping_add((g & 255u32).wrapping_mul(5u32)).wrapping_add(b & 255u32) >> 3u32
}
pub fn luma(p: Px) -> u32 { luma_kernel(p.r, p.g, p.b) }
