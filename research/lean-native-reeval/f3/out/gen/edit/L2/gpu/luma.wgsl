struct Px { r: u32, g: u32, b: u32 }
// F3.CaseD.lumaW2 via F3.CaseD.lumaProgram2 (Evidentc.Ir.Program)
fn luma_kernel(r: u32, g: u32, b: u32) -> u32 {
    return ((((r & 255u) << 1u) + ((g & 255u) * 5u)) + (b & 255u)) >> 3u;
}
fn luma(p: Px) -> u32 { return luma_kernel(p.r, p.g, p.b); }
