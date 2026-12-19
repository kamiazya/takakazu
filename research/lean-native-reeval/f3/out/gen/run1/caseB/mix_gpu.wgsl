// F3.CaseB.wgslReal via F3.CaseB.mixWgsl (Evidentc.Wgsl.U32FnDef)
fn mix(x: u32, y: u32) -> u32 {
    return (x ^ (y << 3u)) + y;
}
