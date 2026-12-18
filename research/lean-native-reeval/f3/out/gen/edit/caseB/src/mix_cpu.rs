// F3.CaseB.rustReal via F3.CaseB.mixRust (Evidentc.Rust.U32FnDef)
pub fn mix(x: u32, y: u32) -> u32 {
    (x ^ (y << 3u32)).wrapping_add(y)
}
