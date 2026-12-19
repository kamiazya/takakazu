pub use common::Px;
pub fn luma(p: Px) -> u32 { common::luma_kernel(p.r, p.g, p.b) }
