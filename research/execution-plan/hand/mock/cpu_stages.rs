// copied from gen/A/pipe/lib.rs (generated)
#[allow(dead_code)]
mod cpu {
// lean: Pipe.fold16
pub fn fold16(x_0: u32) -> u32 {
    x_0 ^ (x_0 >> 16)
}

// lean: Pipe.kernel
pub fn kernel(x_0: u32, k_1: u32) -> u32 {
    fold16((rot13((x_0).wrapping_mul(2654435761u32))).wrapping_add(k_1)) ^ (k_1 << 1)
}

// lean: Pipe.pre
pub fn pre(x_0: u32) -> u32 {
    x_0 ^ (x_0 >> 7)
}

// lean: Pipe.rot13
pub fn rot13(x_0: u32) -> u32 {
    (x_0 << 13) | (x_0 >> 19)
}

}
#[allow(unused_imports)]
use cpu::{kernel, pre};
