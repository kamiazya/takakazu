//! Hand-written CPU-only consumer (research-only).
#![deny(warnings)]

/// Calls the CPU realisation; the error is the model's `Rejected`, reached through `pipe_cpu`'s signature.
pub fn run(xs: &[u32], k: u32) -> Result<Vec<u32>, u32> {
    pipe_cpu::normalize(xs, k).map_err(|r| r.value)
}
