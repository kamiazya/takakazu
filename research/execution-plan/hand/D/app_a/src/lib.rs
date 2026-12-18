//! Hand-written consumer A: normalizes one record and reports its length.
pub fn normalize_record(xs: &[u32], k: u32) -> Result<(usize, Vec<u32>), u32> {
    pipe_core::normalize(xs, k).map(|v| (v.len(), v))
}
