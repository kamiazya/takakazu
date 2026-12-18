//! Hand-written consumer B: normalizes a batch, each item with its own key.
pub fn normalize_batch(items: &[(&[u32], u32)]) -> Vec<Result<Vec<u32>, u32>> {
    items.iter().map(|(xs, k)| pipe_core::normalize(xs, *k)).collect()
}
