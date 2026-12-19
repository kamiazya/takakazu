//! Hand-written downstream (research-only). The consumer names the compute site: two functions, no selection
//! policy and no fallback. Consumer-facing error type: the offending value (a hand-written wrapper).
#![deny(warnings)]

/// Errors seen by this consumer.
#[derive(Debug, PartialEq, Eq)]
pub enum Error {
    /// The model rejected an input value.
    Rejected(u32),
    /// The device failed (GPU site only).
    #[cfg(feature = "gpu")]
    Gpu(pipe_gpu::GpuError),
}

/// The CPU site.
pub fn normalize_cpu(xs: &[u32], k: u32) -> Result<Vec<u32>, Error> {
    pipe_cpu::normalize(xs, k).map_err(|r| Error::Rejected(r.value))
}

/// The GPU site (async; the caller brings the executor and the device).
#[cfg(feature = "gpu")]
pub async fn normalize_gpu(gpu: &pipe_gpu::Gpu, xs: &[u32], k: u32) -> Result<Vec<u32>, Error> {
    match pipe_gpu::normalize(gpu, xs, k).await {
        Ok(r) => r.map_err(|r| Error::Rejected(r.value)),
        Err(e) => Err(Error::Gpu(e)),
    }
}

/// Type identity across the two crates: a result of the CPU crate and a result of the GPU crate go into one
/// `Vec` and are compared with `==`. This compiles only if both crates name the same model types.
#[cfg(feature = "gpu")]
pub async fn same_on_both(gpu: &pipe_gpu::Gpu, xs: &[u32], k: u32) -> Result<bool, pipe_gpu::GpuError> {
    let on_cpu = pipe_cpu::normalize(xs, k);
    let on_gpu = pipe_gpu::normalize(gpu, xs, k).await?;
    let both = vec![on_cpu, on_gpu];
    Ok(both[0] == both[1])
}

/// The blocking wrapper, if the consumer wants it.
#[cfg(feature = "blocking")]
pub fn normalize_gpu_blocking(gpu: &pipe_gpu::Gpu, xs: &[u32], k: u32) -> Result<Vec<u32>, Error> {
    match pipe_gpu::blocking::normalize(gpu, xs, k) {
        Ok(r) => r.map_err(|r| Error::Rejected(r.value)),
        Err(e) => Err(Error::Gpu(e)),
    }
}

#[cfg(test)]
mod tests {
    #[test]
    fn rejected_value_is_reported() {
        assert_eq!(super::normalize_cpu(&[1, 0xF000_0000], 0), Err(super::Error::Rejected(0xF000_0000)));
    }

    #[test]
    fn wgsl_is_available_without_the_gpu_feature() {
        assert!(pipe_gpu::KERNEL_WGSL.contains("fn stage_kernel"));
    }
}
