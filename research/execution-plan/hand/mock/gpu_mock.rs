// Hand-written TEST DOUBLE for the generated `gpu` module (no wgpu, no device). It runs each stage
// through the CPU realisation copied from the CPU plan's generated crate (gen/A), so it checks the
// generated host sequencing and parameter mapping only. NOT a GPU execution.
include!("cpu_stages.rs");
use std::cell::Cell;
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum GpuError { Mock(String) }
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Ran { Gpu, CpuNoDevice, CpuAfterGpuError(GpuError) }
pub struct Gpu { pub uploads: Cell<usize>, pub dispatches: Cell<usize>, pub readbacks: Cell<usize>, pub fail: bool }
impl Gpu {
    pub fn run_segment(&self, input: &[u32], stages: &[(&str, [u32; 4])]) -> Result<Vec<u32>, GpuError> {
        if self.fail { return Err(GpuError::Mock("injected".into())); }
        if input.is_empty() { return Ok(Vec::new()); }
        self.uploads.set(self.uploads.get() + 1);
        let mut v = input.to_vec();
        for (name, p) in stages {
            self.dispatches.set(self.dispatches.get() + 1);
            v = match *name {
                "stage_kernel" => v.iter().map(|&x| kernel(x, p[0])).collect(),
                "stage_pre" => v.iter().map(|&x| pre(x)).collect(),
                n => return Err(GpuError::Mock(format!("unknown stage {n}"))),
            };
        }
        self.readbacks.set(self.readbacks.get() + 1);
        Ok(v)
    }
}
