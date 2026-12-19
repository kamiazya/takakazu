//! TEST DOUBLE of the generated `gpu` module, sync (X1), (P3 harness only). No wgpu, no device: NOT GPU EVIDENCE.
//! It follows the runtime's branch order (lost, empty, too large, unknown stage, dispatch, readback) and emits the
//! same events at the same points, so the record logic of the generated root and the checker can be exercised on
//! a CPU. "Dispatch" and "readback" here are CPU computations with copies of the CPU stages. `P3_DOUBLE=lost`
//! makes the device count as lost. Post-review addition (exploratory, outside PREREG): `P3_DOUBLE=fail_after_dispatch`
//! reports a device error after `Dispatched` (no readback).
include!("cpu_stages.rs");
use @@PATH@@::{self as path, Event, HostReason, Sink};

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum GpuError {
    NoAdapter(String),
    RequestDevice(String),
    TooLarge { len: usize, max: usize },
    UnknownStage(String),
    Device(String),
    DeviceLost,
    Map(String),
}

pub struct Gpu {
    lost: bool,
    fail_after_dispatch: bool,
    pub adapter_info: String,
}

/// Which realisation produced a result (X1's label; the claim the checker tests).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Ran {
    Gpu,
    CpuNoDevice,
    CpuAfterGpuError(GpuError),
}

const STAGE_NAMES: &[&str] = &["stage_kernel", "stage_pre"];

impl Gpu {
    pub fn new() -> Result<Gpu, GpuError> {
        let lost = std::env::var("P3_DOUBLE").map(|v| v == "lost").unwrap_or(false);
        let fail_after_dispatch = std::env::var("P3_DOUBLE").map(|v| v == "fail_after_dispatch").unwrap_or(false);
        Ok(Gpu { lost, fail_after_dispatch, adapter_info: format!("TEST DOUBLE (not a GPU; device lost: {lost}; fail after dispatch: {fail_after_dispatch})") })
    }

    pub fn max_len(&self) -> usize {
        1 << 22
    }

    pub fn run_segment(&self, input: &[u32], stages: &[(&str, [u32; 4])]) -> Result<Vec<u32>, GpuError> {
        self.run_segment_traced(input, stages, &mut ())
    }

    pub fn run_segment_traced<S: Sink>(
        &self,
        input: &[u32],
        stages: &[(&str, [u32; 4])],
        sink: &mut S,
    ) -> Result<Vec<u32>, GpuError> {
        if self.lost {
            sink.event(Event::HostReturn(HostReason::DeviceLost));
            return Err(GpuError::DeviceLost);
        }
        if input.is_empty() {
            // zero-size storage bindings are invalid; the model's answer for [] needs no device
            sink.event(Event::HostReturn(HostReason::EmptyInput));
            return Ok(Vec::new());
        }
        if input.len() > self.max_len() {
            sink.event(Event::HostReturn(HostReason::TooLarge));
            return Err(GpuError::TooLarge { len: input.len(), max: self.max_len() });
        }
        for (name, _) in stages {
            if !STAGE_NAMES.contains(name) {
                sink.event(Event::HostReturn(HostReason::UnknownStage));
                return Err(GpuError::UnknownStage(name.to_string()));
            }
        }
        let mut v = input.to_vec();
        for (name, p) in stages {
            v = if *name == "stage_kernel" { v.iter().map(|&x| kernel(x, p[0])).collect() } else { v.iter().map(|&x| pre(x)).collect() };
        }
        sink.event(Event::Dispatched { stages: stages.len() as u32, len: input.len() as u64 });
        if self.fail_after_dispatch {
            sink.event(Event::DeviceError);
            return Err(GpuError::Device("TEST DOUBLE: injected failure after dispatch".into()));
        }
        let out = v;
        if S::ON {
            sink.event(Event::ReadBack { len: out.len() as u64, digest: path::digest(&out) });
        }
        Ok(out)
    }
}
