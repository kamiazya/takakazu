//! Host side of the GPU stages (research-only). This text is fixed (hand-written once, carried by the
//! generator); only `kernel.wgsl` and the stage names passed to `run_segment` come from the model and the
//! execution plan. A segment is a run of consecutive GPU stages: one upload, one dispatch per stage on
//! two ping-pong storage buffers, one readback. Intermediate results stay on the device.
//!
//! P3: `run_segment_traced` emits execution-path events into a caller-owned sink (`@@PATH@@`); `run_segment`
//! is the same call with the no-op sink `()`.

use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::Arc;
use wgpu::util::DeviceExt;
use @@PATH@@::{self as path, Event, HostReason, Sink};

const WGSL: &str = include_str!("kernel.wgsl");
const WORKGROUP: u32 = 64;

/// Errors of the GPU realisation. They do not exist in the Lean model.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum GpuError {
    NoAdapter(String),
    RequestDevice(String),
    /// More elements than one dispatch row or one storage binding can hold.
    TooLarge { len: usize, max: usize },
    UnknownStage(String),
    /// Validation or out-of-memory error reported by the device for this call.
    Device(String),
    DeviceLost,
    Map(String),
}

/// Which realisation produced a result (plans with a CPU fallback only).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Ran {
    Gpu,
    CpuNoDevice,
    CpuAfterGpuError(GpuError),
}

pub struct Gpu {
    device: wgpu::Device,
    queue: wgpu::Queue,
    pipelines: Vec<(String, wgpu::ComputePipeline)>,
    lost: Arc<AtomicBool>,
    pub adapter_info: String,
    pub uploads: AtomicUsize,
    pub dispatches: AtomicUsize,
    pub readbacks: AtomicUsize,
}

impl Gpu {
    /// Blocks the calling thread (wgpu is asynchronous; this facade is a choice of the prototype).
    pub fn new() -> Result<Gpu, GpuError> {
        let instance = wgpu::Instance::new(wgpu::InstanceDescriptor {
            backends: wgpu::Backends::VULKAN,
            ..wgpu::InstanceDescriptor::new_without_display_handle()
        });
        let adapter = pollster::block_on(instance.request_adapter(&Default::default()))
            .map_err(|e| GpuError::NoAdapter(e.to_string()))?;
        let i = adapter.get_info();
        let adapter_info = format!(
            "name {:?}, device type {:?}, driver {:?}, driver info {:?}, backend {:?}",
            i.name, i.device_type, i.driver, i.driver_info, i.backend
        );
        let (device, queue) = pollster::block_on(adapter.request_device(&Default::default()))
            .map_err(|e| GpuError::RequestDevice(e.to_string()))?;
        let lost = Arc::new(AtomicBool::new(false));
        let flag = lost.clone();
        device.set_device_lost_callback(move |_reason, _msg| flag.store(true, Ordering::SeqCst));
        let scope = device.push_error_scope(wgpu::ErrorFilter::Validation);
        let module = device.create_shader_module(wgpu::ShaderModuleDescriptor {
            label: Some("kernel.wgsl"),
            source: wgpu::ShaderSource::Wgsl(WGSL.into()),
        });
        let mut pipelines = Vec::new();
        for line in WGSL.lines() {
            if let Some(rest) = line.strip_prefix("fn stage_") {
                let name = format!("stage_{}", rest.split('(').next().unwrap_or(""));
                let p = device.create_compute_pipeline(&wgpu::ComputePipelineDescriptor {
                    label: Some(&name),
                    layout: None,
                    module: &module,
                    entry_point: Some(&name),
                    compilation_options: Default::default(),
                    cache: None,
                });
                pipelines.push((name, p));
            }
        }
        if let Some(e) = pollster::block_on(scope.pop()) {
            return Err(GpuError::Device(e.to_string()));
        }
        Ok(Gpu {
            device,
            queue,
            pipelines,
            lost,
            adapter_info,
            uploads: AtomicUsize::new(0),
            dispatches: AtomicUsize::new(0),
            readbacks: AtomicUsize::new(0),
        })
    }

    /// Largest input this device accepts in one segment.
    pub fn max_len(&self) -> usize {
        let l = self.device.limits();
        let by_dispatch = l.max_compute_workgroups_per_dimension as usize * WORKGROUP as usize;
        let by_binding = l.max_storage_buffer_binding_size as usize / 4;
        by_dispatch.min(by_binding)
    }

    /// Runs the stages in order on the device. `params` fills `vec4<u32> params` of each stage.
    pub fn run_segment(&self, input: &[u32], stages: &[(&str, [u32; 4])]) -> Result<Vec<u32>, GpuError> {
        self.run_segment_traced(input, stages, &mut ())
    }

    /// `run_segment` that also reports the path it took to `sink` (host return, dispatch, readback, error).
    pub fn run_segment_traced<S: Sink>(
        &self,
        input: &[u32],
        stages: &[(&str, [u32; 4])],
        sink: &mut S,
    ) -> Result<Vec<u32>, GpuError> {
        if self.lost.load(Ordering::SeqCst) {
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
        let mut pipes = Vec::new();
        for (name, _) in stages {
            match self.pipelines.iter().find(|(n, _)| n == name) {
                Some((_, p)) => pipes.push(p),
                None => {
                    sink.event(Event::HostReturn(HostReason::UnknownStage));
                    return Err(GpuError::UnknownStage(name.to_string()));
                }
            }
        }
        let scope = self.device.push_error_scope(wgpu::ErrorFilter::Validation);
        let size = (input.len() * 4) as u64;
        let bytes: Vec<u8> = input.iter().flat_map(|x| x.to_le_bytes()).collect();
        let usage = wgpu::BufferUsages::STORAGE | wgpu::BufferUsages::COPY_SRC | wgpu::BufferUsages::COPY_DST;
        let bufs = [
            self.device.create_buffer_init(&wgpu::util::BufferInitDescriptor { label: Some("a"), contents: &bytes, usage }),
            self.device.create_buffer(&wgpu::BufferDescriptor { label: Some("b"), size, usage, mapped_at_creation: false }),
        ];
        self.uploads.fetch_add(1, Ordering::SeqCst);
        let read = self.device.create_buffer(&wgpu::BufferDescriptor {
            label: Some("read"),
            size,
            usage: wgpu::BufferUsages::MAP_READ | wgpu::BufferUsages::COPY_DST,
            mapped_at_creation: false,
        });
        let groups = (input.len() as u32).div_ceil(WORKGROUP);
        let mut encoder = self.device.create_command_encoder(&Default::default());
        let mut keep = Vec::new();
        for (k, ((_, params), pipe)) in stages.iter().zip(pipes).enumerate() {
            let pbytes: Vec<u8> = params.iter().flat_map(|x| x.to_le_bytes()).collect();
            let pbuf = self.device.create_buffer_init(&wgpu::util::BufferInitDescriptor {
                label: Some("params"),
                contents: &pbytes,
                usage: wgpu::BufferUsages::UNIFORM,
            });
            let (src, dst) = (&bufs[k % 2], &bufs[(k + 1) % 2]);
            let bind = self.device.create_bind_group(&wgpu::BindGroupDescriptor {
                label: None,
                layout: &pipe.get_bind_group_layout(0),
                entries: &[
                    wgpu::BindGroupEntry { binding: 0, resource: src.as_entire_binding() },
                    wgpu::BindGroupEntry { binding: 1, resource: dst.as_entire_binding() },
                    wgpu::BindGroupEntry { binding: 2, resource: pbuf.as_entire_binding() },
                ],
            });
            {
                let mut pass = encoder.begin_compute_pass(&Default::default());
                pass.set_pipeline(pipe);
                pass.set_bind_group(0, &bind, &[]);
                pass.dispatch_workgroups(groups, 1, 1);
            }
            self.dispatches.fetch_add(1, Ordering::SeqCst);
            keep.push((pbuf, bind));
        }
        encoder.copy_buffer_to_buffer(&bufs[stages.len() % 2], 0, &read, 0, size);
        self.queue.submit([encoder.finish()]);
        sink.event(Event::Dispatched { stages: stages.len() as u32, len: input.len() as u64 });
        let slice = read.slice(..);
        let (tx, rx) = std::sync::mpsc::channel();
        slice.map_async(wgpu::MapMode::Read, move |r| {
            let _ = tx.send(r);
        });
        let checked = (|| -> Result<Vec<u32>, GpuError> {
            self.device
                .poll(wgpu::PollType::Wait { submission_index: None, timeout: None })
                .map_err(|e| GpuError::Device(e.to_string()))?;
            if let Some(e) = pollster::block_on(scope.pop()) {
                return Err(GpuError::Device(e.to_string()));
            }
            if self.lost.load(Ordering::SeqCst) {
                return Err(GpuError::DeviceLost);
            }
            match rx.recv() {
                Ok(Ok(())) => {}
                Ok(Err(e)) => return Err(GpuError::Map(e.to_string())),
                Err(e) => return Err(GpuError::Map(e.to_string())),
            }
            let view = slice.get_mapped_range().map_err(|e| GpuError::Map(e.to_string()))?;
            Ok(view.chunks_exact(4).map(|c| u32::from_le_bytes([c[0], c[1], c[2], c[3]])).collect())
        })();
        let out = match checked {
            Ok(out) => out,
            Err(e) => {
                sink.event(Event::DeviceError);
                return Err(e);
            }
        };
        if S::ON {
            sink.event(Event::ReadBack { len: out.len() as u64, digest: path::digest(&out) });
        }
        read.unmap();
        self.readbacks.fetch_add(1, Ordering::SeqCst);
        Ok(out)
    }
}
