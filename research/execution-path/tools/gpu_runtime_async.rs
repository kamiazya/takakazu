//! Host side of the GPU stages (research-only; async version of X1's fixed runtime text). This text is fixed
//! (hand-written once, carried by the generator); only `kernel.wgsl` and the stage names passed to
//! `run_segment` come from the model and the compute-site mapping. A segment is a run of consecutive GPU stages:
//! one upload, one dispatch per stage on two ping-pong storage buffers, one readback.
//!
//! Async without an executor dependency: waiting for the readback polls the device without blocking and wakes
//! itself, so the caller's executor drives completion (it spins while the device works; a prototype limit).
//!
//! P3: `run_segment_traced` emits execution-path events into a caller-owned sink (`@@PATH@@`); `run_segment`
//! is the same call with the no-op sink `()`.

use std::future::poll_fn;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex};
use std::task::Poll;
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

/// A device with the compiled stages of `kernel.wgsl`. Owned by the caller; nothing global.
pub struct Gpu {
    device: wgpu::Device,
    queue: wgpu::Queue,
    pipelines: Vec<(String, wgpu::ComputePipeline)>,
    lost: Arc<AtomicBool>,
    pub adapter_info: String,
}

type MapSlot = Arc<Mutex<Option<Result<(), wgpu::BufferAsyncError>>>>;

impl Gpu {
    /// Requests a Vulkan adapter and device and compiles every `stage_*` entry point.
    pub async fn new() -> Result<Gpu, GpuError> {
        let instance = wgpu::Instance::new(wgpu::InstanceDescriptor {
            backends: wgpu::Backends::VULKAN,
            ..wgpu::InstanceDescriptor::new_without_display_handle()
        });
        let adapter = instance
            .request_adapter(&Default::default())
            .await
            .map_err(|e| GpuError::NoAdapter(e.to_string()))?;
        let i = adapter.get_info();
        let adapter_info = format!(
            "name {:?}, device type {:?}, driver {:?}, driver info {:?}, backend {:?}",
            i.name, i.device_type, i.driver, i.driver_info, i.backend
        );
        let (device, queue) = adapter
            .request_device(&Default::default())
            .await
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
        if let Some(e) = scope.pop().await {
            return Err(GpuError::Device(e.to_string()));
        }
        Ok(Gpu { device, queue, pipelines, lost, adapter_info })
    }

    /// Largest input this device accepts in one segment.
    pub fn max_len(&self) -> usize {
        let l = self.device.limits();
        let by_dispatch = l.max_compute_workgroups_per_dimension as usize * WORKGROUP as usize;
        let by_binding = l.max_storage_buffer_binding_size as usize / 4;
        by_dispatch.min(by_binding)
    }

    /// Runs the stages in order on the device. `params` fills `vec4<u32> params` of each stage.
    pub async fn run_segment(&self, input: &[u32], stages: &[(&str, [u32; 4])]) -> Result<Vec<u32>, GpuError> {
        self.run_segment_traced(input, stages, &mut ()).await
    }

    /// `run_segment` that also reports the path it took to `sink` (host return, dispatch, readback, error).
    pub async fn run_segment_traced<S: Sink>(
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
            keep.push((pbuf, bind));
        }
        encoder.copy_buffer_to_buffer(&bufs[stages.len() % 2], 0, &read, 0, size);
        self.queue.submit([encoder.finish()]);
        sink.event(Event::Dispatched { stages: stages.len() as u32, len: input.len() as u64 });
        let slice = read.slice(..);
        let slot: MapSlot = Arc::new(Mutex::new(None));
        let tx = slot.clone();
        slice.map_async(wgpu::MapMode::Read, move |r| {
            if let Ok(mut g) = tx.lock() {
                *g = Some(r);
            }
        });
        let waited = poll_fn(|cx| {
            if let Err(e) = self.device.poll(wgpu::PollType::Poll) {
                return Poll::Ready(Err(GpuError::Device(e.to_string())));
            }
            match slot.lock().map(|mut g| g.take()) {
                Ok(Some(Ok(()))) => Poll::Ready(Ok(())),
                Ok(Some(Err(e))) => Poll::Ready(Err(GpuError::Map(e.to_string()))),
                Ok(None) => {
                    cx.waker().wake_by_ref();
                    Poll::Pending
                }
                Err(e) => Poll::Ready(Err(GpuError::Map(e.to_string()))),
            }
        })
        .await;
        let checked = match waited {
            Err(e) => Err(e),
            Ok(()) => match scope.pop().await {
                Some(e) => Err(GpuError::Device(e.to_string())),
                None if self.lost.load(Ordering::SeqCst) => Err(GpuError::DeviceLost),
                None => slice.get_mapped_range().map_err(|e| GpuError::Map(e.to_string())).map(|view| {
                    view.chunks_exact(4).map(|c| u32::from_le_bytes([c[0], c[1], c[2], c[3]])).collect::<Vec<u32>>()
                }),
            },
        };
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
        drop(keep);
        Ok(out)
    }
}
