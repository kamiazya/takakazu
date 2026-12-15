// Runs the WGSL rayleigh function emitted by experiments/derive-rayleigh as a wgpu compute
// shader on the Vulkan backend, on every f32 input from 1 to 10^6 (nm), and compares each
// result with the emitted Rust rayleigh function on the CPU (claims cpu_gpu_agreement_rust and
// cpu_gpu_agreement_wesl of derive-rayleigh) and with the formula k / (x / 1000)^4 in f64.
//
// Usage: rayleigh WGSL_FILE
//
// WGSL_FILE is `lake exe generate wesl` of derive-rayleigh (out/rayleigh.wesl); the Rust
// function is compiled in from out/rayleigh.rs of that experiment, so both must have been
// generated first (run-rayleigh.sh checks this). The WGSL is wrapped in a compute entry that
// maps each input word, read as f32, to the output word of its result.
//
// For every input the GPU result must be finite and within 43·u (u = 2^-24) relative of the
// CPU result: the tolerance of DeriveRayleigh.sky_cpu_gpu. Prints the adapter, the number of
// inputs, the number outside the tolerance, the number of results equal to the CPU's under the
// equality of scripts/f32_results.rs (the same bits on results that are not NaN, the sign of
// zero included; a NaN for a NaN whatever its bits), the largest relative difference to the CPU
// and the largest relative error against the f64 formula, both in units of u, and FNV-1a 64
// hashes of the GPU and CPU outputs, then the counts of that equality (`rayleigh f32 results: C
// results compared, N both NaN (D of them with different bits), M mismatched`). Exit code 0 if
// every result is within the tolerance, 1 if one is not, 2 on a usage or setup error.
#[path = "../../../../experiments/derive-rayleigh/out/rayleigh.rs"]
mod rayleigh;
#[path = "../../../../scripts/f32_results.rs"]
mod f32_results;
use f32_results::Agreement;

use std::process::exit;

use wgpu::util::DeviceExt;

const WORKGROUP: u32 = 64;
const MAX_GROUPS_X: u32 = 1024;
const CHUNK: usize = 1 << 22;

const ENTRY: &str = "
@group(0) @binding(0) var<storage, read> input: array<u32>;
@group(0) @binding(1) var<storage, read_write> output: array<u32>;

@compute @workgroup_size(64)
fn main(@builtin(global_invocation_id) gid: vec3<u32>, @builtin(num_workgroups) groups: vec3<u32>) {
    let i = gid.y * groups.x * 64u + gid.x;
    if i < arrayLength(&output) {
        output[i] = bitcast<u32>(rayleigh(bitcast<f32>(input[i])));
    }
}
";

fn fail(msg: String) -> ! {
    eprintln!("{msg}");
    exit(2);
}

fn fnv1a(h: u64, words: &[u32]) -> u64 {
    let mut h = h;
    for w in words {
        for b in w.to_le_bytes() {
            h = (h ^ b as u64).wrapping_mul(0x0000_0100_0000_01b3);
        }
    }
    h
}

/// Runs the pipeline on `input` and returns one output word per input word.
fn run_gpu(device: &wgpu::Device, queue: &wgpu::Queue, pipeline: &wgpu::ComputePipeline, input: &[u32]) -> Vec<u32> {
    let bytes: Vec<u8> = input.iter().flat_map(|w| w.to_le_bytes()).collect();
    let input_buf = device.create_buffer_init(&wgpu::util::BufferInitDescriptor {
        label: None,
        contents: &bytes,
        usage: wgpu::BufferUsages::STORAGE,
    });
    let size = (input.len() * 4) as u64;
    let output_buf = device.create_buffer(&wgpu::BufferDescriptor {
        label: None,
        size,
        usage: wgpu::BufferUsages::STORAGE | wgpu::BufferUsages::COPY_SRC,
        mapped_at_creation: false,
    });
    let read_buf = device.create_buffer(&wgpu::BufferDescriptor {
        label: None,
        size,
        usage: wgpu::BufferUsages::MAP_READ | wgpu::BufferUsages::COPY_DST,
        mapped_at_creation: false,
    });
    let bind = device.create_bind_group(&wgpu::BindGroupDescriptor {
        label: None,
        layout: &pipeline.get_bind_group_layout(0),
        entries: &[
            wgpu::BindGroupEntry { binding: 0, resource: input_buf.as_entire_binding() },
            wgpu::BindGroupEntry { binding: 1, resource: output_buf.as_entire_binding() },
        ],
    });
    let groups = (input.len() as u32).div_ceil(WORKGROUP);
    let (gx, gy) = if groups <= MAX_GROUPS_X { (groups, 1) } else { (MAX_GROUPS_X, groups.div_ceil(MAX_GROUPS_X)) };
    let mut encoder = device.create_command_encoder(&Default::default());
    {
        let mut pass = encoder.begin_compute_pass(&Default::default());
        pass.set_pipeline(pipeline);
        pass.set_bind_group(0, &bind, &[]);
        pass.dispatch_workgroups(gx, gy, 1);
    }
    encoder.copy_buffer_to_buffer(&output_buf, 0, &read_buf, 0, size);
    queue.submit([encoder.finish()]);
    let slice = read_buf.slice(..);
    slice.map_async(wgpu::MapMode::Read, |r| r.expect("mapping the output buffer failed"));
    device
        .poll(wgpu::PollType::Wait { submission_index: None, timeout: None })
        .unwrap_or_else(|e| fail(format!("waiting for the GPU failed: {e}")));
    let out: Vec<u32> = slice
        .get_mapped_range()
        .unwrap_or_else(|e| fail(format!("cannot read the output buffer: {e}")))
        .chunks_exact(4)
        .map(|c| u32::from_le_bytes(c.try_into().unwrap()))
        .collect();
    read_buf.unmap();
    out
}

fn main() {
    if let Err(e) = f32_results::self_test() {
        fail(format!("scripts/f32_results.rs: {e}"));
    }
    let args: Vec<String> = std::env::args().collect();
    if args.len() != 2 {
        fail("usage: rayleigh WGSL_FILE".to_string());
    }
    let function = std::fs::read_to_string(&args[1]).unwrap_or_else(|e| fail(format!("{}: {e}", args[1])));
    let wgsl = format!("{function}\n{ENTRY}");

    let instance = wgpu::Instance::new(wgpu::InstanceDescriptor {
        backends: wgpu::Backends::VULKAN,
        ..wgpu::InstanceDescriptor::new_without_display_handle()
    });
    let adapter = pollster::block_on(instance.request_adapter(&Default::default()))
        .unwrap_or_else(|e| fail(format!("no Vulkan adapter: {e}")));
    let info = adapter.get_info();
    println!(
        "adapter: name {:?}, device type {:?}, driver {:?}, driver info {:?}, backend {:?}, vendor {:#x}, device {:#x}",
        info.name, info.device_type, info.driver, info.driver_info, info.backend, info.vendor, info.device
    );
    let (device, queue) = pollster::block_on(adapter.request_device(&Default::default()))
        .unwrap_or_else(|e| fail(format!("cannot create the device: {e}")));
    let module = device.create_shader_module(wgpu::ShaderModuleDescriptor {
        label: None,
        source: wgpu::ShaderSource::Wgsl(wgsl.into()),
    });
    let pipeline = device.create_compute_pipeline(&wgpu::ComputePipelineDescriptor {
        label: None,
        layout: None,
        module: &module,
        entry_point: Some("main"),
        compilation_options: Default::default(),
        cache: None,
    });

    let u = 2f64.powi(-24);
    let tolerance = 43.0 * u;
    let (lo, hi) = (1.0f32.to_bits(), 1.0e6f32.to_bits());
    let (mut count, mut over, mut identical) = (0u64, 0u64, 0u64);
    let mut agree = Agreement::default();
    let (mut max_diff, mut max_err) = (0f64, 0f64);
    let (mut h_gpu, mut h_cpu) = (0xcbf2_9ce4_8422_2325u64, 0xcbf2_9ce4_8422_2325u64);
    let mut start = lo;
    while start <= hi {
        let end = hi.min(start.saturating_add(CHUNK as u32 - 1));
        let input: Vec<u32> = (start..=end).collect();
        let gpu = run_gpu(&device, &queue, &pipeline, &input);
        let cpu: Vec<u32> = input.iter().map(|&b| rayleigh::rayleigh(f32::from_bits(b)).to_bits()).collect();
        h_gpu = fnv1a(h_gpu, &gpu);
        h_cpu = fnv1a(h_cpu, &cpu);
        for i in 0..input.len() {
            let (g, c) = (f32::from_bits(gpu[i]), f32::from_bits(cpu[i]));
            let diff = ((f64::from(g) - f64::from(c)) / f64::from(c)).abs();
            let lam = f64::from(f32::from_bits(input[i])) / 1000.0;
            let exact = 0.00124062f64 / (lam * lam * (lam * lam));
            let err = ((f64::from(g) - exact) / exact).abs();
            if !g.is_finite() || !(diff <= tolerance) {
                if over < 5 {
                    println!("  input {:08x}: gpu {:08x}, cpu {:08x}", input[i], gpu[i], cpu[i]);
                }
                over += 1;
            }
            identical += u64::from(agree.compare(gpu[i], cpu[i]));
            max_diff = max_diff.max(diff);
            max_err = max_err.max(err);
        }
        count += input.len() as u64;
        start = end.saturating_add(1);
        if end == hi {
            break;
        }
    }
    println!(
        "rayleigh: {count} inputs, {over} outside 43u, {identical} bit-identical, max |gpu - cpu| / |cpu| = {:.6} u, max |gpu - f64 formula| / formula = {:.6} u, gpu output fnv1a64 {h_gpu:016x}, cpu output fnv1a64 {h_cpu:016x}",
        max_diff / u,
        max_err / u
    );
    println!("{}", agree.line("rayleigh f32 results"));
    if over > 0 {
        println!("FAILED: some GPU results are outside the tolerance");
        exit(1);
    }
    println!("all GPU results within 43u of the CPU");
}
