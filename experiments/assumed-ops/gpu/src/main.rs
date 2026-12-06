// Runs WGSL's exp through the function exp_native emitted by experiments/assumed-ops (`lake exe
// generate wesl`, which also holds beer_lambert) as a wgpu compute shader on the Vulkan backend,
// and checks each result against WGSL's stated accuracy of exp, 3 + 2|x| ULP of e^x (WGSL
// § 15.7.4.1; claim wgsl_exp_within_bound), with the f64 reference and the margin of
// ../exp_check.rs.
//
// Usage: assumed-ops-gpu WGSL_FILE OUTSIDE_FILE [STRIDE [COUNT]]
//
// The inputs are every STRIDE-th magnitude of the domain |x| <= 87 with both signs (STRIDE
// defaults to 32: about 69.9 million inputs), then COUNT pseudo-random inputs of the domain
// (SplitMix64; COUNT defaults to 16777216). Prints the adapter, then one line per set
// (exp_check::Tally::line), and writes every input found outside the bound to OUTSIDE_FILE (lines
// "x z", decimal bit patterns, for check_reference.py outside-wgsl). Exit code 0 if no result is outside the bound, 1 if one is, 2 on a
// usage or setup error.
#[path = "../../exp_check.rs"]
mod exp_check;

use exp_check::{domain_value, splitmix64, strided, Tally, WGSL};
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
        output[i] = bitcast<u32>(exp_native(bitcast<f32>(input[i])));
    }
}
";

fn fail(msg: String) -> ! {
    eprintln!("{msg}");
    exit(2);
}

/// Runs the pipeline on `input` (one word per input) and returns one output word per input.
fn run_gpu(device: &wgpu::Device, queue: &wgpu::Queue, pipeline: &wgpu::ComputePipeline, input: &[u32]) -> Vec<u32> {
    let items = input.len();
    let bytes: Vec<u8> = input.iter().flat_map(|w| w.to_le_bytes()).collect();
    let input_buf = device.create_buffer_init(&wgpu::util::BufferInitDescriptor {
        label: None,
        contents: &bytes,
        usage: wgpu::BufferUsages::STORAGE,
    });
    let size = (items * 4) as u64;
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
    let groups = (items as u32).div_ceil(WORKGROUP);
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

/// The tally of `input` against WGSL's bound, and the inputs outside it with their results.
fn check(
    device: &wgpu::Device,
    queue: &wgpu::Queue,
    pipeline: &wgpu::ComputePipeline,
    input: &[u32],
    outside: &mut Vec<(u32, u32)>,
) -> Tally {
    let mut t = Tally::default();
    for chunk in input.chunks(CHUNK) {
        let out = run_gpu(device, queue, pipeline, chunk);
        for (x, z) in chunk.iter().zip(out) {
            let before = t.violations;
            t.add(*x, z, WGSL);
            if t.violations > before {
                outside.push((*x, z));
            }
        }
    }
    t
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if !(3..=5).contains(&args.len()) {
        fail("usage: assumed-ops-gpu WGSL_FILE OUTSIDE_FILE [STRIDE [COUNT]]".to_string());
    }
    let stride: u32 = args.get(3).map_or(32, |s| s.parse().unwrap_or_else(|_| fail(format!("not a stride: {s}"))));
    let count: u64 = args.get(4).map_or(1 << 24, |s| s.parse().unwrap_or_else(|_| fail(format!("not a count: {s}"))));
    if stride == 0 {
        fail("the stride is 0".to_string());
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

    let grid: Vec<u32> = strided(stride).collect();
    let mut outside = Vec::new();
    let g = check(&device, &queue, &pipeline, &grid, &mut outside);
    println!("{}", g.line("strided"));
    let mut seed = 0u64;
    let random: Vec<u32> = (0..count).map(|_| domain_value(splitmix64(&mut seed))).collect();
    let r = check(&device, &queue, &pipeline, &random, &mut outside);
    println!("{}", r.line("random"));
    for (x, z) in g.first_violations.iter().chain(&r.first_violations) {
        println!("  outside: x {x:08x}, z {z:08x}, reference {:e}", (f32::from_bits(*x) as f64).exp());
    }
    let text: String = outside.iter().map(|(x, z)| format!("{x} {z}\n")).collect();
    std::fs::write(&args[2], text).unwrap_or_else(|e| fail(format!("{}: {e}", args[2])));
    if g.violations + r.violations > 0 {
        println!("FAILED: some results are outside 3 + 2|x| ULP");
        exit(1);
    }
    println!("all results within 3 + 2|x| ULP");
}
