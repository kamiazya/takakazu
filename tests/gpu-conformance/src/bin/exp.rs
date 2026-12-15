// Runs the WGSL exp_f32 function emitted by experiments/exp-f32 as a wgpu compute shader on the
// Vulkan backend, and compares each result with the emitted Rust exp_f32 on the CPU (claims
// cpu_gpu_agreement_rust and cpu_gpu_agreement_wesl of exp-f32), on two sets of inputs: the
// inputs of `generate vectors` (VECTORS_FILE: lines "x z", decimal bit patterns, z a bit pattern
// or "none"), and COUNT pseudo-random inputs (SplitMix64) of the domain |x| <= 87.
//
// Usage: exp WGSL_FILE VECTORS_FILE [COUNT]   (COUNT defaults to 16777216)
//
// The Rust function is compiled in from out/exp_f32.rs of experiments/exp-f32, so both must
// have been generated first (run-exp.sh checks this). The WGSL is wrapped in a compute entry
// that maps each input word, read as f32, to the output word of its result.
//
// On the domain, the GPU result must be finite and within 17·u (u = 2^-24) relative of the CPU
// result: the tolerance that the README of exp-f32 derives by hand from the accuracy table of
// WGSL (§ 15.7.4.1). Inputs of `generate vectors` outside the domain are counted but not held to
// the tolerance: the function is not claimed to compute e^x there. For each set, prints the
// number of inputs, of inputs in the domain, of inputs outside the tolerance, of results equal
// to the CPU's under the equality of scripts/f32_results.rs (the same bits on results that are
// not NaN, the sign of zero included; a NaN for a NaN whatever its bits) and the largest relative
// difference to the CPU on the domain, in units of u, then the counts of that equality over all
// inputs of the set (`SET f32 results: C results compared, N both NaN (D of them with different
// bits), M mismatched`). Exit code 0 if every result on the domain is within the tolerance, 1 if
// one is not, 2 on a usage or setup error.
#[path = "../../../../experiments/exp-f32/out/exp_f32.rs"]
mod exp_f32;
#[path = "../../../../scripts/f32_results.rs"]
mod f32_results;
use f32_results::Agreement;

use std::process::exit;

use wgpu::util::DeviceExt;

const WORKGROUP: u32 = 64;
const MAX_GROUPS_X: u32 = 1024;
const CHUNK: usize = 1 << 22;
const TOLERANCE_U: f64 = 17.0;

const ENTRY: &str = "
@group(0) @binding(0) var<storage, read> input: array<u32>;
@group(0) @binding(1) var<storage, read_write> output: array<u32>;

@compute @workgroup_size(64)
fn main(@builtin(global_invocation_id) gid: vec3<u32>, @builtin(num_workgroups) groups: vec3<u32>) {
    let i = gid.y * groups.x * 64u + gid.x;
    if i < arrayLength(&output) {
        output[i] = bitcast<u32>(exp_f32(bitcast<f32>(input[i])));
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

/// |x| <= 87: a magnitude at most that of 87.0.
fn in_domain(x: u32) -> bool {
    x & 0x7fff_ffff <= 0x42ae_0000
}

/// SplitMix64, to spread the inputs.
fn splitmix64(s: &mut u64) -> u64 {
    *s = s.wrapping_add(0x9e37_79b9_7f4a_7c15);
    let mut z = *s;
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}

/// A random sign and a magnitude of at most 0x42ae0000 (87.0), as a bit pattern.
fn domain_value(r: u64) -> u32 {
    (((r >> 63) as u32) << 31) | ((r as u32) % 0x42ae_0001)
}

#[derive(Default)]
struct Tally {
    items: u64,
    domain: u64,
    outside: u64,
    identical: u64,
    max_diff: f64,
    agree: Agreement,
}

/// Compares the GPU and the CPU on `input` (one word per input), in chunks.
fn compare(device: &wgpu::Device, queue: &wgpu::Queue, pipeline: &wgpu::ComputePipeline, input: &[u32], t: &mut Tally) {
    let u = 2f64.powi(-24);
    for chunk in input.chunks(CHUNK) {
        let gpu = run_gpu(device, queue, pipeline, chunk);
        for (i, &gw) in gpu.iter().enumerate() {
            let x = chunk[i];
            let c = exp_f32::exp_f32(f32::from_bits(x));
            let g = f32::from_bits(gw);
            t.items += 1;
            t.identical += u64::from(t.agree.compare(gw, c.to_bits()));
            if in_domain(x) {
                t.domain += 1;
                let diff = ((f64::from(g) - f64::from(c)) / f64::from(c)).abs();
                if !g.is_finite() || !(diff <= TOLERANCE_U * u) {
                    if t.outside < 5 {
                        println!("  x {x:08x}: gpu {gw:08x}, cpu {:08x}", c.to_bits());
                    }
                    t.outside += 1;
                }
                if diff.is_finite() {
                    t.max_diff = t.max_diff.max(diff / u);
                }
            }
        }
    }
}

fn main() {
    if let Err(e) = f32_results::self_test() {
        fail(format!("scripts/f32_results.rs: {e}"));
    }
    let args: Vec<String> = std::env::args().collect();
    if args.len() != 3 && args.len() != 4 {
        fail("usage: exp WGSL_FILE VECTORS_FILE [COUNT]".to_string());
    }
    let count: u64 = match args.get(3) {
        Some(s) => s.parse().unwrap_or_else(|_| fail(format!("not a count: {s}"))),
        None => 1 << 24,
    };
    let function = std::fs::read_to_string(&args[1]).unwrap_or_else(|e| fail(format!("{}: {e}", args[1])));
    let wgsl = format!("{function}\n{ENTRY}");
    let vectors: Vec<u32> = std::fs::read_to_string(&args[2])
        .unwrap_or_else(|e| fail(format!("{}: {e}", args[2])))
        .lines()
        .map(|line| {
            let w: Vec<&str> = line.split_whitespace().collect();
            if w.len() != 2 {
                fail(format!("expected 2 fields: {line}"));
            }
            w[0].parse().unwrap_or_else(|_| fail(format!("not a u32: {}", w[0])))
        })
        .collect();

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

    let mut over = 0;
    let mut v = Tally::default();
    compare(&device, &queue, &pipeline, &vectors, &mut v);
    println!(
        "vectors: {} inputs, {} in the domain, {} outside 17u, {} bit-identical, max |gpu - cpu| / |cpu| on the domain = {:.6} u",
        v.items, v.domain, v.outside, v.identical, v.max_diff
    );
    println!("{}", v.agree.line("vectors f32 results"));
    over += v.outside;

    let mut seed = 0u64;
    let random: Vec<u32> = (0..count).map(|_| domain_value(splitmix64(&mut seed))).collect();
    let mut r = Tally::default();
    compare(&device, &queue, &pipeline, &random, &mut r);
    println!(
        "random: {} inputs, {} in the domain, {} outside 17u, {} bit-identical, max |gpu - cpu| / |cpu| on the domain = {:.6} u",
        r.items, r.domain, r.outside, r.identical, r.max_diff
    );
    println!("{}", r.agree.line("random f32 results"));
    over += r.outside;

    if over > 0 {
        println!("FAILED: some GPU results on the domain are outside the tolerance");
        exit(1);
    }
    println!("all GPU results on the domain within 17u of the CPU");
}
