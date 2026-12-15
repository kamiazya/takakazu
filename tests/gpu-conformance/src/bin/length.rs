// Runs the WGSL vector_length function emitted by experiments/vector-length as a wgpu compute
// shader on the Vulkan backend, and compares each result with the emitted Rust vector_length
// on the CPU (claims cpu_gpu_agreement_rust and cpu_gpu_agreement_wesl of vector-length), on two
// sets of input pairs: the pairs of `generate vectors` (VECTORS_FILE: lines "x y z", decimal bit
// patterns), and COUNT pseudo-random pairs (SplitMix64) of the domain 2^-62 <= |x|, |y| < 2^62.
//
// Usage: length WGSL_FILE VECTORS_FILE [COUNT]   (COUNT defaults to 16777216)
//
// The Rust function is compiled in from out/vector_length.rs of experiments/vector-length, so
// both must have been generated first (run-length.sh checks this). The WGSL is wrapped in a
// compute entry that maps each pair of input words, read as f32, to the output word of its
// result.
//
// On the domain, the GPU result must be finite and within 14·u (u = 2^-24) relative of the CPU
// result: the tolerance that the README of vector-length derives by hand from the accuracy
// table of WGSL (§ 15.7.4.1). Pairs of `generate vectors` outside the domain (zeros, special
// values, subnormal or overflowing squares) are counted but not held to the tolerance: WGSL
// pins down no result for them. For each set, prints the number of pairs, of pairs in the
// domain, of pairs outside the tolerance, of results equal to the CPU's under the equality of
// scripts/f32_results.rs (the same bits on results that are not NaN, the sign of zero included;
// a NaN for a NaN whatever its bits) and the largest relative difference to the CPU on the
// domain, in units of u, then the counts of that equality over all pairs of the set (`SET f32
// results: C results compared, N both NaN (D of them with different bits), M mismatched`). Exit
// code 0 if every result on the domain is within the tolerance, 1 if one is not, 2 on a usage or
// setup error.
#[path = "../../../../experiments/vector-length/out/vector_length.rs"]
mod vector_length;
#[path = "../../../../scripts/f32_results.rs"]
mod f32_results;
use f32_results::Agreement;

use std::process::exit;

use wgpu::util::DeviceExt;

const WORKGROUP: u32 = 64;
const MAX_GROUPS_X: u32 = 1024;
const CHUNK: usize = 1 << 22;
const TOLERANCE_U: f64 = 14.0;

const ENTRY: &str = "
@group(0) @binding(0) var<storage, read> input: array<u32>;
@group(0) @binding(1) var<storage, read_write> output: array<u32>;

@compute @workgroup_size(64)
fn main(@builtin(global_invocation_id) gid: vec3<u32>, @builtin(num_workgroups) groups: vec3<u32>) {
    let i = gid.y * groups.x * 64u + gid.x;
    if i < arrayLength(&output) {
        output[i] = bitcast<u32>(vector_length(bitcast<f32>(input[2u * i]), bitcast<f32>(input[2u * i + 1u])));
    }
}
";

fn fail(msg: String) -> ! {
    eprintln!("{msg}");
    exit(2);
}

/// Runs the pipeline on `input` (two words per pair) and returns one output word per pair.
fn run_gpu(device: &wgpu::Device, queue: &wgpu::Queue, pipeline: &wgpu::ComputePipeline, input: &[u32]) -> Vec<u32> {
    let pairs = input.len() / 2;
    let bytes: Vec<u8> = input.iter().flat_map(|w| w.to_le_bytes()).collect();
    let input_buf = device.create_buffer_init(&wgpu::util::BufferInitDescriptor {
        label: None,
        contents: &bytes,
        usage: wgpu::BufferUsages::STORAGE,
    });
    let size = (pairs * 4) as u64;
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
    let groups = (pairs as u32).div_ceil(WORKGROUP);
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

/// 2^-62 <= |x| < 2^62: a biased exponent from 65 to 188.
fn in_domain(x: u32) -> bool {
    let e = (x >> 23) & 0xff;
    (65..=188).contains(&e)
}

/// SplitMix64, to spread the pairs.
fn splitmix64(s: &mut u64) -> u64 {
    *s = s.wrapping_add(0x9e37_79b9_7f4a_7c15);
    let mut z = *s;
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}

/// A random sign and trailing significand, and a biased exponent from 65 to 188.
fn domain_value(r: u64) -> u32 {
    (((r >> 63) as u32) << 31) | ((65 + ((r >> 32) % 124) as u32) << 23) | (r as u32 & 0x007f_ffff)
}

#[derive(Default)]
struct Tally {
    pairs: u64,
    domain: u64,
    outside: u64,
    identical: u64,
    max_diff: f64,
    agree: Agreement,
}

/// Compares the GPU and the CPU on `input` (two words per pair), in chunks.
fn compare(device: &wgpu::Device, queue: &wgpu::Queue, pipeline: &wgpu::ComputePipeline, input: &[u32], t: &mut Tally) {
    let u = 2f64.powi(-24);
    for chunk in input.chunks(2 * CHUNK) {
        let gpu = run_gpu(device, queue, pipeline, chunk);
        for (i, &gw) in gpu.iter().enumerate() {
            let (x, y) = (chunk[2 * i], chunk[2 * i + 1]);
            let c = vector_length::vector_length(f32::from_bits(x), f32::from_bits(y));
            let g = f32::from_bits(gw);
            t.pairs += 1;
            t.identical += u64::from(t.agree.compare(gw, c.to_bits()));
            if in_domain(x) && in_domain(y) {
                t.domain += 1;
                let diff = ((f64::from(g) - f64::from(c)) / f64::from(c)).abs();
                if !g.is_finite() || !(diff <= TOLERANCE_U * u) {
                    if t.outside < 5 {
                        println!("  x {x:08x}, y {y:08x}: gpu {gw:08x}, cpu {:08x}", c.to_bits());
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
        fail("usage: length WGSL_FILE VECTORS_FILE [COUNT]".to_string());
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
        .flat_map(|line| {
            let w: Vec<u32> = line.split_whitespace().map(|s| s.parse().unwrap_or_else(|_| fail(format!("not a u32: {s}")))).collect();
            if w.len() != 3 {
                fail(format!("expected 3 fields: {line}"));
            }
            [w[0], w[1]]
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
        "vectors: {} pairs, {} in the domain, {} outside 14u, {} bit-identical, max |gpu - cpu| / |cpu| on the domain = {:.6} u",
        v.pairs, v.domain, v.outside, v.identical, v.max_diff
    );
    println!("{}", v.agree.line("vectors f32 results"));
    over += v.outside;

    let mut seed = 0u64;
    let random: Vec<u32> = (0..2 * count).map(|_| domain_value(splitmix64(&mut seed))).collect();
    let mut r = Tally::default();
    compare(&device, &queue, &pipeline, &random, &mut r);
    println!(
        "random: {} pairs, {} in the domain, {} outside 14u, {} bit-identical, max |gpu - cpu| / |cpu| on the domain = {:.6} u",
        r.pairs, r.domain, r.outside, r.identical, r.max_diff
    );
    println!("{}", r.agree.line("random f32 results"));
    over += r.outside;

    if over > 0 {
        println!("FAILED: some GPU results on the domain are outside the tolerance");
        exit(1);
    }
    println!("all GPU results on the domain within 14u of the CPU");
}
