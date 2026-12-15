// Runs the WGSL functions fir_floor and fir_nearest emitted by experiments/fixed-point (a 5-tap
// linear filter in fixed point with 13 fractional bits, written with u32 products, sums, shifts
// and bit operations) as one wgpu compute shader on the Vulkan backend, and compares every output
// word with the emitted Rust functions on the CPU, bitwise. fir_f32, the binary32 baseline in the
// same module, is not run: no value of it is claimed for WGSL.
//
// Usage: fixed_point WGSL_FILE VECTORS_FILE [RANDOM_COUNT]
//
// WGSL_FILE is the emitted WESL (plain WGSL), and VECTORS_FILE the output of `generate vectors`;
// only the five inputs of its `k` lines are used. Each item is five words, the i32 bits of the
// inputs; the entry writes the two result words. Two input sets:
//
// * vectors: the inputs of the `k` lines of VECTORS_FILE;
// * random: RANDOM_COUNT items (default 4194304) from a splitmix64 sequence with a fixed seed,
//   each input in [-32768, 32768] (the domain of the Lean theorems), one in four with x2 chosen
//   so that the sum of products is a tie of the rounding (S = 4096 modulo 8192).
//
// For each set it prints the number of items, the number of GPU output words that differ from
// the CPU, and FNV-1a 64 hashes of the input, CPU output and GPU output words, then the first
// five mismatched words. Exit code 0 if every word matched, 1 if one did not, 2 on a usage or
// setup error.
// fir_f32 is compiled in but not run.
#[path = "../../../../experiments/fixed-point/out/fixed_point.rs"]
#[allow(dead_code)]
mod generated;

use std::process::exit;

use generated::*;
use wgpu::util::DeviceExt;

const IN: usize = 5;
const OUT: usize = 2;
const WORKGROUP: u32 = 64;
const MAX_GROUPS_X: u32 = 1024;
const CHUNK: usize = 1 << 20;

fn fail(msg: String) -> ! {
    eprintln!("{msg}");
    exit(2);
}

fn fnv1a(words: &[u32]) -> u64 {
    let mut h = 0xcbf2_9ce4_8422_2325u64;
    for w in words {
        for b in w.to_le_bytes() {
            h = (h ^ b as u64).wrapping_mul(0x0000_0100_0000_01b3);
        }
    }
    h
}

/// The two result words on the five inputs, in the order of the entry.
fn cpu_words(x: &[u32]) -> [u32; OUT] {
    [fir_floor(x[0], x[1], x[2], x[3], x[4]), fir_nearest(x[0], x[1], x[2], x[3], x[4])]
}

fn splitmix64(s: &mut u64) -> u64 {
    *s = s.wrapping_add(0x9e37_79b9_7f4a_7c15);
    let mut z = *s;
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}

/// An integer in [-32768, 32768] from a word.
fn in_domain(r: u64) -> i64 {
    (r % 65537) as i64 - 32768
}

/// `count` items from splitmix64 started at `seed`, one in four with x2 chosen so that the sum of
/// products is a tie of the rounding (3979 * 35 = 1 modulo 8192).
fn random_inputs(seed: u64, count: usize) -> Vec<u32> {
    let mut s = seed;
    let mut v = Vec::with_capacity(count * IN);
    for i in 0..count {
        let mut x = [0i64; IN];
        for xi in x.iter_mut() {
            *xi = in_domain(splitmix64(&mut s));
        }
        if i % 4 == 0 {
            let rest = -702 * x[0] + 2809 * x[1] + 2809 * x[3] - 702 * x[4];
            x[2] = (4096 - rest).rem_euclid(8192) * 35 % 8192 + 8192 * ((splitmix64(&mut s) % 8) as i64 - 4);
        }
        v.extend(x.iter().map(|&xi| xi as i32 as u32));
    }
    v
}

/// The compute entry: reads the five inputs of item `i` and writes the two result words.
const ENTRY: &str = "
@group(0) @binding(0) var<storage, read> input: array<u32>;
@group(0) @binding(1) var<storage, read_write> output: array<u32>;

@compute @workgroup_size(64)
fn main(@builtin(global_invocation_id) gid: vec3<u32>, @builtin(num_workgroups) groups: vec3<u32>) {
    let i = gid.y * groups.x * 64u + gid.x;
    if i < arrayLength(&input) / 5u {
        let b = 5u * i;
        let o = 2u * i;
        output[o] = fir_floor(input[b], input[b + 1u], input[b + 2u], input[b + 3u], input[b + 4u]);
        output[o + 1u] = fir_nearest(input[b], input[b + 1u], input[b + 2u], input[b + 3u], input[b + 4u]);
    }
}
";

/// Runs the pipeline on `input` (five words per input) and returns two words per input.
fn run_gpu(device: &wgpu::Device, queue: &wgpu::Queue, pipeline: &wgpu::ComputePipeline, input: &[u32]) -> Vec<u32> {
    let bytes: Vec<u8> = input.iter().flat_map(|w| w.to_le_bytes()).collect();
    let input_buf = device.create_buffer_init(&wgpu::util::BufferInitDescriptor {
        label: None,
        contents: &bytes,
        usage: wgpu::BufferUsages::STORAGE,
    });
    let items = input.len() / IN;
    let size = (items * OUT * 4) as u64;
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

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() != 3 && args.len() != 4 {
        fail("usage: fixed_point WGSL_FILE VECTORS_FILE [RANDOM_COUNT]".to_string());
    }
    let function = std::fs::read_to_string(&args[1]).unwrap_or_else(|e| fail(format!("{}: {e}", args[1])));
    let vectors = std::fs::read_to_string(&args[2]).unwrap_or_else(|e| fail(format!("{}: {e}", args[2])));
    let count: usize = match args.get(3) {
        Some(c) => c.parse().unwrap_or_else(|_| fail(format!("not a count: {c}"))),
        None => 1 << 22,
    };
    let mut vector_input = Vec::new();
    for line in vectors.lines() {
        let Some(rest) = line.strip_prefix("k ") else { continue };
        let fields: Vec<&str> = rest.split(' ').collect();
        if fields.len() != IN + 2 {
            fail(format!("expected seven fields: {line}"));
        }
        for f in &fields[..IN] {
            let v: i32 = f.parse().unwrap_or_else(|_| fail(format!("not an i32: {f}")));
            vector_input.push(v as u32);
        }
    }
    if vector_input.is_empty() {
        fail(format!("no k vectors in {}", args[2]));
    }
    let random = random_inputs(0x4649_5845_4450_4750, count);
    let sets = [("vectors", vector_input), ("random", random)];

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
        source: wgpu::ShaderSource::Wgsl(format!("{function}\n{ENTRY}").into()),
    });
    let pipe = device.create_compute_pipeline(&wgpu::ComputePipelineDescriptor {
        label: None,
        layout: None,
        module: &module,
        entry_point: Some("main"),
        compilation_options: Default::default(),
        cache: None,
    });

    let mut failed = false;
    for (set, input) in &sets {
        // In chunks of CHUNK items, so that each output buffer stays below the limits of a
        // buffer and of a storage binding.
        let gpu: Vec<u32> = input.chunks(CHUNK * IN).flat_map(|c| run_gpu(&device, &queue, &pipe, c)).collect();
        let mut cpu = Vec::with_capacity(input.len() / IN * OUT);
        for p in input.chunks_exact(IN) {
            cpu.extend_from_slice(&cpu_words(p));
        }
        let mismatched: Vec<usize> = (0..cpu.len()).filter(|&k| gpu[k] != cpu[k]).collect();
        println!(
            "fixed_point {set}: {} inputs, {} mismatched words, input fnv1a64 {:016x}, cpu output fnv1a64 {:016x}, gpu output fnv1a64 {:016x}",
            input.len() / IN,
            mismatched.len(),
            fnv1a(input),
            fnv1a(&cpu),
            fnv1a(&gpu)
        );
        for &k in mismatched.iter().take(5) {
            let item = k / OUT;
            println!(
                "  input {}, word {}: {:?}, gpu {:#x}, cpu {:#x}",
                item,
                k % OUT,
                &input[item * IN..item * IN + IN],
                gpu[k],
                cpu[k]
            );
        }
        failed |= !mismatched.is_empty();
    }
    if failed {
        println!("FAILED: some GPU words differ from the CPU");
        exit(1);
    }
    println!("all GPU words equal to the CPU");
}
