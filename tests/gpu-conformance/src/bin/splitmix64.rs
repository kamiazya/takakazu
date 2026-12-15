// Runs the WGSL function splitmix64_next emitted by experiments/splitmix64 as a wgpu compute
// shader on the Vulkan backend, and compares every output word with the emitted Rust function
// on the CPU. The step is u32 integer arithmetic (each 64-bit value is two u32 words), so the
// comparison is bitwise. It also compares the emitted Rust function with `native_next`, a native
// u64 implementation of next() of the reference C code (https://prng.di.unimi.it/splitmix.c).
//
// Usage: splitmix64 WGSL_FILE VECTORS_FILE [RANDOM_COUNT]
//
// WGSL_FILE is the emitted WESL (plain WGSL), and VECTORS_FILE the output of `generate vectors`
// (lines "s_hi s_lo x_hi x_lo z_hi z_lo"; only the two input words are used). Two input sets of
// states, two words each:
//
// * vectors: the states of VECTORS_FILE;
// * random: RANDOM_COUNT states (default 4194304) of words from a splitmix64 sequence with a
//   fixed seed, computed natively in u64 by this program.
//
// For each set it prints the number of states, the number of GPU output words that differ from
// the CPU, the number of CPU output words that differ from the native implementation, and FNV-1a
// 64 hashes of the input, CPU output and GPU output words, then the first five mismatched words.
// Exit code 0 if every word matched, 1 if one did not, 2 on a usage or setup error.
#[path = "../../../../experiments/splitmix64/out/splitmix64.rs"]
mod generated;

use std::process::exit;

use wgpu::util::DeviceExt;

const OUT: usize = 4;
const WORKGROUP: u32 = 64;
const MAX_GROUPS_X: u32 = 1024;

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

/// next() of the reference C code, on u64: the next state and the output.
fn native_next(x: u64) -> (u64, u64) {
    let x = x.wrapping_add(0x9e37_79b9_7f4a_7c15);
    let mut z = x;
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    (x, z ^ (z >> 31))
}

/// `count` words from splitmix64 started at `seed`.
fn random_words(seed: u64, count: usize) -> Vec<u32> {
    let mut s = seed;
    let mut v = Vec::with_capacity(count);
    while v.len() < count {
        let (next, z) = native_next(s);
        s = next;
        v.push(z as u32);
        if v.len() < count {
            v.push((z >> 32) as u32);
        }
    }
    v
}

/// The compute entry: reads the two words of state `i` from `input` and writes the four words
/// of splitmix64_next to `output`.
const ENTRY: &str = "
@group(0) @binding(0) var<storage, read> input: array<u32>;
@group(0) @binding(1) var<storage, read_write> output: array<u32>;

@compute @workgroup_size(64)
fn main(@builtin(global_invocation_id) gid: vec3<u32>, @builtin(num_workgroups) groups: vec3<u32>) {
    let i = gid.y * groups.x * 64u + gid.x;
    if i < arrayLength(&input) / 2u {
        let r = splitmix64_next(input[2u * i], input[2u * i + 1u]);
        output[4u * i] = r[0];
        output[4u * i + 1u] = r[1];
        output[4u * i + 2u] = r[2];
        output[4u * i + 3u] = r[3];
    }
}
";

/// Runs the pipeline on `input` (two words per state) and returns four words per state.
fn run_gpu(device: &wgpu::Device, queue: &wgpu::Queue, pipeline: &wgpu::ComputePipeline, input: &[u32]) -> Vec<u32> {
    let bytes: Vec<u8> = input.iter().flat_map(|w| w.to_le_bytes()).collect();
    let input_buf = device.create_buffer_init(&wgpu::util::BufferInitDescriptor {
        label: None,
        contents: &bytes,
        usage: wgpu::BufferUsages::STORAGE,
    });
    let states = input.len() / 2;
    let size = (states * OUT * 4) as u64;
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
    let groups = (states as u32).div_ceil(WORKGROUP);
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
        fail("usage: splitmix64 WGSL_FILE VECTORS_FILE [RANDOM_COUNT]".to_string());
    }
    let function = std::fs::read_to_string(&args[1]).unwrap_or_else(|e| fail(format!("{}: {e}", args[1])));
    let vectors = std::fs::read_to_string(&args[2]).unwrap_or_else(|e| fail(format!("{}: {e}", args[2])));
    let count: usize = match args.get(3) {
        Some(c) => c.parse().unwrap_or_else(|_| fail(format!("not a count: {c}"))),
        None => 1 << 22,
    };
    let mut vector_input = Vec::new();
    for line in vectors.lines() {
        let words: Vec<u32> = line.split(' ').map(|f| f.parse().unwrap_or_else(|_| fail(format!("not a u32: {f}")))).collect();
        if words.len() != 6 {
            fail(format!("expected 6 fields: {line}"));
        }
        vector_input.extend_from_slice(&words[..2]);
    }
    let random = random_words(0x534d_3634, count * 2);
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
        let gpu = run_gpu(&device, &queue, &pipe, input);
        let mut cpu = Vec::with_capacity(input.len() * 2);
        let mut native_mismatched = 0usize;
        for s in input.chunks_exact(2) {
            let w = generated::splitmix64_next(s[0], s[1]);
            let (x, z) = native_next(((s[0] as u64) << 32) | s[1] as u64);
            let n = [(x >> 32) as u32, x as u32, (z >> 32) as u32, z as u32];
            native_mismatched += (0..OUT).filter(|&k| w[k] != n[k]).count();
            cpu.extend_from_slice(&w);
        }
        let mismatched: Vec<usize> = (0..cpu.len()).filter(|&k| gpu[k] != cpu[k]).collect();
        println!(
            "splitmix64 {set}: {} states, {} mismatched words, {native_mismatched} native mismatched words, input fnv1a64 {:016x}, cpu output fnv1a64 {:016x}, gpu output fnv1a64 {:016x}",
            input.len() / 2,
            mismatched.len(),
            fnv1a(input),
            fnv1a(&cpu),
            fnv1a(&gpu)
        );
        for &k in mismatched.iter().take(5) {
            println!(
                "  state {}, word {}: input {:?}, gpu {:#010x}, cpu {:#010x}",
                k / OUT,
                k % OUT,
                &input[k / OUT * 2..k / OUT * 2 + 2],
                gpu[k],
                cpu[k]
            );
        }
        failed |= !mismatched.is_empty() || native_mismatched != 0;
    }
    if failed {
        println!("FAILED: some GPU words differ from the CPU, or CPU words from the native implementation");
        exit(1);
    }
    println!("all GPU words equal to the CPU, and all CPU words to the native implementation");
}
