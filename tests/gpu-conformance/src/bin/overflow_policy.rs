// Runs the WGSL functions emitted by experiments/overflow-policy (the wrapping, saturating,
// checked and widening policies of the u32 and i32 sum and of the conversions between u32 and
// i32, as branch-free u32 functions) as one wgpu compute shader on the Vulkan backend, and
// compares every output word with the emitted Rust functions on the CPU, bitwise. It also
// compares the Rust functions with the operations of the Rust standard library (saturating_add,
// checked_add, the u64 and i64 sums, i32::try_from, u32::try_from, u8::saturating_add).
//
// Usage: overflow_policy WGSL_FILE VECTORS_FILE [RANDOM_COUNT]
//
// WGSL_FILE is the emitted WESL (plain WGSL), and VECTORS_FILE the output of `generate vectors`
// (lines "name args... = results..."); only the argument pairs of its u32_wrapping_add lines are
// used, which are every argument pair of the vectors. Each item is a pair (a, b); the functions
// of one parameter take a. The entry writes the 19 result words of the 13 functions for each
// item. Two input sets:
//
// * vectors: the pairs of VECTORS_FILE;
// * random: RANDOM_COUNT pairs (default 4194304) from a splitmix64 sequence with a fixed seed,
//   one in four with the first word shifted right by its own low bits.
//
// For each set it prints the number of items, the number of GPU output words that differ from
// the CPU, the number of items on which the CPU functions differ from the standard library, and
// FNV-1a 64 hashes of the input, CPU output and GPU output words, then the first five
// mismatched words. Exit code 0 if every word matched, 1 if one did not, 2 on a usage or setup
// error.
#[path = "../../../../experiments/overflow-policy/out/overflow_policy.rs"]
mod generated;

use std::process::exit;

use generated::*;
use wgpu::util::DeviceExt;

const IN: usize = 2;
const OUT: usize = 19;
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

/// The 19 result words of the 13 functions on (a, b), in the order of the entry.
fn cpu_words(a: u32, b: u32) -> [u32; OUT] {
    let [c0, c1] = u32_checked_add(a, b);
    let [w0, w1] = u32_widening_add(a, b);
    let [d0, d1] = i32_checked_add(a, b);
    let [v0, v1] = i32_widening_add(a, b);
    let [s0, s1] = sign_cast_checked(a);
    let [e0, e1] = byte_checked_add(a, b);
    [
        u32_wrapping_add(a, b), u32_saturating_add(a, b), i32_saturating_add(a, b),
        u32_to_i32_saturating(a), i32_to_u32_saturating(a), byte_saturating_add(a, b),
        byte_saturating_add_full(a, b), c0, c1, w0, w1, d0, d1, v0, v1, s0, s1, e0, e1,
    ]
}

/// `[value, ok]` as an Option; `Err` for any other pair of words.
fn decode(v: u32, ok: u32) -> Result<Option<u32>, ()> {
    match ok {
        1 => Ok(Some(v)),
        0 if v == 0 => Ok(None),
        _ => Err(()),
    }
}

fn wide(lo: u32, hi: u32) -> u64 {
    (u64::from(hi) << 32) | u64::from(lo)
}

/// Whether the words of `cpu_words(a, b)` are the operations of the standard library.
fn std_agrees(a: u32, b: u32, w: &[u32; OUT]) -> bool {
    let (sa, sb, ba, bb) = (a as i32, b as i32, a as u8, b as u8);
    w[0] == a.wrapping_add(b)
        && w[0] as i32 == sa.wrapping_add(sb)
        && w[1] == a.saturating_add(b)
        && w[2] as i32 == sa.saturating_add(sb)
        && w[3] as i32 == i32::try_from(a).unwrap_or(i32::MAX)
        && w[4] == u32::try_from(sa).unwrap_or(0)
        && w[5] == u32::from(ba.saturating_add(bb))
        && w[6] == u32::from(ba.saturating_add(bb))
        && decode(w[7], w[8]) == Ok(a.checked_add(b))
        && wide(w[9], w[10]) == u64::from(a) + u64::from(b)
        && decode(w[11], w[12]) == Ok(sa.checked_add(sb).map(|v| v as u32))
        && wide(w[13], w[14]) as i64 == i64::from(sa) + i64::from(sb)
        && decode(w[15], w[16]) == Ok(i32::try_from(a).ok().map(|v| v as u32))
        && decode(w[15], w[16]) == Ok(u32::try_from(sa).ok())
        && decode(w[17], w[18]) == Ok(u32::from(ba).checked_add(u32::from(bb)))
}

fn splitmix64(s: &mut u64) -> u64 {
    *s = s.wrapping_add(0x9e37_79b9_7f4a_7c15);
    let mut z = *s;
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}

/// `count` pairs from splitmix64 started at `seed`, one in four with the first word shifted
/// right by its own low bits.
fn random_inputs(seed: u64, count: usize) -> Vec<u32> {
    let mut s = seed;
    let mut v = Vec::with_capacity(count * IN);
    for _ in 0..count {
        let r = splitmix64(&mut s);
        let (mut a, b) = (r as u32, (r >> 32) as u32);
        if b % 4 == 0 {
            a >>= (b >> 2) % 32;
        }
        v.extend_from_slice(&[a, b]);
    }
    v
}

/// The compute entry: reads the pair `i` from `input` and writes the 19 result words.
const ENTRY: &str = "
@group(0) @binding(0) var<storage, read> input: array<u32>;
@group(0) @binding(1) var<storage, read_write> output: array<u32>;

@compute @workgroup_size(64)
fn main(@builtin(global_invocation_id) gid: vec3<u32>, @builtin(num_workgroups) groups: vec3<u32>) {
    let i = gid.y * groups.x * 64u + gid.x;
    if i < arrayLength(&input) / 2u {
        let a = input[2u * i];
        let b = input[2u * i + 1u];
        let o = 19u * i;
        output[o] = u32_wrapping_add(a, b);
        output[o + 1u] = u32_saturating_add(a, b);
        output[o + 2u] = i32_saturating_add(a, b);
        output[o + 3u] = u32_to_i32_saturating(a);
        output[o + 4u] = i32_to_u32_saturating(a);
        output[o + 5u] = byte_saturating_add(a, b);
        output[o + 6u] = byte_saturating_add_full(a, b);
        let c = u32_checked_add(a, b);
        output[o + 7u] = c[0];
        output[o + 8u] = c[1];
        let w = u32_widening_add(a, b);
        output[o + 9u] = w[0];
        output[o + 10u] = w[1];
        let d = i32_checked_add(a, b);
        output[o + 11u] = d[0];
        output[o + 12u] = d[1];
        let v = i32_widening_add(a, b);
        output[o + 13u] = v[0];
        output[o + 14u] = v[1];
        let s = sign_cast_checked(a);
        output[o + 15u] = s[0];
        output[o + 16u] = s[1];
        let e = byte_checked_add(a, b);
        output[o + 17u] = e[0];
        output[o + 18u] = e[1];
    }
}
";

/// Runs the pipeline on `input` (eight words per input) and returns one word per input.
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
        fail("usage: overflow_policy WGSL_FILE VECTORS_FILE [RANDOM_COUNT]".to_string());
    }
    let function = std::fs::read_to_string(&args[1]).unwrap_or_else(|e| fail(format!("{}: {e}", args[1])));
    let vectors = std::fs::read_to_string(&args[2]).unwrap_or_else(|e| fail(format!("{}: {e}", args[2])));
    let count: usize = match args.get(3) {
        Some(c) => c.parse().unwrap_or_else(|_| fail(format!("not a count: {c}"))),
        None => 1 << 22,
    };
    let mut vector_input = Vec::new();
    for line in vectors.lines() {
        let Some(rest) = line.strip_prefix("u32_wrapping_add ") else { continue };
        let words: Vec<u32> = rest
            .split(" = ")
            .next()
            .unwrap_or("")
            .split(' ')
            .map(|f| f.parse().unwrap_or_else(|_| fail(format!("not a u32: {f}"))))
            .collect();
        if words.len() != IN {
            fail(format!("expected two arguments: {line}"));
        }
        vector_input.extend_from_slice(&words);
    }
    if vector_input.is_empty() {
        fail(format!("no u32_wrapping_add vectors in {}", args[2]));
    }
    let random = random_inputs(0x4f56_4552_4750_5530, count);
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
        let mut native_mismatched = 0usize;
        for p in input.chunks_exact(IN) {
            let w = cpu_words(p[0], p[1]);
            native_mismatched += usize::from(!std_agrees(p[0], p[1], &w));
            cpu.extend_from_slice(&w);
        }
        let mismatched: Vec<usize> = (0..cpu.len()).filter(|&k| gpu[k] != cpu[k]).collect();
        println!(
            "overflow_policy {set}: {} inputs, {} mismatched words, {native_mismatched} native mismatched words, input fnv1a64 {:016x}, cpu output fnv1a64 {:016x}, gpu output fnv1a64 {:016x}",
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
        failed |= !mismatched.is_empty() || native_mismatched != 0;
    }
    if failed {
        println!("FAILED: some GPU words differ from the CPU, or CPU words from the standard library");
        exit(1);
    }
    println!("all GPU words equal to the CPU, and all CPU words to the standard library");
}
