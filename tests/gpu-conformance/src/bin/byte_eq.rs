// Runs the WGSL function byte_eq_mask emitted by experiments/swar-byte-eq as a wgpu compute
// shader on the Vulkan backend, and compares every output word with the emitted Rust function
// on the CPU. The function is u32 integer arithmetic, so the comparison is bitwise. It also
// compares the emitted Rust function with `native_mask`, a native implementation that compares
// the bytes one at a time.
//
// Usage: byte_eq WGSL_FILE VECTORS_FILE [RANDOM_COUNT]
//
// WGSL_FILE is the emitted WESL (plain WGSL), and VECTORS_FILE the output of `generate vectors`
// (lines "w c mask"; only the two input words are used). Two input sets of pairs (w, c):
//
// * vectors: the pairs of VECTORS_FILE;
// * random: RANDOM_COUNT pairs (default 4194304) from a splitmix64 sequence with a fixed seed,
//   in which each byte of w equals the low byte of c with probability 1/2 (otherwise it is that
//   byte xor a non-zero byte), so that every mask occurs.
//
// For each set it prints the number of pairs, the number of GPU output words that differ from
// the CPU, the number of CPU output words that differ from the native implementation, and FNV-1a
// 64 hashes of the input, CPU output and GPU output words, then the first five mismatched words.
// Exit code 0 if every word matched, 1 if one did not, 2 on a usage or setup error.
#[path = "../../../../experiments/swar-byte-eq/out/byte_eq.rs"]
mod generated;

use std::process::exit;

use wgpu::util::DeviceExt;

const OUT: usize = 1;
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

/// Bit i is set exactly when byte i of `w` (little-endian) equals the low byte of `c`.
fn native_mask(w: u32, c: u32) -> u32 {
    let b = c.to_le_bytes()[0];
    let mut m = 0;
    for (i, &x) in w.to_le_bytes().iter().enumerate() {
        if x == b {
            m |= 1 << i;
        }
    }
    m
}

/// `count` pairs (w, c) from splitmix64 started at `seed`: byte i of w is the low byte of c
/// when bit 24 + i of the draw (in the top byte of c) is set, and that byte xor a non-zero byte
/// otherwise.
fn random_pairs(seed: u64, count: usize) -> Vec<u32> {
    let mut s = seed;
    let mut v = Vec::with_capacity(count * 2);
    for _ in 0..count {
        s = s.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = s;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        let r = z ^ (z >> 31);
        let c = r as u32;
        let b = c as u8;
        let mut bytes = [0u8; 4];
        for (i, x) in bytes.iter_mut().enumerate() {
            let d = (r >> (32 + 8 * i)) as u8;
            *x = if (r >> (24 + i)) & 1 == 1 { b } else { b ^ d.max(1) };
        }
        v.push(u32::from_le_bytes(bytes));
        v.push(c);
    }
    v
}

/// The compute entry: reads the pair `i` from `input` and writes byte_eq_mask of it to `output`.
const ENTRY: &str = "
@group(0) @binding(0) var<storage, read> input: array<u32>;
@group(0) @binding(1) var<storage, read_write> output: array<u32>;

@compute @workgroup_size(64)
fn main(@builtin(global_invocation_id) gid: vec3<u32>, @builtin(num_workgroups) groups: vec3<u32>) {
    let i = gid.y * groups.x * 64u + gid.x;
    if i < arrayLength(&input) / 2u {
        output[i] = byte_eq_mask(input[2u * i], input[2u * i + 1u]);
    }
}
";

/// Runs the pipeline on `input` (two words per pair) and returns one word per pair.
fn run_gpu(device: &wgpu::Device, queue: &wgpu::Queue, pipeline: &wgpu::ComputePipeline, input: &[u32]) -> Vec<u32> {
    let bytes: Vec<u8> = input.iter().flat_map(|w| w.to_le_bytes()).collect();
    let input_buf = device.create_buffer_init(&wgpu::util::BufferInitDescriptor {
        label: None,
        contents: &bytes,
        usage: wgpu::BufferUsages::STORAGE,
    });
    let pairs = input.len() / 2;
    let size = (pairs * OUT * 4) as u64;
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

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() != 3 && args.len() != 4 {
        fail("usage: byte_eq WGSL_FILE VECTORS_FILE [RANDOM_COUNT]".to_string());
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
        if words.len() != 3 {
            fail(format!("expected 3 fields: {line}"));
        }
        vector_input.extend_from_slice(&words[..2]);
    }
    let random = random_pairs(0x4259_5445_5130, count);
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
        let mut cpu = Vec::with_capacity(input.len() / 2);
        let mut native_mismatched = 0usize;
        for p in input.chunks_exact(2) {
            let m = generated::byte_eq_mask(p[0], p[1]);
            native_mismatched += usize::from(m != native_mask(p[0], p[1]));
            cpu.push(m);
        }
        let mismatched: Vec<usize> = (0..cpu.len()).filter(|&k| gpu[k] != cpu[k]).collect();
        println!(
            "byte_eq {set}: {} pairs, {} mismatched words, {native_mismatched} native mismatched words, input fnv1a64 {:016x}, cpu output fnv1a64 {:016x}, gpu output fnv1a64 {:016x}",
            input.len() / 2,
            mismatched.len(),
            fnv1a(input),
            fnv1a(&cpu),
            fnv1a(&gpu)
        );
        for &k in mismatched.iter().take(5) {
            println!(
                "  pair {}: input {:?}, gpu {:#x}, cpu {:#x}",
                k,
                &input[k * 2..k * 2 + 2],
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
