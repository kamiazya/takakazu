// Runs the WGSL function tile_pattern_word emitted by experiments/tile-pattern as a wgpu compute
// shader on the Vulkan backend, and compares every output word with the emitted Rust function on
// the CPU. The function is u32 integer arithmetic (with / and % by a guarded divisor and shifts
// by an expression), so the comparison is bitwise. It also compares the emitted Rust function
// with `native_word`, a native implementation written from the description of the model.
//
// Usage: tile_pattern WGSL_FILE VECTORS_FILE [RANDOM_COUNT]
//
// WGSL_FILE is the emitted WESL (plain WGSL), and VECTORS_FILE the output of `generate vectors`
// (lines "g0 g1 w channels width scale amp word result"; only the eight input words are used).
// Two input sets of eight words:
//
// * vectors: the inputs of VECTORS_FILE;
// * random: RANDOM_COUNT inputs (default 4194304) from a splitmix64 sequence with a fixed seed,
//   half of them with small image dimensions (channels 0 to 4, width 0 to 69, scale 0 to 4) and
//   a word index below 4096, the other half with any words.
//
// For each set it prints the number of inputs, the number of GPU output words that differ from
// the CPU, the number of CPU output words that differ from the native implementation, and FNV-1a
// 64 hashes of the input, CPU output and GPU output words, then the first five mismatched words.
// Exit code 0 if every word matched, 1 if one did not, 2 on a usage or setup error.
#[path = "../../../../experiments/tile-pattern/out/tile_pattern.rs"]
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

const IN: usize = 8;

/// Bit `k` (0 to 63) of the 8x8 pattern: bit 31 - k of g0, or bit 63 - k of g1.
fn pattern_bit(g0: u32, g1: u32, k: u64) -> bool {
    let p = (u64::from(g0) << 32) | u64::from(g1);
    (p >> (63 - k)) & 1 == 1
}

/// The model, one byte at a time: the pixel of byte j of word w (offset 4w + j modulo 2^32), its
/// cell of the scaled pattern, and the byte raised or lowered by the low byte of `amp`, saturating.
fn native_word(i: &[u32]) -> u32 {
    let (g0, g1, w, amp, word) = (i[0], i[1], i[2], i[6], i[7]);
    let (c, wd, s) = (u64::from(i[3].max(1)), u64::from(i[4].max(1)), u64::from(i[5].max(1)));
    let a = amp.to_le_bytes()[0];
    let mut bytes = word.to_le_bytes();
    for (j, v) in bytes.iter_mut().enumerate() {
        let b = (4 * u64::from(w) + j as u64) % (1 << 32);
        let pixel = b / c;
        let (x, y) = (pixel % wd, pixel / wd);
        let k = (x / s) % 8 + 8 * ((y / s) % 8);
        *v = if pattern_bit(g0, g1, k) { v.saturating_add(a) } else { v.saturating_sub(a) };
    }
    u32::from_le_bytes(bytes)
}

fn splitmix64(s: &mut u64) -> u64 {
    *s = s.wrapping_add(0x9e37_79b9_7f4a_7c15);
    let mut z = *s;
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}

/// `count` inputs of eight words from splitmix64 started at `seed`: the even ones with small
/// image dimensions and a word index below 4096, the odd ones with any words.
fn random_inputs(seed: u64, count: usize) -> Vec<u32> {
    let mut s = seed;
    let mut v = Vec::with_capacity(count * IN);
    for n in 0..count {
        let r0 = splitmix64(&mut s);
        let r1 = splitmix64(&mut s);
        let r2 = splitmix64(&mut s);
        let (w, c, wd, sc) = if n % 2 == 0 {
            ((r2 as u32) % 4096, ((r2 >> 16) % 5) as u32, ((r2 >> 24) % 70) as u32, ((r2 >> 40) % 5) as u32)
        } else {
            let r3 = splitmix64(&mut s);
            (r2 as u32, (r2 >> 32) as u32, r3 as u32, (r3 >> 32) as u32)
        };
        v.extend_from_slice(&[r0 as u32, (r0 >> 32) as u32, w, c, wd, sc, r1 as u32, (r1 >> 32) as u32]);
    }
    v
}

/// The compute entry: reads the eight words of input `i` from `input` and writes
/// tile_pattern_word of them to `output`.
const ENTRY: &str = "
@group(0) @binding(0) var<storage, read> input: array<u32>;
@group(0) @binding(1) var<storage, read_write> output: array<u32>;

@compute @workgroup_size(64)
fn main(@builtin(global_invocation_id) gid: vec3<u32>, @builtin(num_workgroups) groups: vec3<u32>) {
    let i = gid.y * groups.x * 64u + gid.x;
    if i < arrayLength(&input) / 8u {
        let b = 8u * i;
        output[i] = tile_pattern_word(input[b], input[b + 1u], input[b + 2u], input[b + 3u],
            input[b + 4u], input[b + 5u], input[b + 6u], input[b + 7u]);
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
        fail("usage: tile_pattern WGSL_FILE VECTORS_FILE [RANDOM_COUNT]".to_string());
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
        if words.len() != IN + 1 {
            fail(format!("expected 9 fields: {line}"));
        }
        vector_input.extend_from_slice(&words[..IN]);
    }
    let random = random_inputs(0x5449_4c45_4750_5530, count);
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
        let mut cpu = Vec::with_capacity(input.len() / IN);
        let mut native_mismatched = 0usize;
        for p in input.chunks_exact(IN) {
            let m = generated::tile_pattern_word(p[0], p[1], p[2], p[3], p[4], p[5], p[6], p[7]);
            native_mismatched += usize::from(m != native_word(p));
            cpu.push(m);
        }
        let mismatched: Vec<usize> = (0..cpu.len()).filter(|&k| gpu[k] != cpu[k]).collect();
        println!(
            "tile_pattern {set}: {} inputs, {} mismatched words, {native_mismatched} native mismatched words, input fnv1a64 {:016x}, cpu output fnv1a64 {:016x}, gpu output fnv1a64 {:016x}",
            input.len() / IN,
            mismatched.len(),
            fnv1a(input),
            fnv1a(&cpu),
            fnv1a(&gpu)
        );
        for &k in mismatched.iter().take(5) {
            println!(
                "  input {}: {:?}, gpu {:#x}, cpu {:#x}",
                k,
                &input[k * IN..k * IN + IN],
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
