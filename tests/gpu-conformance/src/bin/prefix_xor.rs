// Runs the WGSL functions prefix_xor and prefix_xor_u64 emitted by experiments/prefix-xor as a
// wgpu compute shader on the Vulkan backend, and compares every output word with the emitted
// Rust functions on the CPU. The functions are u32 integer arithmetic, so the comparison is
// bitwise. It also compares the emitted Rust functions with `native`, a native implementation
// that walks the bits one at a time.
//
// Usage: prefix_xor WGSL_FILE VECTORS_FILE [RANDOM_COUNT]
//
// WGSL_FILE is the emitted WESL (plain WGSL), and VECTORS_FILE the output of `generate vectors`
// (lines "q_hi q_lo s m_hi m_lo c m32 c32"; only the three input words are used). Each input is
// three words (q_hi, q_lo, s), and gives five output words: prefix_xor(q_lo, s) (the mask and
// the outgoing state) and prefix_xor_u64(q_hi, q_lo, s) (the two halves of the mask and the
// outgoing state). Two input sets:
//
// * vectors: the inputs of VECTORS_FILE;
// * random: RANDOM_COUNT inputs (default 4194304) from a splitmix64 sequence with a fixed seed:
//   half of the masks random 64-bit words, half the and of three such words (about one bit in
//   eight set), and the state word 0, 1, 0x80000000 or 0x80000001.
//
// For each set it prints the number of inputs, the number of GPU output words that differ from
// the CPU, the number of CPU output words that differ from the native implementation, and FNV-1a
// 64 hashes of the input, CPU output and GPU output words, then the first five mismatched words.
// Exit code 0 if every word matched, 1 if one did not, 2 on a usage or setup error.
#[path = "../../../../experiments/prefix-xor/out/prefix_xor.rs"]
mod generated;

use std::process::exit;

use wgpu::util::DeviceExt;

const IN: usize = 3;
const OUT: usize = 5;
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

/// The prefix XOR of the words of `q` (bit 0 of the first word first), from the state
/// `s != 0`: the state flips at each set bit, and bit i of the mask is the state after bit i.
/// Returns the mask and the outgoing state.
fn native(q: &[u32], s: u32) -> (Vec<u32>, u32) {
    let mut state = (s != 0) as u32;
    let mut mask = vec![0u32; q.len()];
    for (k, &w) in q.iter().enumerate() {
        for i in 0..32 {
            state ^= (w >> i) & 1;
            mask[k] |= state << i;
        }
    }
    (mask, state)
}

fn splitmix64(s: &mut u64) -> u64 {
    *s = s.wrapping_add(0x9e37_79b9_7f4a_7c15);
    let mut z = *s;
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}

/// `count` inputs (q_hi, q_lo, s) from splitmix64 started at `seed`.
fn random_inputs(seed: u64, count: usize) -> Vec<u32> {
    let mut s = seed;
    let mut v = Vec::with_capacity(count * IN);
    for _ in 0..count {
        let a = splitmix64(&mut s);
        let q = if a & 1 == 0 { a } else { a & splitmix64(&mut s) & splitmix64(&mut s) };
        let state = (splitmix64(&mut s) >> 40) as u32 & 0x8000_0001;
        v.extend_from_slice(&[(q >> 32) as u32, q as u32, state]);
    }
    v
}

/// The compute entry: reads the three words of input `i` and writes the five words of
/// prefix_xor(q_lo, s) and prefix_xor_u64(q_hi, q_lo, s) to `output`.
const ENTRY: &str = "
@group(0) @binding(0) var<storage, read> input: array<u32>;
@group(0) @binding(1) var<storage, read_write> output: array<u32>;

@compute @workgroup_size(64)
fn main(@builtin(global_invocation_id) gid: vec3<u32>, @builtin(num_workgroups) groups: vec3<u32>) {
    let i = gid.y * groups.x * 64u + gid.x;
    if i < arrayLength(&input) / 3u {
        let q_hi = input[3u * i];
        let q_lo = input[3u * i + 1u];
        let s = input[3u * i + 2u];
        let a = prefix_xor(q_lo, s);
        let b = prefix_xor_u64(q_hi, q_lo, s);
        output[5u * i] = a[0];
        output[5u * i + 1u] = a[1];
        output[5u * i + 2u] = b[0];
        output[5u * i + 3u] = b[1];
        output[5u * i + 4u] = b[2];
    }
}
";

/// Runs the pipeline on `input` (three words per input) and returns five words per input.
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
        fail("usage: prefix_xor WGSL_FILE VECTORS_FILE [RANDOM_COUNT]".to_string());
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
        if words.len() != 8 {
            fail(format!("expected 8 fields: {line}"));
        }
        vector_input.extend_from_slice(&words[..IN]);
    }
    let random = random_inputs(0x5058_4f52_4750, count);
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
        let mut cpu = Vec::with_capacity(input.len() / IN * OUT);
        let mut native_mismatched = 0usize;
        for x in input.chunks_exact(IN) {
            let a = generated::prefix_xor(x[1], x[2]);
            let b = generated::prefix_xor_u64(x[0], x[1], x[2]);
            let w = [a[0], a[1], b[0], b[1], b[2]];
            let (m32, c32) = native(&[x[1]], x[2]);
            let (m64, c64) = native(&[x[1], x[0]], x[2]);
            let n = [m32[0], c32, m64[1], m64[0], c64];
            native_mismatched += (0..OUT).filter(|&k| w[k] != n[k]).count();
            cpu.extend_from_slice(&w);
        }
        let mismatched: Vec<usize> = (0..cpu.len()).filter(|&k| gpu[k] != cpu[k]).collect();
        println!(
            "prefix_xor {set}: {} inputs, {} mismatched words, {native_mismatched} native mismatched words, input fnv1a64 {:016x}, cpu output fnv1a64 {:016x}, gpu output fnv1a64 {:016x}",
            input.len() / IN,
            mismatched.len(),
            fnv1a(input),
            fnv1a(&cpu),
            fnv1a(&gpu)
        );
        for &k in mismatched.iter().take(5) {
            println!(
                "  input {}, word {}: input {:?}, gpu {:#010x}, cpu {:#010x}",
                k / OUT,
                k % OUT,
                &input[k / OUT * IN..k / OUT * IN + IN],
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
