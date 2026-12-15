// Runs the WGSL function block_step emitted by experiments/block-scan as a wgpu compute shader
// on the Vulkan backend, called twice in a row with the state passed from the first call to the
// second, and compares every output word with the emitted Rust function on the CPU. The
// function is u32 integer arithmetic, so the comparison is bitwise. It also compares the
// emitted Rust function with `native`, a native implementation that walks the positions one at
// a time.
//
// Usage: block_scan WGSL_FILE VECTORS_FILE [RANDOM_COUNT]
//
// WGSL_FILE is the emitted WESL (plain WGSL), and VECTORS_FILE the output of `generate vectors`
// (lines of 15 fields; only the first seven, the input words, are used). Each input is seven
// words (q_hi, q_lo, sep_hi, sep_lo, nl_hi, nl_lo, s): the class masks of two blocks of 32
// positions and a state word. It gives six output words: block_step(q_lo, sep_lo, nl_lo, s),
// then block_step(q_hi, sep_hi, nl_hi, c) from its outgoing state word c. Two input sets:
//
// * vectors: the inputs of VECTORS_FILE;
// * random: RANDOM_COUNT inputs (default 4194304) from a splitmix64 sequence with a fixed seed:
//   half the class masks of a text of 64 bytes, each a quote, a separator or a line break with
//   probability 1/8 each, half three independent random 64-bit masks; the state word 0, 1,
//   0x80000000 or 0x80000001.
//
// For each set it prints the number of inputs, the number of GPU output words that differ from
// the CPU, the number of CPU output words that differ from the native implementation, and FNV-1a
// 64 hashes of the input, CPU output and GPU output words, then the first five mismatched words.
// Exit code 0 if every word matched, 1 if one did not, 2 on a usage or setup error.
#[path = "../../../../experiments/block-scan/out/block_scan.rs"]
mod generated;

use std::process::exit;

use wgpu::util::DeviceExt;

const IN: usize = 7;
const OUT: usize = 6;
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

/// The toggle rule over the bits of the masks of one block, from the state `s != 0`: at each
/// position a quote flips the state, then a separator or line break is structural when the state
/// is outside quotes. Returns the two masks and the outgoing state, 0 or 1.
fn native(q: u32, sep: u32, nl: u32, s: u32) -> [u32; 3] {
    let mut inside = (s != 0) as u32;
    let (mut out_sep, mut out_nl) = (0u32, 0u32);
    for i in 0..32 {
        inside ^= (q >> i) & 1;
        if inside == 0 {
            out_sep |= sep & (1 << i);
            out_nl |= nl & (1 << i);
        }
    }
    [out_sep, out_nl, inside]
}

fn splitmix64(s: &mut u64) -> u64 {
    *s = s.wrapping_add(0x9e37_79b9_7f4a_7c15);
    let mut z = *s;
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}

/// `count` inputs (q_hi, q_lo, sep_hi, sep_lo, nl_hi, nl_lo, s) from splitmix64 started at `seed`.
fn random_inputs(seed: u64, count: usize) -> Vec<u32> {
    let mut s = seed;
    let mut v = Vec::with_capacity(count * IN);
    for k in 0..count {
        let (q, sep, nl) = if k % 2 == 0 {
            let (mut q, mut sep, mut nl) = (0u64, 0u64, 0u64);
            for i in 0..64 {
                match splitmix64(&mut s) % 8 {
                    0 => q |= 1 << i,
                    1 => sep |= 1 << i,
                    2 => nl |= 1 << i,
                    _ => {}
                }
            }
            (q, sep, nl)
        } else {
            (splitmix64(&mut s), splitmix64(&mut s), splitmix64(&mut s))
        };
        let state = (splitmix64(&mut s) >> 40) as u32 & 0x8000_0001;
        v.extend_from_slice(&[(q >> 32) as u32, q as u32, (sep >> 32) as u32, sep as u32, (nl >> 32) as u32, nl as u32, state]);
    }
    v
}

/// The compute entry: reads the seven words of input `i`, calls block_step on the lower block
/// and then on the upper block from the outgoing state word of the first call, and writes the
/// six result words to `output`.
const ENTRY: &str = "
@group(0) @binding(0) var<storage, read> input: array<u32>;
@group(0) @binding(1) var<storage, read_write> output: array<u32>;

@compute @workgroup_size(64)
fn main(@builtin(global_invocation_id) gid: vec3<u32>, @builtin(num_workgroups) groups: vec3<u32>) {
    let i = gid.y * groups.x * 64u + gid.x;
    if i < arrayLength(&input) / 7u {
        let lo = block_step(input[7u * i + 1u], input[7u * i + 3u], input[7u * i + 5u], input[7u * i + 6u]);
        let hi = block_step(input[7u * i], input[7u * i + 2u], input[7u * i + 4u], lo[2]);
        output[6u * i] = lo[0];
        output[6u * i + 1u] = lo[1];
        output[6u * i + 2u] = lo[2];
        output[6u * i + 3u] = hi[0];
        output[6u * i + 4u] = hi[1];
        output[6u * i + 5u] = hi[2];
    }
}
";

/// Runs the pipeline on `input` (seven words per input) and returns six words per input.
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
        fail("usage: block_scan WGSL_FILE VECTORS_FILE [RANDOM_COUNT]".to_string());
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
        if words.len() != 15 {
            fail(format!("expected 15 fields: {line}"));
        }
        vector_input.extend_from_slice(&words[..IN]);
    }
    let random = random_inputs(0x424c_4f43_4b53, count);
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
            let lo = generated::block_step(x[1], x[3], x[5], x[6]);
            let hi = generated::block_step(x[0], x[2], x[4], lo[2]);
            let w = [lo[0], lo[1], lo[2], hi[0], hi[1], hi[2]];
            let nlo = native(x[1], x[3], x[5], x[6]);
            let nhi = native(x[0], x[2], x[4], nlo[2]);
            let n = [nlo[0], nlo[1], nlo[2], nhi[0], nhi[1], nhi[2]];
            native_mismatched += (0..OUT).filter(|&k| w[k] != n[k]).count();
            cpu.extend_from_slice(&w);
        }
        let mismatched: Vec<usize> = (0..cpu.len()).filter(|&k| gpu[k] != cpu[k]).collect();
        println!(
            "block_scan {set}: {} inputs, {} mismatched words, {native_mismatched} native mismatched words, input fnv1a64 {:016x}, cpu output fnv1a64 {:016x}, gpu output fnv1a64 {:016x}",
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
