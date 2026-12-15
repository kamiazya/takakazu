// Runs the WGSL function heat_advance emitted by experiments/scalar-params for its u32 indexed
// program with u32 parameters (one fixed-point step of the 1-D heat equation on 16 u32 cells, in
// place, whose weights p, q and shift s are function parameters) as a wgpu compute shader on the
// Vulkan backend, and compares every output word with the emitted Rust function on the CPU, bit
// for bit (the step is u32 integer arithmetic).
//
// The compute entry reads p, q and s from a uniform binding (a struct of three u32 at
// @group(0) @binding(2)), one value for the whole dispatch, and passes them to heat_advance as
// arguments; the entry is written here, not generated.
//
// Usage: scalar_params_u32 WGSL_FILE VECTORS_FILE [RANDOM_COUNT]
//
// The Rust function is compiled in from out/u32/scalar_params_u32.rs of experiments/scalar-params
// (run.sh generates it). WGSL_FILE is the emitted WESL (plain WGSL), and VECTORS_FILE the output of
// `generate u32-vectors` (a header line, then lines of the name of the parameter set, p, q, s and
// the 16 cells before and after the step, as decimal integers). For each parameter set of
// VECTORS_FILE, in order, one dispatch on the states of that set followed by RANDOM_COUNT states
// (default 65536) of words from splitmix64, where the sums wrap, and RANDOM_COUNT states of such
// words shifted right by 12.
//
// For each set it prints the number of states, of mismatched words, and FNV-1a 64 hashes of the
// input, CPU output and GPU output words, then the first five mismatched words. Exit code 0 if
// every word matched, 1 if one did not, 2 on a usage or setup error.
#[path = "../../../../experiments/scalar-params/out/u32/scalar_params_u32.rs"]
mod scalar_params_u32;

use std::process::exit;

use wgpu::util::DeviceExt;

const N: usize = 16;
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

/// `count` words from splitmix64 started at `seed`.
fn random_words(seed: u64, count: usize) -> Vec<u32> {
    let mut s = seed;
    let mut v = Vec::with_capacity(count);
    while v.len() < count {
        s = s.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = s;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^= z >> 31;
        v.push(z as u32);
        if v.len() < count {
            v.push((z >> 32) as u32);
        }
    }
    v
}

/// The compute entry: copies the 16 cells of state `t` from `input` to a function-scope array,
/// calls heat_advance on it with the parameters of the uniform binding, and writes the 16 cells
/// to `output`.
fn entry() -> String {
    format!(
        "
struct Params {{
    p: u32,
    q: u32,
    s: u32,
}}

@group(0) @binding(0) var<storage, read> input: array<u32>;
@group(0) @binding(1) var<storage, read_write> output: array<u32>;
@group(0) @binding(2) var<uniform> params: Params;

@compute @workgroup_size(64)
fn main(@builtin(global_invocation_id) gid: vec3<u32>, @builtin(num_workgroups) groups: vec3<u32>) {{
    let t = gid.y * groups.x * 64u + gid.x;
    if t < arrayLength(&output) / {N}u {{
        var cells: array<u32, {N}>;
        for (var k = 0u; k < {N}u; k++) {{
            cells[k] = input[{N}u * t + k];
        }}
        heat_advance(&cells, params.p, params.q, params.s);
        for (var k = 0u; k < {N}u; k++) {{
            output[{N}u * t + k] = cells[k];
        }}
    }}
}}
"
    )
}

fn pipeline(device: &wgpu::Device, wgsl: &str) -> wgpu::ComputePipeline {
    let module = device.create_shader_module(wgpu::ShaderModuleDescriptor {
        label: None,
        source: wgpu::ShaderSource::Wgsl(wgsl.into()),
    });
    device.create_compute_pipeline(&wgpu::ComputePipelineDescriptor {
        label: None,
        layout: None,
        module: &module,
        entry_point: Some("main"),
        compilation_options: Default::default(),
        cache: None,
    })
}

/// Runs the pipeline on `input` (N words per state) with the parameters `params` and returns N
/// words per state.
fn run_gpu(
    device: &wgpu::Device,
    queue: &wgpu::Queue,
    pipeline: &wgpu::ComputePipeline,
    params: [u32; 3],
    input: &[u32],
) -> Vec<u32> {
    let bytes: Vec<u8> = input.iter().flat_map(|w| w.to_le_bytes()).collect();
    let input_buf = device.create_buffer_init(&wgpu::util::BufferInitDescriptor {
        label: None,
        contents: &bytes,
        usage: wgpu::BufferUsages::STORAGE,
    });
    // The uniform struct of three u32 is padded to 16 bytes.
    let param_bytes: Vec<u8> = [params[0], params[1], params[2], 0].iter().flat_map(|w| w.to_le_bytes()).collect();
    let param_buf = device.create_buffer_init(&wgpu::util::BufferInitDescriptor {
        label: None,
        contents: &param_bytes,
        usage: wgpu::BufferUsages::UNIFORM,
    });
    let size = (input.len() * 4) as u64;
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
            wgpu::BindGroupEntry { binding: 2, resource: param_buf.as_entire_binding() },
        ],
    });
    let groups = ((input.len() / N) as u32).div_ceil(WORKGROUP);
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
        fail("usage: scalar_params_u32 WGSL_FILE VECTORS_FILE [RANDOM_COUNT]".to_string());
    }
    let function = std::fs::read_to_string(&args[1]).unwrap_or_else(|e| fail(format!("{}: {e}", args[1])));
    let vectors = std::fs::read_to_string(&args[2]).unwrap_or_else(|e| fail(format!("{}: {e}", args[2])));
    let count: usize = match args.get(3) {
        Some(c) => c.parse().unwrap_or_else(|_| fail(format!("not a count: {c}"))),
        None => 1 << 16,
    };
    let mut lines = vectors.lines();
    if !lines.next().unwrap_or("").starts_with("scalar-params u32-heat len 16 ") {
        fail(format!("{}: expected the header scalar-params u32-heat len 16 ...", args[2]));
    }
    // The sets in order of first appearance: name, parameters, input states.
    let mut sets: Vec<(String, [u32; 3], Vec<u32>)> = Vec::new();
    for line in lines {
        let mut fields = line.split(' ');
        let name = fields.next().unwrap_or("").to_string();
        let words: Vec<u32> = fields.map(|f| f.parse().unwrap_or_else(|_| fail(format!("not a u32: {f}")))).collect();
        if words.len() != 3 + 2 * N {
            fail(format!("expected {} words after the name: {line}", 3 + 2 * N));
        }
        let params = [words[0], words[1], words[2]];
        if sets.last().map(|s| &s.0) != Some(&name) {
            sets.push((name.clone(), params, Vec::new()));
        }
        let set = sets.last_mut().unwrap();
        if set.1 != params {
            fail(format!("set {name}: the parameters change within the set"));
        }
        set.2.extend_from_slice(&words[3..3 + N]);
    }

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

    let pipe = pipeline(&device, &format!("{function}\n{}", entry()));
    let mut failed = false;
    for (i, (set, params, vector_input)) in sets.iter().enumerate() {
        let seed = 0x5533_3250_0000_0000u64 + i as u64;
        let mut input = vector_input.clone();
        input.extend(random_words(seed, count * N));
        input.extend(random_words(seed ^ 0xff, count * N).iter().map(|w| w >> 12));
        let gpu = run_gpu(&device, &queue, &pipe, *params, &input);
        let mut cpu = Vec::with_capacity(input.len());
        for u in input.chunks_exact(N) {
            let mut state: [u32; N] = u.try_into().unwrap();
            scalar_params_u32::heat_advance(&mut state, params[0], params[1], params[2]);
            cpu.extend_from_slice(&state);
        }
        let mismatched: Vec<usize> = (0..cpu.len()).filter(|&k| gpu[k] != cpu[k]).collect();
        println!(
            "heat_advance {set}: {} states, {} mismatched words, input fnv1a64 {:016x}, cpu output fnv1a64 {:016x}, gpu output fnv1a64 {:016x}",
            input.len() / N,
            mismatched.len(),
            fnv1a(&input),
            fnv1a(&cpu),
            fnv1a(&gpu)
        );
        for &k in mismatched.iter().take(5) {
            println!("  state {}, cell {}: gpu {:#010x}, cpu {:#010x}", k / N, k % N, gpu[k], cpu[k]);
        }
        failed |= !mismatched.is_empty();
    }
    if failed {
        println!("FAILED: some GPU words differ from the CPU");
        exit(1);
    }
    println!("all GPU words equal to the CPU");
}
