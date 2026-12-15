// Runs the WGSL functions heat_step and heat_advance emitted by experiments/heat-grid as wgpu
// compute shaders on the Vulkan backend, and compares every output word with the emitted Rust
// functions on the CPU. The step is integer arithmetic (u32 wrapping + and *, logical >>), so
// the comparison is bitwise.
//
// Usage: heat BOUNDARY WGSL_FILE VECTORS_FILE [RANDOM_COUNT]
//
// BOUNDARY is held or reflecting; it selects the Rust module, compiled in from
// out/held/heat_grid.rs or out/reflecting/heat_grid.rs of experiments/heat-grid (run its
// check.sh first). WGSL_FILE is the emitted WESL of the same boundary rule (plain WGSL), and
// VECTORS_FILE the output of `generate vectors` for it ("params n p s boundary", then lines
// of n cells and the n cells after one step). Three input sets of 8-cell states, each run
// through both functions:
//
// * vectors: the states of VECTORS_FILE (only the inputs are used);
// * random: RANDOM_COUNT states (default 1048576) of words from splitmix64, where the step
//   wraps;
// * in-range: RANDOM_COUNT states of splitmix64 words shifted right by s, so that every cell
//   is below 2^(32 - s), where the stability theorems of the model apply.
//
// For each function and set it prints the number of states, the number of mismatched words,
// and FNV-1a 64 hashes of the input, CPU output and GPU output words, then the first five
// mismatched words. Exit code 0 if every word matched, 1 if one did not, 2 on a usage or
// setup error.
#[path = "../../../../experiments/heat-grid/out/held/heat_grid.rs"]
mod held;
#[path = "../../../../experiments/heat-grid/out/reflecting/heat_grid.rs"]
mod reflecting;

use std::process::exit;

use wgpu::util::DeviceExt;

const N: usize = 8;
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

/// The compute entry: reads the 8 cells of state `i` from `input`, applies the function, and
/// writes the 8 cells of the result to `output`.
fn entry(advance: bool) -> String {
    let args: Vec<String> = (0..N).map(|k| format!("input[b + {k}u]")).collect();
    let (call, result) = if advance {
        (format!("var state = array<u32, {N}>({});\n        heat_advance(&state);", args.join(", ")), "state")
    } else {
        (format!("let next = heat_step({});", args.join(", ")), "next")
    };
    let stores: String = (0..N).map(|k| format!("        output[b + {k}u] = {result}[{k}];\n")).collect();
    format!(
        "
@group(0) @binding(0) var<storage, read> input: array<u32>;
@group(0) @binding(1) var<storage, read_write> output: array<u32>;

@compute @workgroup_size(64)
fn main(@builtin(global_invocation_id) gid: vec3<u32>, @builtin(num_workgroups) groups: vec3<u32>) {{
    let i = gid.y * groups.x * 64u + gid.x;
    if i < arrayLength(&output) / {N}u {{
        let b = {N}u * i;
        {call}
{stores}    }}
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

/// Runs the pipeline on `input` (N words per state) and returns N words per state.
fn run_gpu(device: &wgpu::Device, queue: &wgpu::Queue, pipeline: &wgpu::ComputePipeline, input: &[u32]) -> Vec<u32> {
    let bytes: Vec<u8> = input.iter().flat_map(|w| w.to_le_bytes()).collect();
    let input_buf = device.create_buffer_init(&wgpu::util::BufferInitDescriptor {
        label: None,
        contents: &bytes,
        usage: wgpu::BufferUsages::STORAGE,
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
    if args.len() != 4 && args.len() != 5 {
        fail("usage: heat BOUNDARY WGSL_FILE VECTORS_FILE [RANDOM_COUNT]".to_string());
    }
    let (step, advance): (fn([u32; N]) -> [u32; N], fn(&mut [u32; N])) = match args[1].as_str() {
        "held" => (|u| held::heat_step(u[0], u[1], u[2], u[3], u[4], u[5], u[6], u[7]), held::heat_advance),
        "reflecting" => (
            |u| reflecting::heat_step(u[0], u[1], u[2], u[3], u[4], u[5], u[6], u[7]),
            reflecting::heat_advance,
        ),
        b => fail(format!("unknown boundary rule {b}")),
    };
    let function = std::fs::read_to_string(&args[2]).unwrap_or_else(|e| fail(format!("{}: {e}", args[2])));
    let vectors = std::fs::read_to_string(&args[3]).unwrap_or_else(|e| fail(format!("{}: {e}", args[3])));
    let count: usize = match args.get(4) {
        Some(c) => c.parse().unwrap_or_else(|_| fail(format!("not a count: {c}"))),
        None => 1 << 20,
    };
    let mut lines = vectors.lines();
    let head: Vec<&str> = lines.next().unwrap_or("").split(' ').collect();
    if head.len() != 5 || head[0] != "params" || head[1] != "8" || head[4] != args[1] {
        fail(format!("{}: expected the header params 8 P S {}", args[3], args[1]));
    }
    let s: u32 = head[3].parse().unwrap_or_else(|_| fail(format!("bad s in {}", args[3])));
    let mut vector_input = Vec::new();
    for line in lines {
        let words: Vec<u32> = line.split(' ').map(|f| f.parse().unwrap_or_else(|_| fail(format!("not a u32: {f}")))).collect();
        if words.len() != 2 * N {
            fail(format!("expected {} fields: {line}", 2 * N));
        }
        vector_input.extend_from_slice(&words[..N]);
    }
    let random = random_words(0x4845_4154, count * N);
    let in_range: Vec<u32> = random_words(0x5241_4e47, count * N).iter().map(|w| w >> s).collect();
    let sets = [("vectors", vector_input), ("random", random), ("in-range", in_range)];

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

    let mut failed = false;
    for adv in [false, true] {
        let name = if adv { "heat_advance" } else { "heat_step" };
        let pipe = pipeline(&device, &format!("{function}\n{}", entry(adv)));
        for (set, input) in &sets {
            let gpu = run_gpu(&device, &queue, &pipe, input);
            let mut cpu = Vec::with_capacity(input.len());
            for u in input.chunks_exact(N) {
                let u: [u32; N] = u.try_into().unwrap();
                let v = if adv {
                    let mut v = u;
                    advance(&mut v);
                    v
                } else {
                    step(u)
                };
                cpu.extend_from_slice(&v);
            }
            let mismatched: Vec<usize> = (0..cpu.len()).filter(|&k| gpu[k] != cpu[k]).collect();
            println!(
                "{} {name} {set}: {} states, {} mismatched words, input fnv1a64 {:016x}, cpu output fnv1a64 {:016x}, gpu output fnv1a64 {:016x}",
                args[1],
                input.len() / N,
                mismatched.len(),
                fnv1a(input),
                fnv1a(&cpu),
                fnv1a(&gpu)
            );
            for &k in mismatched.iter().take(5) {
                println!(
                    "  state {}, cell {}: input {:?}, gpu {:#010x}, cpu {:#010x}",
                    k / N,
                    k % N,
                    &input[k / N * N..k / N * N + N],
                    gpu[k],
                    cpu[k]
                );
            }
            failed |= !mismatched.is_empty();
        }
    }
    if failed {
        println!("FAILED: some GPU words differ from the CPU");
        exit(1);
    }
    println!("all GPU words equal to the CPU");
}
