// Runs the WGSL function wave_step emitted by experiments/scalar-params (one step of a damped
// 2-D wave equation on 8 x 8 f32 cells whose coefficients a, b and d are function parameters) as
// a wgpu compute shader on the Vulkan backend, and compares every output value with the emitted
// Rust function on the CPU under the equality of scripts/f32_results.rs (the same bits on results
// that are not NaN, the sign of zero included; a NaN for a NaN whatever its bits).
//
// The compute entry reads the coefficients from a uniform binding (a struct of three f32 at
// @group(0) @binding(2)), one value for the whole dispatch, and passes them to wave_step as
// arguments; the entry is written here, not generated.
//
// Usage: scalar_params WGSL_FILE VECTORS_FILE [RANDOM_COUNT]
//
// The Rust function is compiled in from out/scalar_params.rs of experiments/scalar-params (run
// its check.sh first). WGSL_FILE is the emitted WESL (plain WGSL), and VECTORS_FILE the output of
// `generate vectors` (a header line, then lines of the name of the parameter set, a, b, d and the
// cells of cur, of prev and of the next field, as decimal f32 bit patterns). For each parameter
// set of VECTORS_FILE, in order, one dispatch on the pairs (cur, prev) of that set followed by
// RANDOM_COUNT pairs (default 4096) of values in [-1, 1) from splitmix64 and RANDOM_COUNT pairs of
// such values each multiplied by 2^e for an e from -30 to 30.
//
// WGSL lets an implementation treat a NaN or an infinity as an indeterminate value and flush
// subnormal values (§ 15.7.2), so a pair is compared only when the coefficients, the 128 input
// cells and the 64 cells of the CPU result are all zero or normal finite values; the others are
// run, and the number of them whose GPU result has the bits of the CPU result is reported.
//
// For each set it prints the number of pairs, of compared pairs, of mismatched values among the
// compared pairs, of identical pairs (every value equal under that equality) among those not
// compared, and FNV-1a 64 hashes of the input, CPU output and GPU output words, then the counts of
// that equality on the values of the compared pairs and on those of the other pairs (`wave_step
// SET compared values: C results compared, N both NaN (D of them with different bits), M
// mismatched`, and the same with `other values`). Exit code 0 if no compared value mismatched, 1
// if one did, 2 on a usage or setup error.
#[path = "../../../../experiments/scalar-params/out/scalar_params.rs"]
mod scalar_params;
#[path = "../../../../scripts/f32_results.rs"]
mod f32_results;
use f32_results::Agreement;

use std::process::exit;

use wgpu::util::DeviceExt;

const N: usize = 64;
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

/// The value (m - 2^23) / 2^23 in [-1, 1) for the top 24 bits m of `w` (exact in f32).
fn unit(w: u32) -> f32 {
    ((w >> 8) as f32 - 8_388_608.0) / 8_388_608.0
}

/// Zero or a normal finite value: within what WGSL fixes (no NaN, infinity or subnormal).
fn in_scope(x: f32) -> bool {
    x == 0.0 || x.is_normal()
}

/// The compute entry: reads the 64 cells of cur and of prev of pair `t` from `input`, calls
/// wave_step on function-scope copies with the coefficients of the uniform binding, and writes
/// the 64 cells left in prev to `output`.
fn entry() -> String {
    format!(
        "
struct Coefficients {{
    a: f32,
    b: f32,
    d: f32,
}}

@group(0) @binding(0) var<storage, read> input: array<u32>;
@group(0) @binding(1) var<storage, read_write> output: array<u32>;
@group(0) @binding(2) var<uniform> coefficients: Coefficients;

@compute @workgroup_size(64)
fn main(@builtin(global_invocation_id) gid: vec3<u32>, @builtin(num_workgroups) groups: vec3<u32>) {{
    let t = gid.y * groups.x * 64u + gid.x;
    if t < arrayLength(&output) / {N}u {{
        var c: array<f32, {N}>;
        var p: array<f32, {N}>;
        for (var k = 0u; k < {N}u; k++) {{
            c[k] = bitcast<f32>(input[{M}u * t + k]);
            p[k] = bitcast<f32>(input[{M}u * t + {N}u + k]);
        }}
        wave_step(&c, &p, coefficients.a, coefficients.b, coefficients.d);
        for (var k = 0u; k < {N}u; k++) {{
            output[{N}u * t + k] = bitcast<u32>(p[k]);
        }}
    }}
}}
",
        M = 2 * N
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

/// Runs the pipeline on `input` (2N words per pair) with the coefficients `coef` and returns N
/// words per pair.
fn run_gpu(
    device: &wgpu::Device,
    queue: &wgpu::Queue,
    pipeline: &wgpu::ComputePipeline,
    coef: [u32; 3],
    input: &[u32],
) -> Vec<u32> {
    let bytes: Vec<u8> = input.iter().flat_map(|w| w.to_le_bytes()).collect();
    let input_buf = device.create_buffer_init(&wgpu::util::BufferInitDescriptor {
        label: None,
        contents: &bytes,
        usage: wgpu::BufferUsages::STORAGE,
    });
    // The uniform struct of three f32 is padded to 16 bytes.
    let coef_bytes: Vec<u8> = [coef[0], coef[1], coef[2], 0].iter().flat_map(|w| w.to_le_bytes()).collect();
    let coef_buf = device.create_buffer_init(&wgpu::util::BufferInitDescriptor {
        label: None,
        contents: &coef_bytes,
        usage: wgpu::BufferUsages::UNIFORM,
    });
    let pairs = input.len() / (2 * N);
    let size = (pairs * N * 4) as u64;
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
            wgpu::BindGroupEntry { binding: 2, resource: coef_buf.as_entire_binding() },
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
    if let Err(e) = f32_results::self_test() {
        fail(format!("scripts/f32_results.rs: {e}"));
    }
    let args: Vec<String> = std::env::args().collect();
    if args.len() != 3 && args.len() != 4 {
        fail("usage: scalar_params WGSL_FILE VECTORS_FILE [RANDOM_COUNT]".to_string());
    }
    let function = std::fs::read_to_string(&args[1]).unwrap_or_else(|e| fail(format!("{}: {e}", args[1])));
    let vectors = std::fs::read_to_string(&args[2]).unwrap_or_else(|e| fail(format!("{}: {e}", args[2])));
    let count: usize = match args.get(3) {
        Some(c) => c.parse().unwrap_or_else(|_| fail(format!("not a count: {c}"))),
        None => 4096,
    };
    let mut lines = vectors.lines();
    if !lines.next().unwrap_or("").starts_with("scalar-params side 8 ") {
        fail(format!("{}: expected the header scalar-params side 8 ...", args[2]));
    }
    // The sets in order of first appearance: name, coefficients, input pairs.
    let mut sets: Vec<(String, [u32; 3], Vec<u32>)> = Vec::new();
    for line in lines {
        let mut fields = line.split(' ');
        let name = fields.next().unwrap_or("").to_string();
        let words: Vec<u32> = fields.map(|f| f.parse().unwrap_or_else(|_| fail(format!("not a u32: {f}")))).collect();
        if words.len() != 3 + 3 * N {
            fail(format!("expected {} words: {line}", 3 + 3 * N));
        }
        let coef = [words[0], words[1], words[2]];
        if sets.last().map(|s| &s.0) != Some(&name) {
            sets.push((name.clone(), coef, Vec::new()));
        }
        let set = sets.last_mut().unwrap();
        if set.1 != coef {
            fail(format!("set {name}: the coefficients change within the set"));
        }
        set.2.extend_from_slice(&words[3..3 + 2 * N]);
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
    for (i, (set, coef, vector_input)) in sets.iter().enumerate() {
        let seed = 0x5343_4150_0000_0000u64 + i as u64;
        let unit_set: Vec<u32> = random_words(seed, count * 2 * N).iter().map(|&w| unit(w).to_bits()).collect();
        let exps = random_words(seed ^ 0xff, count * 2 * N);
        let scaled: Vec<u32> = random_words(seed ^ 0xff00, count * 2 * N)
            .iter()
            .zip(&exps)
            .map(|(&w, &e)| (unit(w) * 2f32.powi((e % 61) as i32 - 30)).to_bits())
            .collect();
        let mut input = vector_input.clone();
        input.extend(unit_set);
        input.extend(scaled);
        let gpu = run_gpu(&device, &queue, &pipe, *coef, &input);
        let [a, b, d] = coef.map(f32::from_bits);
        let mut cpu = Vec::with_capacity(input.len() / 2);
        for pair in input.chunks_exact(2 * N) {
            let cur: [f32; N] = std::array::from_fn(|k| f32::from_bits(pair[k]));
            let mut prev: [f32; N] = std::array::from_fn(|k| f32::from_bits(pair[N + k]));
            scalar_params::wave_step(&cur, &mut prev, a, b, d);
            cpu.extend(prev.iter().map(|x| x.to_bits()));
        }
        let pairs = input.len() / (2 * N);
        let (mut compared, mut mismatched, mut identical_other) = (0usize, 0usize, 0usize);
        let (mut agree_compared, mut agree_other) = (Agreement::default(), Agreement::default());
        let mut shown = 0;
        for t in 0..pairs {
            let scope = [a, b, d].iter().all(|&x| in_scope(x))
                && input[2 * N * t..2 * N * (t + 1)].iter().all(|&w| in_scope(f32::from_bits(w)))
                && cpu[N * t..N * (t + 1)].iter().all(|&w| in_scope(f32::from_bits(w)));
            let agree = if scope { &mut agree_compared } else { &mut agree_other };
            let bad: Vec<usize> = (N * t..N * (t + 1)).filter(|&k| !agree.compare(gpu[k], cpu[k])).collect();
            if scope {
                compared += 1;
                mismatched += bad.len();
                for &k in bad.iter() {
                    if shown < 5 {
                        println!("  pair {t}, cell {}: gpu {:#010x}, cpu {:#010x}", k % N, gpu[k], cpu[k]);
                        shown += 1;
                    }
                }
            } else if bad.is_empty() {
                identical_other += 1;
            }
        }
        println!(
            "wave_step {set}: {pairs} pairs, {compared} compared, {mismatched} mismatched values, {identical_other} of {} other pairs identical, input fnv1a64 {:016x}, cpu output fnv1a64 {:016x}, gpu output fnv1a64 {:016x}",
            pairs - compared,
            fnv1a(&input),
            fnv1a(&cpu),
            fnv1a(&gpu)
        );
        println!("{}", agree_compared.line(&format!("wave_step {set} compared values")));
        println!("{}", agree_other.line(&format!("wave_step {set} other values")));
        failed |= mismatched > 0;
    }
    if failed {
        println!("FAILED: some compared GPU values differ from the CPU");
        exit(1);
    }
    println!("all compared GPU values equal to the CPU, bit for bit");
}
