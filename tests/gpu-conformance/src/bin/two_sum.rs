// Runs the WGSL functions emitted by experiments/two-sum (the error terms of FastTwoSum, TwoSum
// and Dekker's TwoProd) as one wgpu compute shader on the Vulkan backend, together with the
// WGSL sum a + b and product a * b, and compares every output word with the emitted Rust
// functions and Rust's a + b and a * b on the CPU. It also checks, on the GPU's own results,
// the exact relations a + b = s + e and a * b = p + e that experiments/two-sum proves for
// IEEE 754 binary32 with round-to-nearest-even (two_sum_exact, fast_two_sum_exact) or tests
// on the CPU (dekker_two_prod_tested), on the pairs that meet their hypotheses, evaluated on
// the GPU's s and p.
//
// Usage: two_sum WGSL_FILE VECTORS_FILE [RANDOM_COUNT]
//
// WGSL_FILE is the emitted WESL (plain WGSL), and VECTORS_FILE the output of `generate vectors`
// (lines "a b ...", decimal bit patterns; only a and b are used). Each item is a pair (a, b);
// the entry writes five words per item: a + b, fast_two_sum_err(a, b), two_sum_err(a, b),
// a * b and dekker_two_prod_err(a, b). Two input sets:
//
// * vectors: the pairs of VECTORS_FILE;
// * random: RANDOM_COUNT pairs (default 4194304) from a splitmix64 sequence with a fixed seed,
//   in the four kinds of the CPU test of experiments/two-sum (any bit patterns, finite operands
//   with close exponents, an operand and nearly its negation, operands for normal products).
//
// For each set it prints the number of items, the number of GPU output words that differ from
// the CPU for each of the five outputs under the equality of scripts/f32_results.rs (the same
// bits on results that are not NaN, the sign of zero included; a NaN for a NaN whatever its
// bits), the counts of that equality for each output (`SET OUTPUT: C results compared, N both
// NaN (D of them with different bits), M mismatched`, OUTPUT sum for a + b and product for
// a * b), the number of pairs with
// the hypotheses of each relation and the number of them on which the GPU's results fail it,
// then the first five failures. It also counts, for the two sum error terms and among the pairs
// with the hypotheses of each, the pairs where the GPU returned a zero (of either sign) and the
// CPU a nonzero error term (neither zero nor NaN). Exit code 0 if every relation held on the
// GPU's results, 1 if
// one did not, 2 on a usage or setup error. Words that differ from the CPU do not change the
// exit code: they are what WGSL allows (it fixes no rounding mode), and the run records them.
#[path = "../../../../experiments/two-sum/out/two_sum.rs"]
mod generated;
#[path = "../../../../scripts/f32_results.rs"]
mod f32_results;
use f32_results::Agreement;

use std::process::exit;

use generated::*;
use wgpu::util::DeviceExt;

const IN: usize = 2;
const OUT: usize = 5;
const WORKGROUP: u32 = 64;
const MAX_GROUPS_X: u32 = 1024;
const CHUNK: usize = 1 << 20;

const ENTRY: &str = "
@group(0) @binding(0) var<storage, read> input: array<u32>;
@group(0) @binding(1) var<storage, read_write> output: array<u32>;

@compute @workgroup_size(64)
fn main(@builtin(global_invocation_id) gid: vec3<u32>, @builtin(num_workgroups) groups: vec3<u32>) {
    let i = gid.y * groups.x * 64u + gid.x;
    if i < arrayLength(&input) / 2u {
        let a = bitcast<f32>(input[2u * i]);
        let b = bitcast<f32>(input[2u * i + 1u]);
        let o = 5u * i;
        output[o] = bitcast<u32>(a + b);
        output[o + 1u] = bitcast<u32>(fast_two_sum_err(a, b));
        output[o + 2u] = bitcast<u32>(two_sum_err(a, b));
        output[o + 3u] = bitcast<u32>(a * b);
        output[o + 4u] = bitcast<u32>(dekker_two_prod_err(a, b));
    }
}
";

const NAMES: [&str; OUT] = ["a + b", "fast_two_sum_err", "two_sum_err", "a * b", "dekker_two_prod_err"];
/// The outputs in the lines of the equality's counts, as words that a key of a record can hold.
const KEYS: [&str; OUT] = ["sum", "fast_two_sum_err", "two_sum_err", "product", "dekker_two_prod_err"];

fn fail(msg: String) -> ! {
    eprintln!("{msg}");
    exit(2);
}

/// 640-bit two's complement integers, least significant limb first.
type Wide = [u64; 10];

/// The sign, the integer significand and the exponent of a finite value: |x| = m * 2^k units
/// of 2^-149.
fn parts(x: f32) -> (bool, u128, u32) {
    let b = x.to_bits();
    let e = (b >> 23) & 0xFF;
    let t = (b & 0x7F_FFFF) as u128;
    if e == 0 { (b >> 31 == 1, t, 0) } else { (b >> 31 == 1, t | 0x80_0000, e - 1) }
}

fn wide(neg: bool, m: u128, k: u32) -> Wide {
    let mut w = [0u64; 10];
    let (i, off) = ((k / 64) as usize, k % 64);
    let lo = m << off;
    w[i] = lo as u64;
    if i + 1 < 10 {
        w[i + 1] = (lo >> 64) as u64;
    }
    if neg {
        let mut carry = 1u64;
        for limb in w.iter_mut() {
            let (v, c) = (!*limb).overflowing_add(carry);
            *limb = v;
            carry = c as u64;
        }
    }
    w
}

fn add(a: &Wide, b: &Wide) -> Wide {
    let mut w = [0u64; 10];
    let mut carry = 0u64;
    for i in 0..10 {
        let (v1, c1) = a[i].overflowing_add(b[i]);
        let (v2, c2) = v1.overflowing_add(carry);
        w[i] = v2;
        carry = (c1 as u64) + (c2 as u64);
    }
    w
}

fn val(x: f32, shift: u32) -> Wide {
    let (n, m, k) = parts(x);
    wide(n, m, k + shift)
}

fn sum_exact(a: f32, b: f32, s: f32, e: f32) -> bool {
    e.is_finite() && add(&val(a, 0), &val(b, 0)) == add(&val(s, 0), &val(e, 0))
}

fn prod_exact(a: f32, b: f32, p: f32, e: f32) -> bool {
    let (na, ma, ka) = parts(a);
    let (nb, mb, kb) = parts(b);
    e.is_finite() && wide(na != nb, ma * mb, ka + kb) == add(&val(p, 149), &val(e, 149))
}

fn ulp_exp(x: f32) -> u32 {
    let (_, m, k) = parts(x);
    let n_log2 = if m == 0 { 0 } else { 127 - m.leading_zeros() + k };
    n_log2.saturating_sub(23)
}

fn splitmix64(s: &mut u64) -> u64 {
    *s = s.wrapping_add(0x9e37_79b9_7f4a_7c15);
    let mut z = *s;
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}

fn with_exp(r: u32, e: u32) -> u32 {
    (r & 0x807F_FFFF) | (e << 23)
}

fn random_pair(i: usize, seed: &mut u64) -> [u32; 2] {
    let r = splitmix64(seed);
    let (r1, r2) = (r as u32, (r >> 32) as u32);
    let r3 = splitmix64(seed) as u32;
    let ea = ((r1 >> 23) & 0xFF) % 255;
    match i % 4 {
        0 => [r1, r2],
        1 => [with_exp(r1, ea), with_exp(r2, (ea + r3 % 53).saturating_sub(26).min(254))],
        2 => {
            let a = with_exp(r1, ea);
            [a, (a ^ 0x8000_0000) ^ (r2 & 0x3FF)]
        }
        _ => [with_exp(r1, 64 + r3 % 126), with_exp(r2, 64 + (r3 >> 8) % 126)],
    }
}

/// Runs the pipeline on `input` (two words per item) and returns five words per item.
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

#[derive(Default)]
struct Tally {
    items: u64,
    mismatched: [u64; OUT],
    agree: [Agreement; OUT],
    two: u64,
    two_bad: u64,
    two_zero: u64,
    fast: u64,
    fast_bad: u64,
    fast_zero: u64,
    dekker: u64,
    dekker_bad: u64,
    shown: u64,
}

fn compare(device: &wgpu::Device, queue: &wgpu::Queue, pipeline: &wgpu::ComputePipeline, input: &[u32], t: &mut Tally) {
    for chunk in input.chunks(CHUNK * IN) {
        let gpu = run_gpu(device, queue, pipeline, chunk);
        for (i, pair) in chunk.chunks_exact(IN).enumerate() {
            let (a, b) = (f32::from_bits(pair[0]), f32::from_bits(pair[1]));
            let cpu = [
                (a + b).to_bits(),
                fast_two_sum_err(a, b).to_bits(),
                two_sum_err(a, b).to_bits(),
                (a * b).to_bits(),
                dekker_two_prod_err(a, b).to_bits(),
            ];
            let g = &gpu[OUT * i..OUT * (i + 1)];
            t.items += 1;
            for k in 0..OUT {
                if !t.agree[k].compare(g[k], cpu[k]) {
                    t.mismatched[k] += 1;
                }
            }
            let (s, fast, two, p, dk) = (
                f32::from_bits(g[0]),
                f32::from_bits(g[1]),
                f32::from_bits(g[2]),
                f32::from_bits(g[3]),
                f32::from_bits(g[4]),
            );
            let mut bad = Vec::new();
            if a.is_finite() && b.is_finite() && s.is_finite() {
                // The hypotheses on the CPU's a' = s - b, on the GPU's s.
                if (s - b).is_finite() {
                    t.two += 1;
                    if !sum_exact(a, b, s, two) {
                        t.two_bad += 1;
                        bad.push("two_sum_err");
                    }
                    if zeroed(g[2], cpu[2]) {
                        t.two_zero += 1;
                    }
                }
                if b.abs() <= a.abs() {
                    t.fast += 1;
                    if !sum_exact(a, b, s, fast) {
                        t.fast_bad += 1;
                        bad.push("fast_two_sum_err");
                    }
                    if zeroed(g[1], cpu[1]) {
                        t.fast_zero += 1;
                    }
                }
            }
            if a.is_finite() && b.is_finite() && p.is_finite() && ulp_exp(a) + ulp_exp(b) >= 149
                && a.abs() < 2f32.powi(115) && b.abs() < 2f32.powi(115) && p.abs() < 2f32.powi(126)
            {
                t.dekker += 1;
                if !prod_exact(a, b, p, dk) {
                    t.dekker_bad += 1;
                    bad.push("dekker_two_prod_err");
                }
            }
            if !bad.is_empty() && t.shown < 5 {
                t.shown += 1;
                println!("  relation fails for {bad:?}: a {:08x} b {:08x}, gpu {g:08x?}, cpu {cpu:08x?}", pair[0], pair[1]);
            }
        }
    }
}

/// The GPU word is a zero of either sign and the CPU word a nonzero value that is not NaN.
fn zeroed(gpu: u32, cpu: u32) -> bool {
    gpu & 0x7fff_ffff == 0 && cpu & 0x7fff_ffff != 0 && !f32::from_bits(cpu).is_nan()
}

fn report(name: &str, t: &Tally) {
    let words: Vec<String> = NAMES.iter().zip(t.mismatched).map(|(n, m)| format!("{n} {m}")).collect();
    println!("{name}: {} pairs, GPU words that differ from the CPU: {}", t.items, words.join(", "));
    for (n, a) in KEYS.iter().zip(&t.agree) {
        println!("{}", a.line(&format!("{name} {n}")));
    }
    println!(
        "{name}: of the pairs with the hypotheses, a GPU zero where the CPU's error term is nonzero: fast_two_sum_err {}, two_sum_err {}",
        t.fast_zero, t.two_zero
    );
    println!(
        "{name} relations on the GPU: two_sum_err {} of {} pairs fail, fast_two_sum_err {} of {} pairs fail, dekker_two_prod_err {} of {} pairs fail",
        t.two_bad, t.two, t.fast_bad, t.fast, t.dekker_bad, t.dekker
    );
}

fn main() {
    if let Err(e) = f32_results::self_test() {
        fail(format!("scripts/f32_results.rs: {e}"));
    }
    let args: Vec<String> = std::env::args().collect();
    if args.len() != 3 && args.len() != 4 {
        fail("usage: two_sum WGSL_FILE VECTORS_FILE [RANDOM_COUNT]".to_string());
    }
    let function = std::fs::read_to_string(&args[1]).unwrap_or_else(|e| fail(format!("{}: {e}", args[1])));
    let count: usize = match args.get(3) {
        Some(c) => c.parse().unwrap_or_else(|_| fail(format!("not a count: {c}"))),
        None => 1 << 22,
    };
    let mut vectors = Vec::new();
    for line in std::fs::read_to_string(&args[2]).unwrap_or_else(|e| fail(format!("{}: {e}", args[2]))).lines() {
        let w: Vec<&str> = line.split_whitespace().collect();
        if w.len() != 8 {
            fail(format!("expected 8 fields: {line}"));
        }
        for f in &w[..2] {
            vectors.push(f.parse::<u32>().unwrap_or_else(|_| fail(format!("not a u32: {f}"))));
        }
    }
    let mut seed = 0x2545_f491_4f6c_dd1du64;
    let random: Vec<u32> = (0..count).flat_map(|i| random_pair(i, &mut seed)).collect();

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
    let pipeline = device.create_compute_pipeline(&wgpu::ComputePipelineDescriptor {
        label: None,
        layout: None,
        module: &module,
        entry_point: Some("main"),
        compilation_options: Default::default(),
        cache: None,
    });

    let mut failed = 0;
    for (name, input) in [("vectors", &vectors), ("random", &random)] {
        let mut t = Tally::default();
        compare(&device, &queue, &pipeline, input, &mut t);
        report(name, &t);
        failed += t.two_bad + t.fast_bad + t.dekker_bad;
    }
    if failed > 0 {
        println!("FAILED: a relation failed on the GPU's results");
        exit(1);
    }
    println!("every relation held on the GPU's results");
}
