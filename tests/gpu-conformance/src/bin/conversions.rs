// Runs the WGSL conversions of experiments/conversions (prototype/conversions.wgsl: f32 to i32
// and u32, u32 and i32 to f32, the f32 bitcast round trip, and i16 to i32 by extractBits) as
// one wgpu compute shader on the Vulkan backend, and compares every output word with the
// hand-written Rust prototype of the same experiment (prototype/conversions.rs), which follows
// the WGSL specification's rules where they are determined (round to nearest, ties to even, is
// one of the two neighbours WGSL allows for an inexact integer to float conversion).
//
// Usage: conversions WGSL_FILE VECTORS_FILE [RANDOM_COUNT]
//
// WGSL_FILE is prototype/conversions.wgsl, and VECTORS_FILE the output of `generate vectors` of
// experiments/conversions; its distinct input words are used (the boundary words of the
// experiment and its pseudo-random words). Two input sets: `vectors`, those words; `random`,
// RANDOM_COUNT words (default 4194304) from a splitmix64 sequence with a fixed seed, one in
// three made a binary32 pattern with a biased exponent in [123, 162].
//
// Each output word is classified: equal to the prototype; different where WGSL allows it (a
// float to integer conversion of a NaN or an infinity, whose value is indeterminate under
// § 15.7.6 and the Finite Math Assumption of § 15.7.2; the other neighbour of an inexact
// integer to float conversion; a bitcast round trip of a subnormal that gave a zero of the same
// sign, or of a NaN or an infinity); or mismatched. For each set and function it prints
//
//   conversions SET.FN: N inputs, M mismatched, A allowed differences
//
// and for the float to integer conversions
//
//   conversions SET.FN.nonfinite: K inputs, R equal to Rust as, Z zero
//
// (what the driver gives where WGSL leaves the value open: how often it is Rust's `as`, which
// saturates and maps a NaN to 0), then `observed FN.INPUT: OUTPUT` for the words of the
// boundary list below, FNV-1a 64 hashes of the inputs and outputs, and the first five
// mismatched words. Exit code 0 if no word is mismatched, 1 if one is, 2 on a usage or setup
// error.
#[path = "../../../../experiments/conversions/prototype/conversions.rs"]
#[allow(dead_code)]
mod proto;

use std::process::exit;

use wgpu::util::DeviceExt;

const OUT: usize = 6;
const NAMES: [&str; OUT] = ["f32_to_i32", "f32_to_u32", "u32_to_f32", "i32_to_f32", "f32_bits_roundtrip", "i16_to_i32"];
const WORKGROUP: u32 = 64;
const MAX_GROUPS_X: u32 = 1024;
const CHUNK: usize = 1 << 20;

/// Inputs whose outputs are printed: 2^31 and 2^32 (out of range), -2^31 - 256, the infinities,
/// quiet, signalling and negative NaNs, 2^24 + 1 and 2^24 + 3 (inexact to f32), u32::MAX, a
/// subnormal and -0.
const OBSERVED: [u32; 14] = [
    0x4F00_0000, 0x4F80_0000, 0xCF00_0001, 0x7F80_0000, 0xFF80_0000, 0x7FC0_0000, 0x7F80_0001,
    0xFFFF_FFFF, 0x0100_0001, 0x0100_0003, 0x7FFF_FFFF, 0x0000_0001, 0x8000_0000, 0xFFFF_8000,
];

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

/// The expected words of the prototype; `None` where the WGSL model has no value.
fn expected(w: u32) -> [Option<u32>; OUT] {
    [
        proto::f32_to_i32_wgsl(w),
        proto::f32_to_u32_wgsl(w),
        Some(proto::u32_to_f32(w)),
        Some(proto::i32_to_f32(w)),
        Some(proto::f32_bits_roundtrip(w)),
        Some(proto::i16_to_i32(w)),
    ]
}

/// The exact value of the integer input of function `k` (2: u32, 3: i32).
fn int_value(k: usize, w: u32) -> f64 {
    if k == 2 { f64::from(w) } else { f64::from(w as i32) }
}

/// Whether `got` is a difference from `want` that WGSL allows for function `k` on `w`.
fn allowed(k: usize, w: u32, got: u32, want: Option<u32>) -> bool {
    let x = f32::from_bits(w);
    match (k, want) {
        (0 | 1, None) => true,
        (2 | 3, Some(r)) => {
            // The other neighbour: adjacent to round to nearest, with the exact value between.
            let (g, rv, v) = (f32::from_bits(got), f32::from_bits(r), int_value(k, w));
            got.abs_diff(r) == 1 && (got ^ r) >> 31 == 0 && g.is_finite()
                && (f64::from(g).min(f64::from(rv)) < v && v < f64::from(g).max(f64::from(rv)))
        }
        (4, Some(_)) => {
            !x.is_finite() || (x.is_subnormal() && got == (w & 0x8000_0000))
        }
        _ => false,
    }
}

fn splitmix64(s: &mut u64) -> u64 {
    *s = s.wrapping_add(0x9e37_79b9_7f4a_7c15);
    let mut z = *s;
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}

/// `count` words from splitmix64 started at `seed`; one in three a binary32 pattern with a
/// random sign and significand and a biased exponent in [123, 162].
fn random_inputs(seed: u64, count: usize) -> Vec<u32> {
    let mut s = seed;
    (0..count)
        .map(|i| {
            let r = splitmix64(&mut s);
            let lo = r as u32;
            if i % 3 == 0 { (lo & 0x807F_FFFF) | ((123 + ((r >> 40) % 40) as u32) << 23) } else { lo }
        })
        .collect()
}

/// The compute entry: applies the six functions to the word `i` of `input`.
const ENTRY: &str = "
@group(0) @binding(0) var<storage, read> input: array<u32>;
@group(0) @binding(1) var<storage, read_write> output: array<u32>;

@compute @workgroup_size(64)
fn main(@builtin(global_invocation_id) gid: vec3<u32>, @builtin(num_workgroups) groups: vec3<u32>) {
    let i = gid.y * groups.x * 64u + gid.x;
    if i < arrayLength(&input) {
        let w = input[i];
        let o = 6u * i;
        output[o] = f32_to_i32(w);
        output[o + 1u] = f32_to_u32(w);
        output[o + 2u] = u32_to_f32(w);
        output[o + 3u] = i32_to_f32(w);
        output[o + 4u] = f32_bits_roundtrip(w);
        output[o + 5u] = i16_to_i32(w);
    }
}
";

/// Runs the pipeline on `input` (one word per item) and returns six words per item.
fn run_gpu(device: &wgpu::Device, queue: &wgpu::Queue, pipeline: &wgpu::ComputePipeline, input: &[u32]) -> Vec<u32> {
    let bytes: Vec<u8> = input.iter().flat_map(|w| w.to_le_bytes()).collect();
    let input_buf = device.create_buffer_init(&wgpu::util::BufferInitDescriptor {
        label: None,
        contents: &bytes,
        usage: wgpu::BufferUsages::STORAGE,
    });
    let items = input.len();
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
        fail("usage: conversions WGSL_FILE VECTORS_FILE [RANDOM_COUNT]".to_string());
    }
    let functions = std::fs::read_to_string(&args[1]).unwrap_or_else(|e| fail(format!("{}: {e}", args[1])));
    let vectors = std::fs::read_to_string(&args[2]).unwrap_or_else(|e| fail(format!("{}: {e}", args[2])));
    let count: usize = match args.get(3) {
        Some(c) => c.parse().unwrap_or_else(|_| fail(format!("not a count: {c}"))),
        None => 1 << 22,
    };
    let mut vector_input = Vec::new();
    for line in vectors.lines() {
        let Some(rest) = line.strip_prefix("u32_to_f32 ") else { continue };
        let word = rest.split(' ').next().unwrap_or("");
        vector_input.push(u32::from_str_radix(word, 16).unwrap_or_else(|_| fail(format!("not a word: {line}"))));
    }
    if vector_input.is_empty() {
        fail(format!("no u32_to_f32 vectors in {}", args[2]));
    }
    let random = random_inputs(0x434f_4e56_4750_5530, count);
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
        source: wgpu::ShaderSource::Wgsl(format!("{functions}\n{ENTRY}").into()),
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
        let gpu: Vec<u32> = input.chunks(CHUNK).flat_map(|c| run_gpu(&device, &queue, &pipe, c)).collect();
        let mut mismatched = [0usize; OUT];
        let mut allowed_diff = [0usize; OUT];
        let mut nonfinite = [0usize; 2];
        let mut as_equal = [0usize; 2];
        let mut zero = [0usize; 2];
        let mut first = Vec::new();
        for (i, &w) in input.iter().enumerate() {
            let want = expected(w);
            let got = &gpu[i * OUT..i * OUT + OUT];
            for k in 0..OUT {
                if want[k] == Some(got[k]) {
                } else if allowed(k, w, got[k], want[k]) {
                    allowed_diff[k] += 1;
                } else {
                    mismatched[k] += 1;
                    if first.len() < 5 {
                        first.push(format!("  {} {w:08x}: gpu {:08x}, expected {:?}", NAMES[k], got[k], want[k]));
                    }
                }
            }
            if !f32::from_bits(w).is_finite() {
                let rust = [proto::f32_to_i32_as(w), proto::f32_to_u32_as(w)];
                for k in 0..2 {
                    nonfinite[k] += 1;
                    as_equal[k] += usize::from(got[k] == rust[k]);
                    zero[k] += usize::from(got[k] == 0);
                }
            }
            if *set == "vectors" && OBSERVED.contains(&w) {
                for k in 0..OUT {
                    println!("observed {}.{w:08x}: {:08x}", NAMES[k], got[k]);
                }
            }
        }
        for k in 0..OUT {
            println!(
                "conversions {set}.{}: {} inputs, {} mismatched, {} allowed differences",
                NAMES[k],
                input.len(),
                mismatched[k],
                allowed_diff[k]
            );
        }
        for k in 0..2 {
            println!(
                "conversions {set}.{}.nonfinite: {} inputs, {} equal to Rust as, {} zero",
                NAMES[k], nonfinite[k], as_equal[k], zero[k]
            );
        }
        println!("conversions {set}: input fnv1a64 {:016x}, gpu output fnv1a64 {:016x}", fnv1a(input), fnv1a(&gpu));
        for line in &first {
            println!("{line}");
        }
        failed |= mismatched.iter().any(|&m| m != 0);
    }
    if failed {
        println!("FAILED: some GPU words differ from the prototype where WGSL determines them");
        exit(1);
    }
    println!("no GPU word differs from the prototype where WGSL determines it");
}
