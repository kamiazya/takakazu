// Runs each function of the WESL package evident_kernels (crates/evident-kernels) as a wgpu
// compute shader on the Vulkan backend, and compares every output word with the Rust
// module of the same crate on the same inputs.
//
// Usage: gpu-conformance [RANDOM_COUNT [SHADER_DIR]]
//
// Each entry in SHADER_DIR (default: shaders/ of this experiment) imports one function from the package and applies it to every
// input item. The entry is linked with the wesl compiler through
// evident_kernels::shaders::PACKAGE, as a consumer of the crate would link it, and the
// linked WGSL is passed to wgpu. Two input sets are run for each function:
//
// * vectors: the inputs of the CPU tests of the per-model experiments. xorshift32_step:
//   the 1024 states from seeds 1, 42 and 0xdeadbeef whose steps are the reference
//   sequences, and 0, 0xffffffff, 0x80000000. Chip word and state32: the seeds of
//   `generate vectors` of experiments/chip-word (6 edge cases and 1000 xorshift32-spread
//   seeds). xoshiro128pp_output: the pairs of `generate vectors` of
//   experiments/xoshiro128-output (8 known values and edge cases and 1000 xorshift32-spread
//   pairs); xoshiro128ss_output: the first word of each of those pairs. CRC: the inputs of
//   `generate vectors` of experiments/crc16 (6 edge cases and 1000 xorshift32-spread
//   pairs). The documented known values of the chip word, the xoshiro128 outputs and the
//   CRC are also checked against the Rust module.
// * random: RANDOM_COUNT items (default 4194304) of words from splitmix64 with a fixed
//   seed, different for each function.
//
// Prints the adapter, then for each function and set the number of items, the number of
// mismatched words and FNV-1a 64 hashes of the input and output words. Exit code 0 if
// every word matched, 1 if one did not, 2 on a usage or setup error.
use std::path::{Path, PathBuf};
use std::process::exit;

use evident_kernels::checksum::crc16_ccitt_false::crc16_ccitt_false_magic_id;
use evident_kernels::random::chip_word::{xorshift32_chip_word, xorshift32_state32};
use evident_kernels::random::xorshift32::xorshift32_step;
use evident_kernels::random::xoshiro128_output::{xoshiro128pp_output, xoshiro128ss_output};
use wgpu::util::DeviceExt;

/// A function of the package: its name (also the entry file stem), the number of input
/// words per item, and the Rust function of the crate on one item.
struct Kernel {
    name: &'static str,
    arity: usize,
    rust: fn(&[u32]) -> u32,
}

const KERNELS: [Kernel; 6] = [
    Kernel { name: "xorshift32_step", arity: 1, rust: |a| xorshift32_step(a[0]) },
    Kernel { name: "xorshift32_chip_word", arity: 1, rust: |a| xorshift32_chip_word(a[0]) },
    Kernel { name: "xorshift32_state32", arity: 1, rust: |a| xorshift32_state32(a[0]) },
    Kernel { name: "crc16_ccitt_false_magic_id", arity: 2, rust: |a| crc16_ccitt_false_magic_id(a[0], a[1]) },
    Kernel { name: "xoshiro128pp_output", arity: 2, rust: |a| xoshiro128pp_output(a[0], a[1]) },
    Kernel { name: "xoshiro128ss_output", arity: 1, rust: |a| xoshiro128ss_output(a[0]) },
];

const WORKGROUP: u32 = 64;
const MAX_GROUPS_X: u32 = 1024;

fn fail(msg: String) -> ! {
    eprintln!("{msg}");
    exit(2);
}

/// The xorshift32 step used only to spread inputs, as in the vector generators of the
/// per-model experiments (`IntegerPrng.step`).
fn spread(x: u32) -> u32 {
    let x = x ^ (x << 13);
    let x = x ^ (x >> 17);
    x ^ (x << 5)
}

/// experiments/xoshiro128-output: vectorInputs, as pairs (a, b).
fn xoshiro_pairs() -> Vec<[u32; 2]> {
    let mut v = vec![
        [1, 4],
        [2, 0],
        [0x9e37_79b9, 0x7f4a_7c15],
        [0, 0],
        [0xffff_ffff, 0xffff_ffff],
        [0x8000_0000, 0x8000_0000],
        [0xffff_ffff, 1],
        [0x3333_3333, 0xcccc_cccd],
    ];
    let mut x = 0x2545_f491u32;
    for _ in 0..1000 {
        let a = spread(x);
        let b = spread(a);
        v.push([a, b]);
        x = b;
    }
    v
}

/// The input words of the vectors set of a function.
fn vectors(name: &str) -> Vec<u32> {
    match name {
        "xorshift32_step" => {
            let mut v = Vec::new();
            for seed in [1u32, 42, 0xdead_beef] {
                let mut x = seed;
                for _ in 0..1024 {
                    v.push(x);
                    x = spread(x);
                }
            }
            v.extend([0, 0xffff_ffff, 0x8000_0000]);
            v
        }
        "xorshift32_chip_word" | "xorshift32_state32" => {
            // experiments/chip-word: vectorSeeds.
            let mut v = vec![0xd597_6a94, 0xb663_51fb, 0, 1, 0xffff_ffff, 0x8000_0000];
            let mut x = 0x1234_5678u32;
            for _ in 0..1000 {
                x = spread(x);
                v.push(x);
            }
            v
        }
        "xoshiro128pp_output" => xoshiro_pairs().concat(),
        "xoshiro128ss_output" => xoshiro_pairs().iter().map(|p| p[0]).collect(),
        "crc16_ccitt_false_magic_id" => {
            // experiments/crc16: vectorInputs, flattened as magic, id.
            let mut v = vec![
                0x524B, 0x0000_0001, 0, 0, 0xFFFF, 0xFFFF_FFFF, 0x1234, 0x5678_9ABC,
                0xFFFF_0000, 0, 0xDEAD_524B, 0x8000_0000,
            ];
            let mut x = 1u32;
            for _ in 0..1000 {
                let a = spread(x);
                let b = spread(a);
                v.extend([a, b]);
                x = b;
            }
            v
        }
        _ => unreachable!(),
    }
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

fn fnv1a(words: &[u32]) -> u64 {
    let mut h = 0xcbf2_9ce4_8422_2325u64;
    for w in words {
        for b in w.to_le_bytes() {
            h = (h ^ b as u64).wrapping_mul(0x0000_0100_0000_01b3);
        }
    }
    h
}

/// Runs the linked WGSL of an entry on `input` and returns one output word per item.
fn run_gpu(device: &wgpu::Device, queue: &wgpu::Queue, wgsl: &str, input: &[u32], items: usize) -> Vec<u32> {
    let module = device.create_shader_module(wgpu::ShaderModuleDescriptor {
        label: None,
        source: wgpu::ShaderSource::Wgsl(wgsl.into()),
    });
    let pipeline = device.create_compute_pipeline(&wgpu::ComputePipelineDescriptor {
        label: None,
        layout: None,
        module: &module,
        entry_point: Some("main"),
        compilation_options: Default::default(),
        cache: None,
    });
    let bytes: Vec<u8> = input.iter().flat_map(|w| w.to_le_bytes()).collect();
    let input_buf = device.create_buffer_init(&wgpu::util::BufferInitDescriptor {
        label: None,
        contents: &bytes,
        usage: wgpu::BufferUsages::STORAGE,
    });
    let size = (items * 4) as u64;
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
        pass.set_pipeline(&pipeline);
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
    if args.len() > 3 {
        fail("usage: gpu-conformance [RANDOM_COUNT [SHADER_DIR]]".to_string());
    }
    let random_count: usize = match args.get(1) {
        None => 1 << 22,
        Some(a) => a.parse().unwrap_or_else(|_| fail(format!("not a count: {a}"))),
    };
    let shaders = match args.get(2) {
        None => Path::new(env!("CARGO_MANIFEST_DIR")).join("shaders"),
        Some(d) => PathBuf::from(d),
    };

    // Known values documented by the per-model experiments, on the Rust module.
    let known = [
        (xorshift32_chip_word(0xd597_6a94), 0x5b8e_e2c9u32, "chip word of 0xd5976a94"),
        (xorshift32_state32(0xd597_6a94), 0xb663_51fb, "state32 of 0xd5976a94"),
        (xorshift32_chip_word(0xb663_51fb), 0x4164_8457, "chip word of 0xb66351fb"),
        (xoshiro128pp_output(1, 4), 0x281, "xoshiro128++ of s0 = 1, s3 = 4"),
        (xoshiro128ss_output(2), 0x2d00, "xoshiro128** of s1 = 2"),
        (xoshiro128pp_output(0x9e37_79b9, 0x7f4a_7c15), 0x5f32_60c7, "xoshiro128++ of s0 = 0x9e3779b9, s3 = 0x7f4a7c15"),
        (xoshiro128ss_output(0x9e37_79b9), 0xe032_c2e3, "xoshiro128** of s1 = 0x9e3779b9"),
        (crc16_ccitt_false_magic_id(0x524B, 1), 0x1872, "CRC of magic 0x524B, id 1"),
    ];
    for (got, want, what) in known {
        if got != want {
            println!("known value: {what}: Rust gives {got:#010x}, expected {want:#010x}");
            exit(1);
        }
    }
    println!("known values on the Rust module: {} matched", known.len());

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
    let mut limits = wgpu::Limits::default();
    let needed = (random_count * 2 * 4) as u64;
    limits.max_storage_buffer_binding_size = limits.max_storage_buffer_binding_size.max(needed);
    limits.max_buffer_size = limits.max_buffer_size.max(needed);
    let (device, queue) = pollster::block_on(adapter.request_device(&wgpu::DeviceDescriptor {
        required_limits: limits,
        ..Default::default()
    }))
    .unwrap_or_else(|e| fail(format!("cannot create the device: {e}")));

    let mut failed = false;
    for (k, kernel) in KERNELS.iter().enumerate() {
        let entry = shaders.join(format!("{}.wesl", kernel.name));
        let mut options = wesl::CompileOptions::default();
        options.dependencies = vec![&evident_kernels::shaders::PACKAGE];
        let wgsl = wesl::Compiler::new(options)
            .compile(&entry)
            .unwrap_or_else(|e| fail(format!("{}: wesl failed to link:\n{e}", entry.display())))
            .to_string();
        let sets = [
            ("vectors", vectors(kernel.name)),
            ("random", random_words(0x7a6b_0000 + k as u64, random_count * kernel.arity)),
        ];
        for (set, input) in sets {
            let items = input.len() / kernel.arity;
            let gpu = run_gpu(&device, &queue, &wgsl, &input, items);
            let cpu: Vec<u32> = input.chunks_exact(kernel.arity).map(kernel.rust).collect();
            let mismatched: Vec<usize> = (0..items).filter(|&i| gpu[i] != cpu[i]).collect();
            println!(
                "{} {set}: {items} items, {} mismatched words, input fnv1a64 {:016x}, rust output fnv1a64 {:016x}, gpu output fnv1a64 {:016x}",
                kernel.name,
                mismatched.len(),
                fnv1a(&input),
                fnv1a(&cpu),
                fnv1a(&gpu)
            );
            for &i in mismatched.iter().take(5) {
                let item = &input[i * kernel.arity..(i + 1) * kernel.arity];
                println!("  item {i}: input {item:08x?}: gpu {:08x}, rust {:08x}", gpu[i], cpu[i]);
            }
            failed |= !mismatched.is_empty();
        }
    }
    if failed {
        println!("FAILED: some GPU output words differ from the Rust module");
        exit(1);
    }
    println!("all GPU output words equal the Rust module");
}
