// Runs the hand-written WGSL prototype of experiments/exact-sum (an exact accumulator of f32
// values in ten u32 words, reduced over invocations and workgroups and rounded once) on the
// Vulkan backend of wgpu, and compares every result word with the test vectors of the Lean
// model and with the hand-written Rust prototype on the CPU, bitwise.
//
// Usage: exact_sum WGSL_FILE VECTORS_FILE [RANDOM_LISTS]
//
// WGSL_FILE is prototype/exact_sum.wesl (plain WGSL), VECTORS_FILE the output of `generate
// vectors` (lines "n x1 .. xn = w0 .. w9 flags result", n decimal, the rest hexadecimal). Each
// list is summed by the two passes of the shader: `partial_sums` with one workgroup of 64
// invocations per chunk of `per_group` inputs, then `finish`, which merges the chunks and
// rounds. The 12 result words (ten words, flags, f32 bits) are compared. Two sets:
//
// * vectors: every list of VECTORS_FILE, each with per_group = 1 (one input per workgroup),
//   64 (one input per invocation) and the whole list (one workgroup), against the vector and
//   the Rust prototype;
// * random: RANDOM_LISTS lists (default 384) of up to 65536 inputs, a third each of random bit
//   patterns, finite values of any exponent, and values that cancel up to a few small ones,
//   from a splitmix64 sequence with a fixed seed, each with per_group = 64 and 1000, against
//   the Rust prototype.
//
// For each set it prints the number of lists, of dispatches (pairs of passes), of inputs over
// the dispatches and of mismatched dispatches, then the first five mismatches. Exit code 0 if
// every word matched, 1 if one did not, 2 on a usage or setup error.
// The prototype's exact_sum and CAPACITY are not used here.
#[allow(dead_code)]
#[path = "../../../../experiments/exact-sum/prototype/exact_sum.rs"]
mod prototype;

use std::process::exit;

use prototype::Acc;
use wgpu::util::DeviceExt;

const OUT: usize = 12;

fn fail(msg: String) -> ! {
    eprintln!("{msg}");
    exit(2);
}

fn splitmix64(s: &mut u64) -> u64 {
    *s = s.wrapping_add(0x9e37_79b9_7f4a_7c15);
    let mut z = *s;
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}

/// A finite value: random sign and fraction, biased exponent in [lo, lo + span), at most 254.
fn finite_of(r: u64, lo: u32, span: u32) -> u32 {
    let sign = (r >> 63) as u32;
    let e = (lo + ((r >> 23) % span as u64) as u32).min(254);
    (sign << 31) | (e << 23) | (r as u32 & 0x7f_ffff)
}

/// `count` lists: random bit patterns, finite values, or cancelling values, in turn.
fn random_lists(seed: u64, count: usize) -> Vec<Vec<u32>> {
    let mut s = seed;
    (0..count)
        .map(|k| {
            let r = splitmix64(&mut s);
            let n = (r % 65536 + 1) as usize;
            match k % 3 {
                0 => (0..n).map(|_| splitmix64(&mut s) as u32).collect(),
                1 => (0..n).map(|_| finite_of(splitmix64(&mut s), 0, 255)).collect(),
                _ => {
                    let big: Vec<u32> = (0..n / 2).map(|_| finite_of(splitmix64(&mut s), 150, 105)).collect();
                    let mut v = big.clone();
                    v.extend(big.iter().map(|x| x ^ 0x8000_0000));
                    v.extend((0..(r >> 32) % 3 + 1).map(|_| finite_of(splitmix64(&mut s), 0, 150)));
                    for i in (1..v.len()).rev() {
                        let j = (splitmix64(&mut s) % (i as u64 + 1)) as usize;
                        v.swap(i, j);
                    }
                    v
                }
            }
        })
        .collect()
}

/// The 12 result words of the Rust prototype on `xs`, in order.
fn cpu_words(xs: &[u32]) -> Vec<u32> {
    let mut a = Acc::ZERO;
    for &x in xs {
        a.push(f32::from_bits(x));
    }
    a.words.iter().copied().chain([a.flags, a.round().to_bits()]).collect()
}

struct Gpu {
    device: wgpu::Device,
    queue: wgpu::Queue,
    partial: wgpu::ComputePipeline,
    finish: wgpu::ComputePipeline,
    layout: wgpu::BindGroupLayout,
}

impl Gpu {
    fn storage(&self, words: &[u32], extra: wgpu::BufferUsages) -> wgpu::Buffer {
        let bytes: Vec<u8> = words.iter().flat_map(|w| w.to_le_bytes()).collect();
        self.device.create_buffer_init(&wgpu::util::BufferInitDescriptor {
            label: None,
            contents: &bytes,
            usage: wgpu::BufferUsages::STORAGE | extra,
        })
    }

    /// The 12 result words of the shader on `xs`, with chunks of `per_group` inputs.
    fn run(&self, xs: &[u32], per_group: u32) -> Vec<u32> {
        let n = xs.len() as u32;
        let groups = n.div_ceil(per_group).max(1);
        // A storage buffer may not be empty: pad the input with one word that n excludes.
        let input = if xs.is_empty() { self.storage(&[0], wgpu::BufferUsages::empty()) } else { self.storage(xs, wgpu::BufferUsages::empty()) };
        let partials = self.storage(&vec![0; 11 * groups as usize], wgpu::BufferUsages::empty());
        let result = self.storage(&[0; OUT], wgpu::BufferUsages::COPY_SRC);
        let params = [n, per_group, groups, 0u32];
        let params_bytes: Vec<u8> = params.iter().flat_map(|w| w.to_le_bytes()).collect();
        let uniform = self.device.create_buffer_init(&wgpu::util::BufferInitDescriptor {
            label: None,
            contents: &params_bytes,
            usage: wgpu::BufferUsages::UNIFORM,
        });
        let read = self.device.create_buffer(&wgpu::BufferDescriptor {
            label: None,
            size: (OUT * 4) as u64,
            usage: wgpu::BufferUsages::MAP_READ | wgpu::BufferUsages::COPY_DST,
            mapped_at_creation: false,
        });
        let bind = self.device.create_bind_group(&wgpu::BindGroupDescriptor {
            label: None,
            layout: &self.layout,
            entries: &[
                wgpu::BindGroupEntry { binding: 0, resource: input.as_entire_binding() },
                wgpu::BindGroupEntry { binding: 1, resource: partials.as_entire_binding() },
                wgpu::BindGroupEntry { binding: 2, resource: result.as_entire_binding() },
                wgpu::BindGroupEntry { binding: 3, resource: uniform.as_entire_binding() },
            ],
        });
        let mut encoder = self.device.create_command_encoder(&Default::default());
        {
            let mut pass = encoder.begin_compute_pass(&Default::default());
            pass.set_pipeline(&self.partial);
            pass.set_bind_group(0, &bind, &[]);
            pass.dispatch_workgroups(groups, 1, 1);
        }
        {
            let mut pass = encoder.begin_compute_pass(&Default::default());
            pass.set_pipeline(&self.finish);
            pass.set_bind_group(0, &bind, &[]);
            pass.dispatch_workgroups(1, 1, 1);
        }
        encoder.copy_buffer_to_buffer(&result, 0, &read, 0, (OUT * 4) as u64);
        self.queue.submit([encoder.finish()]);
        let slice = read.slice(..);
        slice.map_async(wgpu::MapMode::Read, |r| r.expect("mapping the result buffer failed"));
        self.device
            .poll(wgpu::PollType::Wait { submission_index: None, timeout: None })
            .unwrap_or_else(|e| fail(format!("waiting for the GPU failed: {e}")));
        let out: Vec<u32> = slice
            .get_mapped_range()
            .unwrap_or_else(|e| fail(format!("cannot read the result buffer: {e}")))
            .chunks_exact(4)
            .map(|c| u32::from_le_bytes(c.try_into().unwrap()))
            .collect();
        read.unmap();
        out
    }
}

fn parse_hex(w: &str) -> u32 {
    u32::from_str_radix(w, 16).unwrap_or_else(|_| fail(format!("not a hexadecimal word: {w}")))
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() != 3 && args.len() != 4 {
        fail("usage: exact_sum WGSL_FILE VECTORS_FILE [RANDOM_LISTS]".to_string());
    }
    let shader = std::fs::read_to_string(&args[1]).unwrap_or_else(|e| fail(format!("{}: {e}", args[1])));
    let vectors = std::fs::read_to_string(&args[2]).unwrap_or_else(|e| fail(format!("{}: {e}", args[2])));
    let count: usize = match args.get(3) {
        Some(c) => c.parse().unwrap_or_else(|_| fail(format!("not a count: {c}"))),
        None => 384,
    };
    let mut cases: Vec<(Vec<u32>, Vec<u32>)> = Vec::new();
    for line in vectors.lines() {
        let (left, right) = line.split_once(" = ").unwrap_or_else(|| fail(format!("not a vector: {line}")));
        let mut ws = left.split_whitespace();
        let n: usize = ws.next().and_then(|w| w.parse().ok()).unwrap_or(usize::MAX);
        let xs: Vec<u32> = ws.map(parse_hex).collect();
        let out: Vec<u32> = right.split_whitespace().map(parse_hex).collect();
        if xs.len() != n || out.len() != OUT {
            fail(format!("not a vector: {line}"));
        }
        cases.push((xs, out));
    }
    if cases.is_empty() {
        fail(format!("no vectors in {}", args[2]));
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
    let module = device.create_shader_module(wgpu::ShaderModuleDescriptor {
        label: None,
        source: wgpu::ShaderSource::Wgsl(shader.into()),
    });
    let storage = |binding: u32, read_only: bool| wgpu::BindGroupLayoutEntry {
        binding,
        visibility: wgpu::ShaderStages::COMPUTE,
        ty: wgpu::BindingType::Buffer {
            ty: wgpu::BufferBindingType::Storage { read_only },
            has_dynamic_offset: false,
            min_binding_size: None,
        },
        count: None,
    };
    let layout = device.create_bind_group_layout(&wgpu::BindGroupLayoutDescriptor {
        label: None,
        entries: &[
            storage(0, true),
            storage(1, false),
            storage(2, false),
            wgpu::BindGroupLayoutEntry {
                binding: 3,
                visibility: wgpu::ShaderStages::COMPUTE,
                ty: wgpu::BindingType::Buffer {
                    ty: wgpu::BufferBindingType::Uniform,
                    has_dynamic_offset: false,
                    min_binding_size: None,
                },
                count: None,
            },
        ],
    });
    let pipeline_layout = device.create_pipeline_layout(&wgpu::PipelineLayoutDescriptor {
        label: None,
        bind_group_layouts: &[Some(&layout)],
        immediate_size: 0,
    });
    let pipeline = |entry: &str| {
        device.create_compute_pipeline(&wgpu::ComputePipelineDescriptor {
            label: None,
            layout: Some(&pipeline_layout),
            module: &module,
            entry_point: Some(entry),
            compilation_options: Default::default(),
            cache: None,
        })
    };
    let partial = pipeline("partial_sums");
    let finish = pipeline("finish");
    let gpu = Gpu { device, queue, partial, finish, layout };

    let mut failed = false;
    // vectors: against the Lean vector and the Rust prototype.
    let (mut dispatches, mut inputs, mut mismatched) = (0usize, 0usize, 0usize);
    for (xs, want) in &cases {
        let cpu = cpu_words(xs);
        for per_group in [1u32, 64, (xs.len() as u32).max(1)] {
            let got = gpu.run(xs, per_group);
            dispatches += 1;
            inputs += xs.len();
            if got != *want || cpu != *want {
                mismatched += 1;
                if mismatched <= 5 {
                    println!("  vectors: {} inputs, per_group {per_group}: gpu {got:08x?}, cpu {cpu:08x?}, vector {want:08x?}", xs.len());
                }
            }
        }
    }
    println!("exact_sum vectors: {} lists, {dispatches} dispatches, {inputs} inputs, {mismatched} mismatched", cases.len());
    failed |= mismatched != 0;

    // random: against the Rust prototype.
    let lists = random_lists(0x4558_4143_5453_554d, count);
    let (mut dispatches, mut inputs, mut mismatched) = (0usize, 0usize, 0usize);
    for xs in &lists {
        let cpu = cpu_words(xs);
        for per_group in [64u32, 1000] {
            let got = gpu.run(xs, per_group);
            dispatches += 1;
            inputs += xs.len();
            if got != cpu {
                mismatched += 1;
                if mismatched <= 5 {
                    println!("  random: {} inputs, per_group {per_group}: gpu {got:08x?}, cpu {cpu:08x?}", xs.len());
                }
            }
        }
    }
    println!("exact_sum random: {} lists, {dispatches} dispatches, {inputs} inputs, {mismatched} mismatched", lists.len());
    failed |= mismatched != 0;

    if failed {
        println!("FAILED: some GPU words differ from the vectors or from the CPU");
        exit(1);
    }
    println!("all GPU words equal to the vectors and to the CPU");
}
