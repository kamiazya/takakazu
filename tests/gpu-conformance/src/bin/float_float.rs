// Runs the WGSL functions emitted by experiments/float-float (ff_add_hi, ff_add_lo, ff_mul_hi and
// ff_mul_lo, float-float addition and multiplication with Dekker's TwoProd) as one wgpu compute
// shader on the Vulkan backend, compares every output word with the emitted Rust functions on
// the CPU, and checks on the GPU's own results the bounds that experiments/float-float proves
// for IEEE 754 binary32 with round-to-nearest-even: for normalized operands with
// |xh| + |yh| <= 2^125, the sum is normalized and within 2^-45 relative of the exact sum
// (FloatFloat.add_error); for normalized operands with 2^-100 <= |xh * yh| <= 2^120,
// |xh|, |yh| < 2^115 and |xh * yh| < 2^126, the product is normalized and within 2^-44 relative
// of the exact product (FloatFloat.mulDekker_error_of_exact, on the domain where Dekker's TwoProd
// is tested on the CPU).
//
// Usage: float_float WGSL_FILE VECTORS_FILE [RANDOM_COUNT]
//
// WGSL_FILE is the emitted WESL (plain WGSL), or a copy of it changed by run-float-float.sh; it
// may read the module-scope `ff_guard`, a u32 that the entry sets from a buffer holding 0.
// VECTORS_FILE is the output of `generate vectors` of experiments/float-float (lines of ten
// decimal bit patterns; only the first four, xh xl yh yl, are used). Each item is (xh, xl, yh,
// yl); the entry writes four words per item: ff_add_hi, ff_add_lo, ff_mul_hi, ff_mul_lo. Two
// input sets:
//
// * vectors: the inputs of VECTORS_FILE;
// * random: RANDOM_COUNT inputs (default 4194304) from a splitmix64 sequence with a fixed seed, in
//   the four kinds of `generate vectors`.
//
// For each set it prints the number of items, the number of GPU output words that differ from
// the CPU for each output under the equality of scripts/f32_results.rs (the same bits on results
// that are not NaN, the sign of zero included; a NaN for a NaN whatever its bits), the counts of
// that equality for each output (`SET OUTPUT: C results compared, N both NaN (D of them with
// different bits), M mismatched`), the number of inputs with the hypotheses of each bound and the
// number of them on which the GPU's result fails it (not normalized, or beyond the bound, checked
// exactly in 640-bit integer arithmetic), and the number of those inputs on which the GPU's low
// part is a zero where the CPU's is not. Exit code 0 if every bound held on the GPU's results, 1
// if one did not, 2 on a usage or setup error.
#[path = "../../../../experiments/float-float/out/float_float.rs"]
mod generated;
#[path = "../../../../scripts/f32_results.rs"]
mod f32_results;
use f32_results::Agreement;

use std::cmp::Ordering;
use std::process::exit;

use generated::*;
use wgpu::util::DeviceExt;

const IN: usize = 4;
const OUT: usize = 4;
const WORKGROUP: u32 = 64;
const MAX_GROUPS_X: u32 = 1024;
const CHUNK: usize = 1 << 20;

const ENTRY: &str = "
@group(0) @binding(0) var<storage, read> input: array<u32>;
@group(0) @binding(1) var<storage, read_write> output: array<u32>;
@group(0) @binding(2) var<storage, read> guard: array<u32>;
var<private> ff_guard: u32;

@compute @workgroup_size(64)
fn main(@builtin(global_invocation_id) gid: vec3<u32>, @builtin(num_workgroups) groups: vec3<u32>) {
    ff_guard = guard[0];
    let i = gid.y * groups.x * 64u + gid.x;
    if i < arrayLength(&input) / 4u {
        let xh = bitcast<f32>(input[4u * i]);
        let xl = bitcast<f32>(input[4u * i + 1u]);
        let yh = bitcast<f32>(input[4u * i + 2u]);
        let yl = bitcast<f32>(input[4u * i + 3u]);
        let o = 4u * i;
        output[o] = bitcast<u32>(ff_add_hi(xh, xl, yh, yl));
        output[o + 1u] = bitcast<u32>(ff_add_lo(xh, xl, yh, yl));
        output[o + 2u] = bitcast<u32>(ff_mul_hi(xh, xl, yh, yl));
        output[o + 3u] = bitcast<u32>(ff_mul_lo(xh, xl, yh, yl));
    }
}
";

const NAMES: [&str; OUT] = ["ff_add_hi", "ff_add_lo", "ff_mul_hi", "ff_mul_lo"];

fn fail(msg: String) -> ! {
    eprintln!("{msg}");
    exit(2);
}

const LIMBS: usize = 10;

/// A signed integer below 2^640 in magnitude: sign and magnitude, least significant limb first.
#[derive(Clone, Copy)]
struct Int {
    neg: bool,
    mag: [u64; LIMBS],
}

fn cmp_mag(a: &[u64; LIMBS], b: &[u64; LIMBS]) -> Ordering {
    for i in (0..LIMBS).rev() {
        match a[i].cmp(&b[i]) {
            Ordering::Equal => continue,
            o => return o,
        }
    }
    Ordering::Equal
}

fn add_mag(a: &[u64; LIMBS], b: &[u64; LIMBS]) -> [u64; LIMBS] {
    let mut r = [0u64; LIMBS];
    let mut carry = 0u64;
    for i in 0..LIMBS {
        let (v1, c1) = a[i].overflowing_add(b[i]);
        let (v2, c2) = v1.overflowing_add(carry);
        r[i] = v2;
        carry = (c1 as u64) + (c2 as u64);
    }
    r
}

fn sub_mag(a: &[u64; LIMBS], b: &[u64; LIMBS]) -> [u64; LIMBS] {
    let mut r = [0u64; LIMBS];
    let mut borrow = 0u64;
    for i in 0..LIMBS {
        let (v1, b1) = a[i].overflowing_sub(b[i]);
        let (v2, b2) = v1.overflowing_sub(borrow);
        r[i] = v2;
        borrow = (b1 | b2) as u64;
    }
    r
}

impl Int {
    fn of(neg: bool, m: u128, k: u32) -> Int {
        let mut mag = [0u64; LIMBS];
        let (i, off) = ((k / 64) as usize, k % 64);
        let lo = m << off;
        let hi = if off == 0 { 0 } else { m >> (128 - off) };
        mag[i] = lo as u64;
        if i + 1 < LIMBS {
            mag[i + 1] = (lo >> 64) as u64;
        }
        if i + 2 < LIMBS {
            mag[i + 2] = hi as u64;
        }
        Int { neg, mag }
    }

    fn f32(x: f32, shift: u32) -> Int {
        let b = x.to_bits();
        let e = (b >> 23) & 0xFF;
        let t = (b & 0x7F_FFFF) as u128;
        let neg = b >> 31 == 1;
        if e == 0 { Int::of(neg, t, shift) } else { Int::of(neg, t | 0x80_0000, e - 1 + shift) }
    }

    fn add(&self, o: &Int) -> Int {
        if self.neg == o.neg {
            Int { neg: self.neg, mag: add_mag(&self.mag, &o.mag) }
        } else if cmp_mag(&self.mag, &o.mag) != Ordering::Less {
            Int { neg: self.neg, mag: sub_mag(&self.mag, &o.mag) }
        } else {
            Int { neg: o.neg, mag: sub_mag(&o.mag, &self.mag) }
        }
    }

    fn sub(&self, o: &Int) -> Int {
        self.add(&Int { neg: !o.neg, mag: o.mag })
    }

    fn mul(&self, o: &Int) -> Int {
        let mut acc = [0u64; 2 * LIMBS];
        for i in 0..LIMBS {
            let mut carry = 0u128;
            for j in 0..LIMBS {
                let t = (self.mag[i] as u128) * (o.mag[j] as u128) + acc[i + j] as u128 + carry;
                acc[i + j] = t as u64;
                carry = t >> 64;
            }
            acc[i + LIMBS] = carry as u64;
        }
        let mut r = [0u64; LIMBS];
        r.copy_from_slice(&acc[..LIMBS]);
        Int { neg: self.neg != o.neg, mag: r }
    }

    fn shl(&self, k: u32) -> Int {
        let mut r = [0u64; LIMBS];
        let (w, b) = ((k / 64) as usize, k % 64);
        for i in (w..LIMBS).rev() {
            let lo = self.mag[i - w] << b;
            let carry = if b == 0 || i - w == 0 { 0 } else { self.mag[i - w - 1] >> (64 - b) };
            r[i] = lo | carry;
        }
        Int { neg: self.neg, mag: r }
    }
}

fn within(k: u32, z: &Int, s: &Int) -> bool {
    cmp_mag(&z.sub(s).shl(k).mag, &s.mag) != Ordering::Greater
}

fn pair(h: f32, l: f32) -> Int {
    Int::f32(h, 0).add(&Int::f32(l, 0))
}

fn normalized(h: f32, l: f32) -> bool {
    h.is_finite() && l.is_finite() && (h + l).is_finite() && h + l == h
}

/// The GPU word is a zero of either sign and the CPU word a nonzero value that is not NaN.
fn zeroed(gpu: u32, cpu: u32) -> bool {
    gpu & 0x7fff_ffff == 0 && cpu & 0x7fff_ffff != 0 && !f32::from_bits(cpu).is_nan()
}

fn splitmix64(s: &mut u64) -> u64 {
    *s = s.wrapping_add(0x9e37_79b9_7f4a_7c15);
    let mut z = *s;
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}

fn with_exp(r: u32, e: u32) -> f32 {
    f32::from_bits((r & 0x807F_FFFF) | (e << 23))
}

fn two_sum(a: f32, b: f32) -> (f32, f32) {
    let s = a + b;
    let ap = s - b;
    let bp = s - ap;
    (s, (a - ap) + (b - bp))
}

/// Inputs in the four kinds of `generate vectors` of experiments/float-float.
fn random_input(i: usize, seed: &mut u64) -> [u32; 4] {
    let r = splitmix64(seed);
    let (r1, r2) = (r as u32, (r >> 32) as u32);
    let r = splitmix64(seed);
    let (r3, r4) = (r as u32, (r >> 32) as u32);
    let r5 = splitmix64(seed) as u32;
    let ea = 50 + ((r5 >> 23) & 0xFF) % 150;
    let eb = (ea + r5 % 11).saturating_sub(5);
    let lo = |r: u32, e: u32| with_exp(r, e.saturating_sub(24 + r5 % 20));
    let (x, y) = match i % 4 {
        0 => (two_sum(with_exp(r1, ea), lo(r2, ea)), two_sum(with_exp(r3, eb), lo(r4, eb))),
        1 => {
            let a = with_exp(r1, ea);
            (two_sum(a, lo(r2, ea)), two_sum(f32::from_bits((a.to_bits() ^ 0x8000_0000) ^ (r3 & 0x3FF)), lo(r4, ea)))
        }
        2 => {
            let (e1, e2) = (64 + r5 % 126, 64 + (r5 >> 8) % 126);
            (two_sum(with_exp(r1, e1), lo(r2, e1)), two_sum(with_exp(r3, e2), lo(r4, e2)))
        }
        _ => (two_sum(f32::from_bits(r1), f32::from_bits(r2)), two_sum(f32::from_bits(r3), f32::from_bits(r4))),
    };
    [x.0.to_bits(), x.1.to_bits(), y.0.to_bits(), y.1.to_bits()]
}

fn run_gpu(device: &wgpu::Device, queue: &wgpu::Queue, pipeline: &wgpu::ComputePipeline, input: &[u32]) -> Vec<u32> {
    let bytes: Vec<u8> = input.iter().flat_map(|w| w.to_le_bytes()).collect();
    let input_buf = device.create_buffer_init(&wgpu::util::BufferInitDescriptor {
        label: None,
        contents: &bytes,
        usage: wgpu::BufferUsages::STORAGE,
    });
    let guard_buf = device.create_buffer_init(&wgpu::util::BufferInitDescriptor {
        label: None,
        contents: &0u32.to_le_bytes(),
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
            wgpu::BindGroupEntry { binding: 2, resource: guard_buf.as_entire_binding() },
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
    add: u64,
    add_bad: u64,
    add_zero: u64,
    mul: u64,
    mul_bad: u64,
    mul_zero: u64,
    shown: u64,
}

fn compare(device: &wgpu::Device, queue: &wgpu::Queue, pipeline: &wgpu::ComputePipeline, input: &[u32], t: &mut Tally) {
    let two125 = Int::of(false, 1, 125 + 149);
    for chunk in input.chunks(CHUNK * IN) {
        let gpu = run_gpu(device, queue, pipeline, chunk);
        for (i, w) in chunk.chunks_exact(IN).enumerate() {
            let [xh, xl, yh, yl] = [w[0], w[1], w[2], w[3]].map(f32::from_bits);
            let cpu = [
                ff_add_hi(xh, xl, yh, yl).to_bits(),
                ff_add_lo(xh, xl, yh, yl).to_bits(),
                ff_mul_hi(xh, xl, yh, yl).to_bits(),
                ff_mul_lo(xh, xl, yh, yl).to_bits(),
            ];
            let g = &gpu[OUT * i..OUT * (i + 1)];
            t.items += 1;
            for k in 0..OUT {
                if !t.agree[k].compare(g[k], cpu[k]) {
                    t.mismatched[k] += 1;
                }
            }
            if !(normalized(xh, xl) && normalized(yh, yl)) {
                continue;
            }
            let (x, y) = (pair(xh, xl), pair(yh, yl));
            let [ah, al, mh, ml] = [g[0], g[1], g[2], g[3]].map(f32::from_bits);
            let mut bad = Vec::new();
            let hs = Int::f32(xh.abs(), 0).add(&Int::f32(yh.abs(), 0));
            if cmp_mag(&hs.mag, &two125.mag) != Ordering::Greater {
                t.add += 1;
                if !(normalized(ah, al) && within(45, &pair(ah, al), &x.add(&y))) {
                    t.add_bad += 1;
                    bad.push("add");
                }
                if zeroed(g[1], cpu[1]) {
                    t.add_zero += 1;
                }
            }
            let p = (xh as f64 * yh as f64).abs();
            if p >= 2f64.powi(-100) && p <= 2f64.powi(120) && xh.abs() < 2f32.powi(115) && yh.abs() < 2f32.powi(115)
                && p < 2f64.powi(126)
            {
                t.mul += 1;
                if !(normalized(mh, ml) && within(44, &pair(mh, ml).shl(149), &x.mul(&y))) {
                    t.mul_bad += 1;
                    bad.push("mul");
                }
                if zeroed(g[3], cpu[3]) {
                    t.mul_zero += 1;
                }
            }
            if !bad.is_empty() && t.shown < 5 {
                t.shown += 1;
                println!("  bound fails for {bad:?}: input {w:08x?}, gpu {g:08x?}, cpu {cpu:08x?}");
            }
        }
    }
}

fn report(name: &str, t: &Tally) {
    let words: Vec<String> = NAMES.iter().zip(t.mismatched).map(|(n, m)| format!("{n} {m}")).collect();
    println!("{name}: {} inputs, GPU words that differ from the CPU: {}", t.items, words.join(", "));
    for (n, a) in NAMES.iter().zip(&t.agree) {
        println!("{}", a.line(&format!("{name} {n}")));
    }
    println!(
        "{name} bounds on the GPU: add {} of {} inputs fail, mul {} of {} inputs fail",
        t.add_bad, t.add, t.mul_bad, t.mul
    );
    println!(
        "{name}: of the inputs with the hypotheses, a GPU zero where the CPU's low part is nonzero: add {}, mul {}",
        t.add_zero, t.mul_zero
    );
}

fn main() {
    if let Err(e) = f32_results::self_test() {
        fail(format!("scripts/f32_results.rs: {e}"));
    }
    let args: Vec<String> = std::env::args().collect();
    if args.len() != 3 && args.len() != 4 {
        fail("usage: float_float WGSL_FILE VECTORS_FILE [RANDOM_COUNT]".to_string());
    }
    let functions = std::fs::read_to_string(&args[1]).unwrap_or_else(|e| fail(format!("{}: {e}", args[1])));
    let count: usize = match args.get(3) {
        Some(c) => c.parse().unwrap_or_else(|_| fail(format!("not a count: {c}"))),
        None => 1 << 22,
    };
    let mut vectors = Vec::new();
    for line in std::fs::read_to_string(&args[2]).unwrap_or_else(|e| fail(format!("{}: {e}", args[2]))).lines() {
        let w: Vec<&str> = line.split_whitespace().collect();
        if w.len() != 10 {
            fail(format!("expected 10 fields: {line}"));
        }
        for f in &w[..4] {
            vectors.push(f.parse::<u32>().unwrap_or_else(|_| fail(format!("not a u32: {f}"))));
        }
    }
    let mut seed = 0x5eed_f10a_7f10_a7u64;
    let random: Vec<u32> = (0..count).flat_map(|i| random_input(i, &mut seed)).collect();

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
        failed += t.add_bad + t.mul_bad;
    }
    if failed > 0 {
        println!("FAILED: a bound failed on the GPU's results");
        exit(1);
    }
    println!("every bound held on the GPU's results");
}
