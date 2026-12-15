// Runs the two forms of the wave step that experiments/storage-lowering emits, on the Vulkan
// backend through wgpu: the per-cell compute entry point over storage buffers (one interior
// cell per invocation, `generate kernel`) and the loop form (`generate loop-wesl`, a function
// over function-scope arrays, called by one invocation from an entry point that copies the
// storage buffers in and out). It compares every output value of both with the loop form in
// Rust on the CPU (`generate rust`), bit for bit up to NaN (the equality of
// scripts/f32_results.rs: the same bits on results that are not NaN, the sign of zero included;
// a NaN for a NaN whatever its bits), and on the vectors also with the values of the Lean loop
// program (`generate vectors`). For each grid and set it prints, besides the mismatches, the
// counts of that equality for the kernel and the loop form against the Rust loop form and for
// the kernel and the Rust loop form against the Lean values (`storage nN SET kernel|loop|lean:
// C results compared, N both NaN (D of them with different bits), M mismatched`). The step is
// f32 arithmetic (+, -, *): WGSL does
// not fix the rounding of these operations to round-to-nearest-even, so equal bits are what
// this run observes, not what the specification implies.
//
// Usage: storage DIR8 DIR64 [RANDOM_COUNT [STEPS]]
//
// DIR8 and DIR64 are out/default and out/n64 of experiments/storage-lowering (run its check.sh
// first): the 8 x 8 and the 64 x 64 grid. The Rust loop forms of both are compiled in from
// those directories. For each grid, two input sets of pairs (cur, prev), each run through both
// forms, one pair per submission:
//
// * vectors: the pairs of DIR/vectors.txt, whose third field the GPU values are also compared
//   with;
// * unit: RANDOM_COUNT pairs (default 4096 for 8 x 8, a 64th of it for 64 x 64) of values in
//   [-1, 1) from splitmix64.
//
// For the 8 x 8 grid the kernel without the bounds check (DIR8/wave_kernel_no_bounds.wgsl)
// is run on the vectors as a negative control: it must differ from the CPU. The 6 x 6 interior
// takes one workgroup of 8 x 8, so 28 invocations are past the grid.
//
// Last, the time of each form: STEPS (default 20) dispatches of one step, recorded in one
// command buffer and submitted at once, after one warm-up submission; the wall time from the
// submission to the end of the wait, divided by STEPS. Both forms run the same in-place steps
// (prev replaced, cur kept), and their final prev must be equal.
//
// Exit code 0 if every compared value matched and the control differed, 1 otherwise, 2 on a
// usage or setup error.
#[path = "../../../../experiments/storage-lowering/out/default/wave_loop.rs"]
mod w8;
#[path = "../../../../experiments/storage-lowering/out/n64/wave_loop.rs"]
mod w64;
#[path = "../../../../scripts/f32_results.rs"]
mod f32_results;
use f32_results::Agreement;

use std::process::exit;
use std::time::Instant;

fn fail(msg: String) -> ! {
    eprintln!("{msg}");
    exit(2);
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

/// The loop form called by one invocation on copies of the storage buffers.
fn loop_entry(n: usize) -> String {
    let cells = n * n;
    format!(
        "
@group(0) @binding(0) var<storage, read> cur_buf: array<f32, {cells}>;
@group(0) @binding(1) var<storage, read_write> prev_buf: array<f32, {cells}>;

@compute @workgroup_size(1)
fn main() {{
    var c: array<f32, {cells}>;
    var p: array<f32, {cells}>;
    for (var k = 0u; k < {cells}u; k++) {{
        c[k] = cur_buf[k];
        p[k] = prev_buf[k];
    }}
    wave_step(&c, &p);
    for (var k = 0u; k < {cells}u; k++) {{
        prev_buf[k] = p[k];
    }}
}}
"
    )
}

struct Gpu {
    device: wgpu::Device,
    queue: wgpu::Queue,
}

struct Form {
    pipeline: wgpu::ComputePipeline,
    groups: (u32, u32),
}

impl Gpu {
    fn form(&self, wgsl: &str, entry: &str, groups: (u32, u32)) -> Form {
        let module = self.device.create_shader_module(wgpu::ShaderModuleDescriptor {
            label: None,
            source: wgpu::ShaderSource::Wgsl(wgsl.into()),
        });
        let pipeline = self.device.create_compute_pipeline(&wgpu::ComputePipelineDescriptor {
            label: None,
            layout: None,
            module: &module,
            entry_point: Some(entry),
            compilation_options: Default::default(),
            cache: None,
        });
        Form { pipeline, groups }
    }

    /// `steps` dispatches of `form` on (cur, prev), in one submission; the prev left and the
    /// wall time of the submission and the wait.
    fn run(&self, form: &Form, cur: &[u32], prev: &[u32], steps: u32) -> (Vec<u32>, f64) {
        let size = (cur.len() * 4) as u64;
        let bytes = |w: &[u32]| -> Vec<u8> { w.iter().flat_map(|x| x.to_le_bytes()).collect() };
        let cur_buf = self.device.create_buffer(&wgpu::BufferDescriptor {
            label: None,
            size,
            usage: wgpu::BufferUsages::STORAGE | wgpu::BufferUsages::COPY_DST,
            mapped_at_creation: false,
        });
        let prev_buf = self.device.create_buffer(&wgpu::BufferDescriptor {
            label: None,
            size,
            usage: wgpu::BufferUsages::STORAGE | wgpu::BufferUsages::COPY_DST | wgpu::BufferUsages::COPY_SRC,
            mapped_at_creation: false,
        });
        let read_buf = self.device.create_buffer(&wgpu::BufferDescriptor {
            label: None,
            size,
            usage: wgpu::BufferUsages::MAP_READ | wgpu::BufferUsages::COPY_DST,
            mapped_at_creation: false,
        });
        self.queue.write_buffer(&cur_buf, 0, &bytes(cur));
        self.queue.write_buffer(&prev_buf, 0, &bytes(prev));
        let bind = self.device.create_bind_group(&wgpu::BindGroupDescriptor {
            label: None,
            layout: &form.pipeline.get_bind_group_layout(0),
            entries: &[
                wgpu::BindGroupEntry { binding: 0, resource: cur_buf.as_entire_binding() },
                wgpu::BindGroupEntry { binding: 1, resource: prev_buf.as_entire_binding() },
            ],
        });
        let mut encoder = self.device.create_command_encoder(&Default::default());
        for _ in 0..steps {
            let mut pass = encoder.begin_compute_pass(&Default::default());
            pass.set_pipeline(&form.pipeline);
            pass.set_bind_group(0, &bind, &[]);
            pass.dispatch_workgroups(form.groups.0, form.groups.1, 1);
        }
        encoder.copy_buffer_to_buffer(&prev_buf, 0, &read_buf, 0, size);
        let start = Instant::now();
        self.queue.submit([encoder.finish()]);
        self.device
            .poll(wgpu::PollType::Wait { submission_index: None, timeout: None })
            .unwrap_or_else(|e| fail(format!("waiting for the GPU failed: {e}")));
        let seconds = start.elapsed().as_secs_f64();
        let slice = read_buf.slice(..);
        slice.map_async(wgpu::MapMode::Read, |r| r.expect("mapping the output buffer failed"));
        self.device
            .poll(wgpu::PollType::Wait { submission_index: None, timeout: None })
            .unwrap_or_else(|e| fail(format!("waiting for the GPU failed: {e}")));
        let out: Vec<u32> = slice
            .get_mapped_range()
            .unwrap_or_else(|e| fail(format!("cannot read the output buffer: {e}")))
            .chunks_exact(4)
            .map(|c| u32::from_le_bytes(c.try_into().unwrap()))
            .collect();
        read_buf.unmap();
        (out, seconds)
    }
}

/// One step of the Rust loop form on the CPU.
fn cpu_step(n: usize, cur: &[u32], prev: &[u32]) -> Vec<u32> {
    let f = |w: &[u32]| -> Vec<f32> { w.iter().map(|&x| f32::from_bits(x)).collect() };
    let (c, mut p) = (f(cur), f(prev));
    match n {
        8 => w8::wave_step(c.as_slice().try_into().unwrap(), p.as_mut_slice().try_into().unwrap()),
        64 => w64::wave_step(c.as_slice().try_into().unwrap(), p.as_mut_slice().try_into().unwrap()),
        _ => fail(format!("no Rust loop form for n = {n}")),
    }
    p.iter().map(|x| x.to_bits()).collect()
}

fn read(path: &str) -> String {
    std::fs::read_to_string(path).unwrap_or_else(|e| fail(format!("{path}: {e}")))
}

/// The pairs (cur, prev, next) of a vectors file of an n x n grid.
fn vectors(path: &str, n: usize) -> Vec<(Vec<u32>, Vec<u32>, Vec<u32>)> {
    let text = read(path);
    let mut lines = text.lines();
    if lines.next() != Some(format!("params {n}").as_str()) {
        fail(format!("{path}: expected the header params {n}"));
    }
    let cells = n * n;
    lines
        .map(|line| {
            let w: Vec<u32> =
                line.split(' ').map(|f| f.parse().unwrap_or_else(|_| fail(format!("not a u32: {f}")))).collect();
            if w.len() != 3 * cells {
                fail(format!("{path}: expected {} fields", 3 * cells));
            }
            (w[..cells].to_vec(), w[cells..2 * cells].to_vec(), w[2 * cells..].to_vec())
        })
        .collect()
}

/// The number of values of `a` that differ from those of `b` under the equality of
/// scripts/f32_results.rs, each pair counted in `agree`.
fn mismatches(a: &[u32], b: &[u32], agree: &mut Agreement) -> usize {
    a.iter().zip(b).filter(|(x, y)| !agree.compare(**x, **y)).count()
}

fn main() {
    if let Err(e) = f32_results::self_test() {
        fail(format!("scripts/f32_results.rs: {e}"));
    }
    let args: Vec<String> = std::env::args().collect();
    if !(3..=5).contains(&args.len()) {
        fail("usage: storage DIR8 DIR64 [RANDOM_COUNT [STEPS]]".to_string());
    }
    let count: usize = args.get(3).map_or(4096, |c| c.parse().unwrap_or_else(|_| fail(format!("not a count: {c}"))));
    if count == 0 {
        fail("RANDOM_COUNT must be at least 1".to_string());
    }
    let steps: u32 = args.get(4).map_or(20, |c| c.parse().unwrap_or_else(|_| fail(format!("not a count: {c}"))));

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
    let gpu = Gpu { device, queue };

    let mut failed = false;
    for (n, dir, pairs) in [(8usize, &args[1], count), (64, &args[2], count.div_ceil(64))] {
        let cells = n * n;
        let groups = ((n as u32 - 2).div_ceil(8), (n as u32 - 2).div_ceil(8));
        let kernel = gpu.form(&read(&format!("{dir}/wave_kernel.wgsl")), "wave_step", groups);
        let looped = gpu.form(&format!("{}\n{}", read(&format!("{dir}/wave_loop.wesl")), loop_entry(n)), "main", (1, 1));
        let vec_set = vectors(&format!("{dir}/vectors.txt"), n);
        let words = random_words(0x5354_4f52 + n as u64, pairs * 2 * cells);
        let unit_set: Vec<(Vec<u32>, Vec<u32>, Vec<u32>)> = words
            .chunks_exact(2 * cells)
            .map(|w| {
                let v: Vec<u32> = w.iter().map(|&x| unit(x).to_bits()).collect();
                (v[..cells].to_vec(), v[cells..].to_vec(), Vec::new())
            })
            .collect();
        for (set, inputs) in [("vectors", &vec_set), ("unit", &unit_set)] {
            let (mut k_cpu, mut l_cpu, mut k_lean) = (0, 0, 0);
            let (mut a_kernel, mut a_loop, mut a_lean) = (Agreement::default(), Agreement::default(), Agreement::default());
            for (cur, prev, next) in inputs {
                let cpu = cpu_step(n, cur, prev);
                let (k, _) = gpu.run(&kernel, cur, prev, 1);
                let (l, _) = gpu.run(&looped, cur, prev, 1);
                k_cpu += mismatches(&k, &cpu, &mut a_kernel);
                l_cpu += mismatches(&l, &cpu, &mut a_loop);
                if !next.is_empty() {
                    k_lean += mismatches(&k, next, &mut a_lean) + mismatches(&cpu, next, &mut a_lean);
                }
            }
            println!(
                "storage n{n} {set}: {} pairs, {k_cpu} kernel mismatched, {l_cpu} loop mismatched, {k_lean} lean mismatched",
                inputs.len()
            );
            println!("{}", a_kernel.line(&format!("storage n{n} {set} kernel")));
            println!("{}", a_loop.line(&format!("storage n{n} {set} loop")));
            println!("{}", a_lean.line(&format!("storage n{n} {set} lean")));
            failed |= k_cpu + l_cpu + k_lean != 0;
        }
        if n == 8 {
            let mutant = gpu.form(&read(&format!("{dir}/wave_kernel_no_bounds.wgsl")), "wave_step", groups);
            let mut differ = 0;
            for (cur, prev, _) in &vec_set {
                let (m, _) = gpu.run(&mutant, cur, prev, 1);
                if mismatches(&m, &cpu_step(n, cur, prev), &mut Agreement::default()) != 0 {
                    differ += 1;
                }
            }
            println!("storage n{n} control: {} pairs, {differ} differ", vec_set.len());
            failed |= differ == 0;
        }
        let (cur, prev, _) = &unit_set[0];
        gpu.run(&kernel, cur, prev, 1);
        gpu.run(&looped, cur, prev, 1);
        let (k, tk) = gpu.run(&kernel, cur, prev, steps);
        let (l, tl) = gpu.run(&looped, cur, prev, steps);
        let same = mismatches(&k, &l, &mut Agreement::default());
        println!(
            "timing n{n}: {steps} steps, per-cell {:.3} ms per step, loop {:.3} ms per step, {same} mismatched",
            tk * 1e3 / steps as f64,
            tl * 1e3 / steps as f64
        );
        failed |= same != 0;
    }
    if failed {
        println!("FAILED");
        exit(1);
    }
    println!("all compared values equal, bit for bit; the control differed");
}
