// Runs the per-cell entry points with a uniform binding that experiments/storage-lowering
// generates (`generate uniform-kernel`, the wave step with the coefficients a, b, d as f32
// members of the struct Params, and `generate uniform-gather`, the gather with s: f32 and
// k: u32), unedited, on the Vulkan backend through wgpu, and compares the array that each
// dispatch leaves with the result of the Lean program in the vectors of `generate
// uniform-vectors` and `generate uniform-gather-vectors`. The run is pre-registered in
// experiments/storage-lowering/PREREGISTRATION-uniform-gpu.md.
//
// Usage: storage_uniform WAVE_WGSL GATHER_WGSL WAVE_VECTORS GATHER_VECTORS
//
// Bindings: @group(0) @binding(0) the read array (cur or src), @binding(1) the written array
// (prev or dst), each a storage buffer of exactly its length, and @binding(2) the uniform buffer.
// The uniform buffer holds parameter i, the bits of its f32 or u32 value, as a 32-bit
// little-endian word at byte offset 4 i, padded with zero words to a multiple of 16 bytes (a
// choice of this host; the layout is the assumption uniform_layout_faithful). One dispatch per
// vector: one workgroup of 8 x 8 for the wave step on 8 x 8 cells, one workgroup of 64 for the
// gather, the dispatches of the theorems' applications. Before each, both arrays and the uniform
// buffer are written; after it, every cell of the written array is read back.
//
// A vector is compared when every f32 value it involves is zero or a normal finite value (the
// coefficients or s, every input cell, every cell of the Lean result; k is a u32): WGSL lets an
// implementation give an indeterminate value for a NaN or an infinity and flush subnormal values
// (§ 15.7.2), so the other vectors are not compared. Their cells must have the bits of the Lean
// result. This is stricter than WGSL on zeros: § 15.7.2 also lets an implementation ignore the
// sign of a zero (Evidentc/Target/Wgsl.lean), so a -0 where the program gives +0 (or the other
// way) is allowed by WGSL but fails this comparison; the sign of zero is observed on this
// driver, not required. The filter looks at the inputs and the results, not at intermediate
// values; in the compared vectors of the record no intermediate value is subnormal. The other vectors are run and counted: those whose array equals the Lean
// result under the equality of scripts/f32_results.rs (the same bits where neither is a NaN, a
// NaN for a NaN).
//
// Per wave set and for the gather it prints `uniform GROUP: V vectors, C compared, M mismatched,
// D compared differ, O other, I other identical` (M values, D vectors), then the counts of that
// equality on the values of the compared and of the other vectors (`uniform GROUP compared
// values: ...`, `uniform GROUP other values: ...`). Exit code 1 when a value of a compared vector
// mismatched, or when the gather or a wave set whose coefficients are zero or normal has no
// compared vector; 2 on a usage or setup error (wgpu rejecting a module or a binding included);
// 0 otherwise.
#[path = "../../../../scripts/f32_results.rs"]
mod f32_results;
use f32_results::Agreement;

use std::process::exit;
use std::sync::Arc;

const WAVE_CELLS: usize = 64;
const GATHER_CELLS: usize = 16;

fn fail(msg: String) -> ! {
    eprintln!("{msg}");
    exit(2);
}

fn read(path: &str) -> String {
    std::fs::read_to_string(path).unwrap_or_else(|e| fail(format!("{path}: {e}")))
}

/// Zero or a normal finite value: within what WGSL fixes (no NaN, infinity or subnormal).
fn in_scope(w: u32) -> bool {
    let x = f32::from_bits(w);
    x == 0.0 || x.is_normal()
}

fn words(path: &str, fields: &[&str]) -> Vec<u32> {
    fields.iter().map(|f| f.parse().unwrap_or_else(|_| fail(format!("{path}: not a u32: {f}")))).collect()
}

/// One vector: its group, the parameter words, the f32 parameter words, the two arrays before
/// the run and the written array after the Lean program.
struct Vector {
    group: String,
    params: Vec<u32>,
    f32_params: Vec<u32>,
    read: Vec<u32>,
    written: Vec<u32>,
    want: Vec<u32>,
}

impl Vector {
    fn compared(&self) -> bool {
        self.f32_params.iter().chain(&self.read).chain(&self.written).chain(&self.want).all(|&w| in_scope(w))
    }
}

/// The vectors of `generate uniform-vectors`: a header, then a set name, a, b, d and the 64 cells
/// of cur, of prev and of prev after the program.
fn wave_vectors(path: &str) -> Vec<Vector> {
    let text = read(path);
    let mut lines = text.lines();
    let header = lines.next().unwrap_or_default();
    if !header.starts_with("uniform-wave side 8 ") {
        fail(format!("{path}: expected the header of side 8, got {header:?}"));
    }
    lines
        .map(|line| {
            let f: Vec<&str> = line.split(' ').collect();
            if f.len() != 1 + 3 + 3 * WAVE_CELLS {
                fail(format!("{path}: expected {} fields", 1 + 3 + 3 * WAVE_CELLS));
            }
            let w = words(path, &f[1..]);
            Vector {
                group: format!("wave {}", f[0]),
                params: w[..3].to_vec(),
                f32_params: w[..3].to_vec(),
                read: w[3..3 + WAVE_CELLS].to_vec(),
                written: w[3 + WAVE_CELLS..3 + 2 * WAVE_CELLS].to_vec(),
                want: w[3 + 2 * WAVE_CELLS..].to_vec(),
            }
        })
        .collect()
}

/// The vectors of `generate uniform-gather-vectors`: a header, then s, k and the 16 cells of src,
/// of dst and of dst after the program.
fn gather_vectors(path: &str) -> Vec<Vector> {
    let text = read(path);
    let mut lines = text.lines();
    let header = lines.next().unwrap_or_default();
    if !header.starts_with("uniform-gather len 16 ") {
        fail(format!("{path}: expected the header of 16 cells, got {header:?}"));
    }
    lines
        .map(|line| {
            let f: Vec<&str> = line.split(' ').collect();
            if f.len() != 2 + 3 * GATHER_CELLS {
                fail(format!("{path}: expected {} fields", 2 + 3 * GATHER_CELLS));
            }
            let w = words(path, &f);
            Vector {
                group: "gather".to_string(),
                params: w[..2].to_vec(),
                f32_params: w[..1].to_vec(),
                read: w[2..2 + GATHER_CELLS].to_vec(),
                written: w[2 + GATHER_CELLS..2 + 2 * GATHER_CELLS].to_vec(),
                want: w[2 + 2 * GATHER_CELLS..].to_vec(),
            }
        })
        .collect()
}

struct Gpu {
    device: wgpu::Device,
    queue: wgpu::Queue,
}

/// A pipeline with its buffers, reused for every vector.
struct Kernel {
    pipeline: wgpu::ComputePipeline,
    read_buf: wgpu::Buffer,
    written_buf: wgpu::Buffer,
    uniform_buf: wgpu::Buffer,
    out_buf: wgpu::Buffer,
    bind: wgpu::BindGroup,
    cells: usize,
}

fn bytes(w: &[u32]) -> Vec<u8> {
    w.iter().flat_map(|x| x.to_le_bytes()).collect()
}

/// The parameter words padded with zero words to a multiple of 16 bytes.
fn uniform_words(params: &[u32]) -> Vec<u32> {
    let mut w = params.to_vec();
    w.resize(params.len().div_ceil(4) * 4, 0);
    w
}

impl Gpu {
    fn kernel(&self, wgsl: &str, entry: &str, cells: usize, params: usize) -> Kernel {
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
        let size = (cells * 4) as u64;
        let buffer = |size: u64, usage| {
            self.device.create_buffer(&wgpu::BufferDescriptor { label: None, size, usage, mapped_at_creation: false })
        };
        use wgpu::BufferUsages as U;
        let read_buf = buffer(size, U::STORAGE | U::COPY_DST);
        let written_buf = buffer(size, U::STORAGE | U::COPY_DST | U::COPY_SRC);
        let uniform_buf = buffer((uniform_words(&vec![0; params]).len() * 4) as u64, U::UNIFORM | U::COPY_DST);
        let out_buf = buffer(size, U::MAP_READ | U::COPY_DST);
        let bind = self.device.create_bind_group(&wgpu::BindGroupDescriptor {
            label: None,
            layout: &pipeline.get_bind_group_layout(0),
            entries: &[
                wgpu::BindGroupEntry { binding: 0, resource: read_buf.as_entire_binding() },
                wgpu::BindGroupEntry { binding: 1, resource: written_buf.as_entire_binding() },
                wgpu::BindGroupEntry { binding: 2, resource: uniform_buf.as_entire_binding() },
            ],
        });
        Kernel { pipeline, read_buf, written_buf, uniform_buf, out_buf, bind, cells }
    }

    fn wait(&self) {
        self.device
            .poll(wgpu::PollType::Wait { submission_index: None, timeout: None })
            .unwrap_or_else(|e| fail(format!("waiting for the GPU failed: {e}")));
    }

    /// One dispatch of one workgroup on vector `v`; every cell of the written array after it.
    fn run(&self, k: &Kernel, v: &Vector) -> Vec<u32> {
        if v.read.len() != k.cells || v.written.len() != k.cells {
            fail(format!("a vector of {} does not have {} cells", v.group, k.cells));
        }
        self.queue.write_buffer(&k.read_buf, 0, &bytes(&v.read));
        self.queue.write_buffer(&k.written_buf, 0, &bytes(&v.written));
        self.queue.write_buffer(&k.uniform_buf, 0, &bytes(&uniform_words(&v.params)));
        let mut encoder = self.device.create_command_encoder(&Default::default());
        {
            let mut pass = encoder.begin_compute_pass(&Default::default());
            pass.set_pipeline(&k.pipeline);
            pass.set_bind_group(0, &k.bind, &[]);
            pass.dispatch_workgroups(1, 1, 1);
        }
        encoder.copy_buffer_to_buffer(&k.written_buf, 0, &k.out_buf, 0, (k.cells * 4) as u64);
        self.queue.submit([encoder.finish()]);
        self.wait();
        let slice = k.out_buf.slice(..);
        slice.map_async(wgpu::MapMode::Read, |r| r.expect("mapping the output buffer failed"));
        self.wait();
        let out: Vec<u32> = slice
            .get_mapped_range()
            .unwrap_or_else(|e| fail(format!("cannot read the output buffer: {e}")))
            .chunks_exact(4)
            .map(|c| u32::from_le_bytes(c.try_into().unwrap()))
            .collect();
        k.out_buf.unmap();
        out
    }
}

/// The counts of one group of vectors.
#[derive(Default)]
struct Counts {
    vectors: usize,
    compared: usize,
    mismatched: usize,
    differ: usize,
    other: usize,
    identical: usize,
    agree_compared: Agreement,
    agree_other: Agreement,
    finite_params: bool,
}

fn main() {
    if let Err(e) = f32_results::self_test() {
        fail(format!("scripts/f32_results.rs: {e}"));
    }
    let args: Vec<String> = std::env::args().collect();
    if args.len() != 5 {
        fail("usage: storage_uniform WAVE_WGSL GATHER_WGSL WAVE_VECTORS GATHER_VECTORS".to_string());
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
    // A validation error (a module or a binding that wgpu rejects) is a setup error: exit 2.
    device.on_uncaptured_error(Arc::new(|e| fail(format!("wgpu error: {e}"))));
    let gpu = Gpu { device, queue };

    let wave = gpu.kernel(&read(&args[1]), "wave_step", WAVE_CELLS, 3);
    let gather = gpu.kernel(&read(&args[2]), "gather", GATHER_CELLS, 2);
    let mut groups: Vec<(String, Counts)> = Vec::new();
    for (kernel, vs) in [(&wave, wave_vectors(&args[3])), (&gather, gather_vectors(&args[4]))] {
        for v in &vs {
            if groups.last().is_none_or(|(g, _)| *g != v.group) {
                if groups.iter().any(|(g, _)| *g == v.group) {
                    fail(format!("the vectors of {} are not consecutive", v.group));
                }
                let finite_params = v.f32_params.iter().all(|&w| in_scope(w));
                groups.push((v.group.clone(), Counts { finite_params, ..Default::default() }));
            }
            let c = &mut groups.last_mut().unwrap().1;
            if v.f32_params.iter().all(|&w| in_scope(w)) != c.finite_params {
                fail(format!("the parameters of {} differ in finiteness", v.group));
            }
            let got = gpu.run(kernel, v);
            c.vectors += 1;
            if v.compared() {
                c.compared += 1;
                let m = got.iter().zip(&v.want).filter(|(g, w)| !c.agree_compared.compare(**g, **w)).count();
                c.mismatched += m;
                c.differ += usize::from(m != 0);
            } else {
                c.other += 1;
                let m = got.iter().zip(&v.want).filter(|(g, w)| !c.agree_other.compare(**g, **w)).count();
                c.identical += usize::from(m == 0);
            }
        }
    }
    let mut failed = false;
    for (g, c) in &groups {
        println!(
            "uniform {g}: {} vectors, {} compared, {} mismatched, {} compared differ, {} other, {} other identical",
            c.vectors, c.compared, c.mismatched, c.differ, c.other, c.identical
        );
        println!("{}", c.agree_compared.line(&format!("uniform {g} compared values")));
        println!("{}", c.agree_other.line(&format!("uniform {g} other values")));
        if c.mismatched != 0 {
            failed = true;
        }
        if c.finite_params && c.compared == 0 {
            println!("uniform {g}: no compared vector");
            failed = true;
        }
    }
    if failed {
        println!("FAILED");
        exit(1);
    }
    println!("all compared values equal, bit for bit");
}
