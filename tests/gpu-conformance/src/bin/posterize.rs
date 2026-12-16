// Runs the WGSL posterize function emitted by experiments/posterize-f32 as a wgpu compute shader
// on the Vulkan backend, and compares each result with the emitted Rust posterize on the CPU
// (claim gpu_values of posterize-f32), on two sets of inputs: the inputs of `generate vectors`
// (VECTORS_FILE: lines "x r", decimal bit patterns), and every one of the 2^32 f32 bit patterns,
// in batches (unless --vectors-only is given).
//
// Usage: posterize WGSL_FILE VECTORS_FILE [--vectors-only]
//
// The Rust function is compiled in from out/posterize_f32.rs of experiments/posterize-f32, so
// both must have been generated first (run-posterize.sh checks this). The WGSL is wrapped in a
// compute entry that maps each input word, read as f32, to the output word of its result.
//
// Inputs outside the claim of the WGSL function (assumption wgsl_f32_ast_semantics_scope of
// posterize-f32) are run but not compared: a NaN or an infinite x (indeterminate under WGSL's
// Finite Math Assumption) and a subnormal x (which WGSL may flush to zero). On every other input
// (the zeros and the normal finite values) the GPU result must equal the CPU result under the
// equality of scripts/f32_results.rs (the same bits on results that are not NaN, the sign of zero
// included; a NaN for a NaN whatever its bits), except that a zero may have the other sign (WGSL
// may ignore the sign of a zero). For each set, prints the number of inputs, of compared inputs,
// of mismatches, of results equal under that equality over all inputs and of compared results
// that differ only in the sign of a zero, then the counts of that equality over all inputs of the
// set, the ones outside the claim included (`SET f32 results: C results compared, N both NaN (D
// of them with different bits), M mismatched`). Exit code 0 if no compared input mismatched, 1
// if one did, 2 on a usage or setup error.
#[path = "../../../../experiments/posterize-f32/out/posterize_f32.rs"]
mod posterize_f32;
#[path = "../../../../scripts/f32_results.rs"]
mod f32_results;
use f32_results::{same, Agreement};

use std::process::exit;

use wgpu::util::DeviceExt;

const WORKGROUP: u32 = 64;
const MAX_GROUPS_X: u32 = 1024;
const CHUNK: u64 = 1 << 22;

const ENTRY: &str = "
@group(0) @binding(0) var<storage, read> input: array<u32>;
@group(0) @binding(1) var<storage, read_write> output: array<u32>;

@compute @workgroup_size(64)
fn main(@builtin(global_invocation_id) gid: vec3<u32>, @builtin(num_workgroups) groups: vec3<u32>) {
    let i = gid.y * groups.x * 64u + gid.x;
    if i < arrayLength(&output) {
        output[i] = bitcast<u32>(posterize(bitcast<f32>(input[i])));
    }
}
";

fn fail(msg: String) -> ! {
    eprintln!("{msg}");
    exit(2);
}

/// Runs the pipeline on `input` (one word per input) and returns one output word per input.
fn run_gpu(device: &wgpu::Device, queue: &wgpu::Queue, pipeline: &wgpu::ComputePipeline, input: &[u32]) -> Vec<u32> {
    let items = input.len();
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

/// Inside the claim of the WGSL function: a zero or a normal finite value (not a NaN, an
/// infinity or a subnormal).
fn compared(x: u32) -> bool {
    let exponent = (x >> 23) & 0xff;
    let magnitude = x & 0x7fff_ffff;
    magnitude == 0 || (exponent != 0 && exponent != 0xff)
}

#[derive(Default)]
struct Tally {
    items: u64,
    compared: u64,
    mismatched: u64,
    identical: u64,
    zero_sign: u64,
    agree: Agreement,
}

/// Compares the GPU and the CPU on `input` (one word per input).
fn compare(device: &wgpu::Device, queue: &wgpu::Queue, pipeline: &wgpu::ComputePipeline, input: &[u32], t: &mut Tally) {
    let gpu = run_gpu(device, queue, pipeline, input);
    for (i, &gw) in gpu.iter().enumerate() {
        let x = input[i];
        let c = posterize_f32::posterize(f32::from_bits(x));
        let cw = c.to_bits();
        let g = f32::from_bits(gw);
        t.items += 1;
        t.identical += u64::from(t.agree.compare(gw, cw));
        if compared(x) {
            t.compared += 1;
            if !same(gw, cw) {
                if g == 0.0 && c == 0.0 {
                    t.zero_sign += 1;
                } else {
                    if t.mismatched < 5 {
                        println!("  x {x:08x}: gpu {gw:08x}, cpu {cw:08x}");
                    }
                    t.mismatched += 1;
                }
            }
        }
    }
}

fn report(name: &str, t: &Tally) {
    println!(
        "{name}: {} inputs, {} compared, {} mismatched, {} bit-identical, {} differ only in the sign of zero",
        t.items, t.compared, t.mismatched, t.identical, t.zero_sign
    );
    println!("{}", t.agree.line(&format!("{name} f32 results")));
}

fn main() {
    if let Err(e) = f32_results::self_test() {
        fail(format!("scripts/f32_results.rs: {e}"));
    }
    let args: Vec<String> = std::env::args().collect();
    let vectors_only = match args.len() {
        3 => false,
        4 if args[3] == "--vectors-only" => true,
        _ => fail("usage: posterize WGSL_FILE VECTORS_FILE [--vectors-only]".to_string()),
    };
    let function = std::fs::read_to_string(&args[1]).unwrap_or_else(|e| fail(format!("{}: {e}", args[1])));
    let wgsl = format!("{function}\n{ENTRY}");
    let vectors: Vec<u32> = std::fs::read_to_string(&args[2])
        .unwrap_or_else(|e| fail(format!("{}: {e}", args[2])))
        .lines()
        .map(|line| {
            let w: Vec<&str> = line.split_whitespace().collect();
            if w.len() != 2 {
                fail(format!("expected 2 fields: {line}"));
            }
            w[0].parse().unwrap_or_else(|_| fail(format!("not a u32: {}", w[0])))
        })
        .collect();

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

    let mut v = Tally::default();
    compare(&device, &queue, &pipeline, &vectors, &mut v);
    report("vectors", &v);
    let mut mismatched = v.mismatched;

    if !vectors_only {
        let mut a = Tally::default();
        let mut start = 0u64;
        while start < 1 << 32 {
            let chunk: Vec<u32> = (start..start + CHUNK).map(|x| x as u32).collect();
            compare(&device, &queue, &pipeline, &chunk, &mut a);
            start += CHUNK;
        }
        report("exhaustive", &a);
        mismatched += a.mismatched;
    }

    if mismatched > 0 {
        println!("FAILED: some GPU results on the compared inputs differ from the CPU");
        exit(1);
    }
    println!("all GPU results on the compared inputs equal the CPU (the sign of a zero apart)");
}
