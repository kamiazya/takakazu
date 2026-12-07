// Runs, as a wgpu compute shader on the Vulkan backend, (a) WGSL's built-in atan2 and (b) the
// WGSL atan2_f32 function emitted by experiments/f32-transcendentals (S6 of its
// PREREGISTRATION-atan2.md), on the pairs of its `generate atan2-vectors` (VECTORS_FILE: lines
// "y x z", decimal bit patterns, z the value of the IR program): the 529 pairs of the special
// set V x V, then 4000 pseudo-random pairs (the first 800 of each part of S3).
//
// Usage: atan2 WGSL_FILE VECTORS_FILE
//
// The inputs are read from a storage buffer, so that the shader compiler cannot evaluate the
// built-in as a const-expression. (b) is compared with z on every pair under the equality of
// scripts/f32_results.rs (the same bits on results that are not NaN, the sign of zero included;
// a NaN for a NaN, whatever its bits). (a) is observed, not judged: on the pairs of V x V with a
// zero, an infinity or a NaN, it is compared with the values of section 4 of the
// pre-registration (a table of cases written here, as in atan2_cpu.rs), and the bits of each such
// pair are printed (`builtin bits:` "y:x:z", hexadecimal); WGSL states no value there. The pairs
// where (b) differs from the IR program are printed too (`atan2_f32 differs:` "y:x:gpu:ir"), so
// that the record holds them: the run observes, and the claims state what it observed.
// Exit code 0 when the run completed (whatever it observed), 2 on a usage or setup error.
#[path = "../../../../scripts/f32_results.rs"]
mod f32_results;
use f32_results::Agreement;

use std::process::exit;

use wgpu::util::DeviceExt;

const WORKGROUP: u32 = 64;

/// The number of pairs of V x V at the start of the vectors.
const SPECIAL_PAIRS: usize = 529;

const ENTRY: &str = "
@group(0) @binding(0) var<storage, read> input: array<u32>;
@group(0) @binding(1) var<storage, read_write> output: array<u32>;

@compute @workgroup_size(64)
fn main(@builtin(global_invocation_id) gid: vec3<u32>) {
    let i = gid.x;
    if 2u * i < arrayLength(&output) {
        let y = bitcast<f32>(input[2u * i]);
        let x = bitcast<f32>(input[2u * i + 1u]);
        output[2u * i] = bitcast<u32>(atan2(y, x));
        output[2u * i + 1u] = bitcast<u32>(atan2_f32(y, x));
    }
}
";

/// The high parts of pi/4, pi/2, 3pi/4 and pi (section 4).
const PIO4_HI: u32 = 0x3F49_0FDB;
const PIO2_HI: u32 = 0x3FC9_0FDB;
const TPIO4_HI: u32 = 0x4016_CBE4;
const PI_HI: u32 = 0x4049_0FDB;

fn fail(msg: String) -> ! {
    eprintln!("{msg}");
    exit(2);
}

fn is_inf(w: u32) -> bool {
    w & 0x7FFF_FFFF == 0x7F80_0000
}

fn is_zero(w: u32) -> bool {
    w & 0x7FFF_FFFF == 0
}

/// The value of section 4 at a pair with a zero, an infinity or a NaN; None otherwise.
fn special_value(y: u32, x: u32) -> Option<u32> {
    let s = y & 0x8000_0000;
    let xneg = x & 0x8000_0000 != 0;
    if f32_results::is_nan(x) {
        Some(x)
    } else if f32_results::is_nan(y) {
        Some(y)
    } else if is_zero(y) {
        Some(s | if xneg { PI_HI } else { 0 })
    } else if is_inf(y) {
        Some(s | if is_inf(x) { if xneg { TPIO4_HI } else { PIO4_HI } } else { PIO2_HI })
    } else if is_zero(x) {
        Some(s | PIO2_HI)
    } else if is_inf(x) {
        Some(s | if xneg { PI_HI } else { 0 })
    } else {
        None
    }
}

/// Runs the pipeline on the pairs `input` (two words each) and returns two words per pair: the
/// built-in's result and atan2_f32's.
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
    let mut encoder = device.create_command_encoder(&Default::default());
    {
        let mut pass = encoder.begin_compute_pass(&Default::default());
        pass.set_pipeline(pipeline);
        pass.set_bind_group(0, &bind, &[]);
        pass.dispatch_workgroups(((input.len() / 2) as u32).div_ceil(WORKGROUP), 1, 1);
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
    if args.len() != 3 {
        fail("usage: atan2 WGSL_FILE VECTORS_FILE".to_string());
    }
    let function = std::fs::read_to_string(&args[1]).unwrap_or_else(|e| fail(format!("{}: {e}", args[1])));
    let wgsl = format!("{function}\n{ENTRY}");
    let rows: Vec<[u32; 3]> = std::fs::read_to_string(&args[2])
        .unwrap_or_else(|e| fail(format!("{}: {e}", args[2])))
        .lines()
        .map(|line| {
            let w: Vec<u32> = line
                .split_whitespace()
                .map(|s| s.parse().unwrap_or_else(|_| fail(format!("not a u32: {s}"))))
                .collect();
            if w.len() != 3 {
                fail(format!("expected 3 fields: {line}"));
            }
            [w[0], w[1], w[2]]
        })
        .collect();
    if rows.len() <= SPECIAL_PAIRS {
        fail(format!("{}: expected more than {SPECIAL_PAIRS} pairs", args[2]));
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

    let input: Vec<u32> = rows.iter().flat_map(|r| [r[0], r[1]]).collect();
    let out = run_gpu(&device, &queue, &pipeline, &input);
    let (mut special, mut random, mut builtin) = (Agreement::default(), Agreement::default(), Agreement::default());
    let (mut bits, mut differs) = (Vec::new(), Vec::new());
    for (i, &[y, x, z]) in rows.iter().enumerate() {
        let (b, e) = (out[2 * i], out[2 * i + 1]);
        let set = if i < SPECIAL_PAIRS { &mut special } else { &mut random };
        if !set.compare(e, z) {
            differs.push(format!("{y:08x}:{x:08x}:{e:08x}:{z:08x}"));
        }
        if i < SPECIAL_PAIRS {
            if let Some(want) = special_value(y, x) {
                builtin.compare(b, want);
                bits.push(format!("{y:08x}:{x:08x}:{b:08x}"));
            }
        }
    }
    println!("{}", special.line("atan2_f32 V x V"));
    println!("{}", random.line("atan2_f32 S3"));
    println!("{}", builtin.line("builtin atan2 special pairs against section 4"));
    println!("builtin bits: {}", bits.join(" "));
    println!("atan2_f32 differs: {}", if differs.is_empty() { "none".to_string() } else { differs.join(" ") });
}
