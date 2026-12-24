//! Runs the text of a function that takes one or more `u32` and returns one `u32`, and a copy of it with one place changed, and
//! compares the values with those of a reference. The arguments are KEY=VALUE, each key once; README.md describes them.
//! Exits 0 exactly when OUT/result.txt was written; that file may say that values differ.
use std::io::Write;
use std::path::Path;
use std::process::{Command, Stdio};
use std::{error::Error, fs};
use wgpu::util::DeviceExt;

type Res<T> = Result<T, Box<dyn Error>>;

const KEYS: [&str; 14] = ["text", "name", "entry", "environment", "range", "inputs", "planned", "reference", "from", "to", "about", "seed", "against", "out"];

/// The standard output of a command that is given `input`; an error when it fails.
fn output(command: &mut Command, input: &[u8]) -> Res<Vec<u8>> {
    let mut child = command.stdin(Stdio::piped()).stdout(Stdio::piped()).spawn()?;
    child.stdin.take().unwrap().write_all(input)?;
    let out = child.wait_with_output()?;
    if !out.status.success() {
        return Err(format!("{command:?}: {}", out.status).into());
    }
    Ok(out.stdout)
}

/// The first 32 bits of the fractional parts of the cube roots of the first 64 primes.
const SHA256_K: [u32; 64] = [
    0x428a_2f98, 0x7137_4491, 0xb5c0_fbcf, 0xe9b5_dba5, 0x3956_c25b, 0x59f1_11f1, 0x923f_82a4, 0xab1c_5ed5,
    0xd807_aa98, 0x1283_5b01, 0x2431_85be, 0x550c_7dc3, 0x72be_5d74, 0x80de_b1fe, 0x9bdc_06a7, 0xc19b_f174,
    0xe49b_69c1, 0xefbe_4786, 0x0fc1_9dc6, 0x240c_a1cc, 0x2de9_2c6f, 0x4a74_84aa, 0x5cb0_a9dc, 0x76f9_88da,
    0x983e_5152, 0xa831_c66d, 0xb003_27c8, 0xbf59_7fc7, 0xc6e0_0bf3, 0xd5a7_9147, 0x06ca_6351, 0x1429_2967,
    0x27b7_0a85, 0x2e1b_2138, 0x4d2c_6dfc, 0x5338_0d13, 0x650a_7354, 0x766a_0abb, 0x81c2_c92e, 0x9272_2c85,
    0xa2bf_e8a1, 0xa81a_664b, 0xc24b_8b70, 0xc76c_51a3, 0xd192_e819, 0xd699_0624, 0xf40e_3585, 0x106a_a070,
    0x19a4_c116, 0x1e37_6c08, 0x2748_774c, 0x34b0_bcb5, 0x391c_0cb3, 0x4ed8_aa4a, 0x5b9c_ca4f, 0x682e_6ff3,
    0x748f_82ee, 0x78a5_636f, 0x84c8_7814, 0x8cc7_0208, 0x90be_fffa, 0xa450_6ceb, 0xbef9_a3f7, 0xc671_78f2,
];

/// SHA-256 (FIPS 180-4), in hexadecimal.
fn sha256(bytes: &[u8]) -> String {
    let mut padded = bytes.to_vec();
    padded.push(0x80);
    padded.resize((bytes.len() + 9).next_multiple_of(64) - 8, 0);
    padded.extend((bytes.len() as u64 * 8).to_be_bytes());
    let mut state = [0x6a09_e667, 0xbb67_ae85, 0x3c6e_f372, 0xa54f_f53a, 0x510e_527f, 0x9b05_688c, 0x1f83_d9ab, 0x5be0_cd19u32];
    for block in padded.chunks_exact(64) {
        let mut w = [0u32; 64];
        for (w, c) in w.iter_mut().zip(block.chunks_exact(4)) {
            *w = u32::from_be_bytes(c.try_into().unwrap());
        }
        for i in 16..64 {
            let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
            let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16].wrapping_add(s0).wrapping_add(w[i - 7]).wrapping_add(s1);
        }
        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut h] = state;
        for i in 0..64 {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let t1 = h.wrapping_add(s1).wrapping_add((e & f) ^ (!e & g)).wrapping_add(SHA256_K[i]).wrapping_add(w[i]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let t2 = s0.wrapping_add((a & b) ^ (a & c) ^ (b & c));
            (h, g, f, e, d, c, b, a) = (g, f, e, d.wrapping_add(t1), c, b, a, t1.wrapping_add(t2));
        }
        for (word, new) in state.iter_mut().zip([a, b, c, d, e, f, g, h]) {
            *word = word.wrapping_add(new);
        }
    }
    state.iter().map(|word| format!("{word:08x}")).collect()
}

fn words(bytes: &[u8]) -> Vec<u32> {
    bytes.chunks_exact(4).map(|c| u32::from_le_bytes(c.try_into().unwrap())).collect()
}

fn is_name(s: &str) -> bool {
    !s.is_empty() && s.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
}

/// The bounds of `NAME=LO..HI`, joined by commas: one for each argument.
fn bounds(range: &str) -> Option<Vec<(u32, u32)>> {
    let bound = |part: &str| {
        let (name, ends) = part.split_once('=')?;
        let (lo, hi) = ends.split_once("..")?;
        let (lo, hi) = (lo.parse().ok()?, hi.parse().ok()?);
        (is_name(name) && lo <= hi).then_some((lo, hi))
    };
    range.split(',').map(bound).collect()
}

/// The version of a package in Cargo.lock.
fn locked(name: &str) -> &'static str {
    let (_, after) = include_str!("../Cargo.lock").split_once(&format!("name = \"{name}\"\nversion = \"")).expect("a locked package");
    after.split_once('"').unwrap().0
}

/// The driver and the environment of a WGSL run, as the result names them.
fn wgsl_place(info: &wgpu::AdapterInfo) -> (String, String) {
    let wgpu::AdapterInfo { backend, device_type, name, driver, driver_info, .. } = info;
    (format!("{backend:?}, {name}, {driver} {driver_info}"), format!("wgsl, {backend:?}, {device_type:?}"))
}

/// How often `text` defines the function `name`. WGSL is read by the naga that wgpu uses, without the entry point of this tool, so the
/// text cannot use what that declares. In Rust the characters are counted, also in a comment, where `use` or a macro may define what runs.
fn definitions(wgsl: bool, text: &str, name: &str) -> Res<usize> {
    if !wgsl {
        return Ok(text.matches(&format!("fn {name}(")).count());
    }
    let module = wgpu::naga::front::wgsl::parse_str(text).map_err(|e| e.emit_to_string(text))?;
    Ok(module.functions.iter().filter(|(_, f)| f.name.as_deref() == Some(name)).count())
}

/// Writes `result.txt` under another name first, so that a file of this name is never a part of a result.
fn keep(out: &Path, result: &str) -> Res<()> {
    fs::write(out.join("result.part"), result)?;
    Ok(fs::rename(out.join("result.part"), out.join("result.txt"))?)
}

/// The arguments of a call, joined by commas.
fn arguments(count: usize, word: impl Fn(usize) -> String) -> String {
    (0..count).map(word).collect::<Vec<_>>().join(", ")
}

/// Compiles the Rust `source` as the module `text`, in the new directory `dir`, and gives the value of `call` on each row `w`.
fn run_rust(dir: &Path, source: &str, call: &str, count: usize, inputs: &[u8]) -> Res<Vec<u32>> {
    fs::create_dir(dir)?;
    fs::write(dir.join("text.rs"), source)?;
    fs::write(dir.join("main.rs"), format!("use std::io::{{Read, Write}};
#[allow(dead_code)]
mod text;
fn main() {{
    let mut bytes = Vec::new();
    std::io::stdin().read_to_end(&mut bytes).unwrap();
    let words: Vec<u32> = bytes.chunks_exact(4).map(|c| u32::from_le_bytes(c.try_into().unwrap())).collect();
    let values: Vec<u32> = words.chunks_exact({count}).map(|w| {call}).collect();
    std::io::stdout().write_all(&values.iter().flat_map(|v| v.to_le_bytes()).collect::<Vec<_>>()).unwrap();
}}
"))?;
    output(Command::new("rustc").args(["-O", "--edition", "2021", "-o"]).arg(dir.join("run")).arg(dir.join("main.rs")), &[])?;
    let values = output(&mut Command::new(dir.join("run")), inputs)?;
    if values.len() * count != inputs.len() {
        return Err(format!("{} gave {} bytes, not one word for each input", dir.display(), values.len()).into());
    }
    Ok(words(&values))
}

/// The Vulkan device that the loader and wgpu choose.
fn vulkan() -> Res<(wgpu::AdapterInfo, wgpu::Device, wgpu::Queue)> {
    let instance = wgpu::Instance::new(wgpu::InstanceDescriptor {
        backends: wgpu::Backends::VULKAN,
        ..wgpu::InstanceDescriptor::new_without_display_handle()
    });
    let adapter = pollster::block_on(instance.request_adapter(&Default::default())).map_err(|e| format!("no Vulkan adapter: {e}"))?;
    let (device, queue) = pollster::block_on(adapter.request_device(&Default::default()))?;
    Ok((adapter.get_info(), device, queue))
}

/// Runs the WGSL `source` as a compute shader on the rows of the inputs. The names of the entry point are not in lower snake case, so
/// that takakazu prints none of them (`Evidentc.Target.validName`); in Rust the module `text` keeps the names apart. It runs twice, on an
/// output of zeros and on one of ones: a value that is not written differs between the two. The answers of the reference are not
/// on the device.
fn run_wgsl(device: &wgpu::Device, queue: &wgpu::Queue, source: &str, name: &str, count: usize, inputs: &[u8]) -> Res<Vec<u32>> {
    let row = arguments(count, |k| format!("Runner_Inputs[Runner_At.x * {count}u + {k}u]"));
    let entry = format!("
@group(0) @binding(0) var<storage, read> Runner_Inputs: array<u32>;
@group(0) @binding(1) var<storage, read_write> Runner_Found: array<u32>;
@compute @workgroup_size(64)
fn Runner_Main(@builtin(global_invocation_id) Runner_At: vec3<u32>) {{
    if Runner_At.x < arrayLength(&Runner_Found) {{
        Runner_Found[Runner_At.x] = {name}({row});
    }}
}}
");
    let module = device.create_shader_module(wgpu::ShaderModuleDescriptor {
        label: None,
        source: wgpu::ShaderSource::Wgsl(format!("{source}\n{entry}").into()),
    });
    let pipeline = device.create_compute_pipeline(&wgpu::ComputePipelineDescriptor {
        label: None,
        layout: None,
        module: &module,
        entry_point: Some("Runner_Main"),
        compilation_options: Default::default(),
        cache: None,
    });
    let filled = |contents: &[u8], usage| device.create_buffer_init(&wgpu::util::BufferInitDescriptor { label: None, contents, usage });
    let input = filled(inputs, wgpu::BufferUsages::STORAGE);
    let run = |start: u8| {
        let found = filled(&vec![start; inputs.len() / count], wgpu::BufferUsages::STORAGE | wgpu::BufferUsages::COPY_SRC);
        dispatch(device, queue, &pipeline, &input, &found)
    };
    let (zeros, ones) = (run(0)?, run(0xff)?);
    if let Some(i) = (0..zeros.len()).find(|&i| zeros[i] != ones[i]) {
        return Err(format!("the value of row {i} depends on what the output held before the run").into());
    }
    Ok(zeros)
}

/// Runs the pipeline once, with an invocation for each word of `found`, and reads `found` back.
fn dispatch(device: &wgpu::Device, queue: &wgpu::Queue, pipeline: &wgpu::ComputePipeline, input: &wgpu::Buffer, found: &wgpu::Buffer) -> Res<Vec<u32>> {
    let size = found.size();
    let read = device.create_buffer(&wgpu::BufferDescriptor {
        label: None,
        size,
        usage: wgpu::BufferUsages::MAP_READ | wgpu::BufferUsages::COPY_DST,
        mapped_at_creation: false,
    });
    let bind = device.create_bind_group(&wgpu::BindGroupDescriptor {
        label: None,
        layout: &pipeline.get_bind_group_layout(0),
        entries: &[
            wgpu::BindGroupEntry { binding: 0, resource: input.as_entire_binding() },
            wgpu::BindGroupEntry { binding: 1, resource: found.as_entire_binding() },
        ],
    });
    let mut encoder = device.create_command_encoder(&Default::default());
    {
        let mut pass = encoder.begin_compute_pass(&Default::default());
        pass.set_pipeline(pipeline);
        pass.set_bind_group(0, &bind, &[]);
        pass.dispatch_workgroups((size as u32 / 4).div_ceil(64), 1, 1);
    }
    encoder.copy_buffer_to_buffer(found, 0, &read, 0, size);
    queue.submit([encoder.finish()]);
    let slice = read.slice(..);
    slice.map_async(wgpu::MapMode::Read, |r| r.expect("map"));
    device.poll(wgpu::PollType::Wait { submission_index: None, timeout: None })?;
    let bytes = slice.get_mapped_range()?;
    Ok(words(&bytes))
}

fn main() -> Res<()> {
    let given: Vec<String> = std::env::args().skip(1).collect();
    let mut values = Vec::new();
    for key in KEYS {
        let value = given.iter().find_map(|a| a.strip_prefix(key)?.strip_prefix('='));
        let value = value.ok_or(format!("{key}=... is missing"))?;
        // A line break would add a line to the result. The reader refuses the other characters too, except a tab, and a value of spaces only.
        if value.trim_matches(' ').is_empty() {
            return Err(format!("{key} is empty").into());
        }
        if value.chars().any(|c| c.is_control() || matches!(c, '\u{2028}' | '\u{2029}')) {
            return Err(format!("{key} has a control character or a line or paragraph separator").into());
        }
        values.push(value);
    }
    let [text, name, entry, environment, range, inputs, planned, reference, from, to, about, seed, against, out] = values[..] else { unreachable!() };
    if given.len() != KEYS.len() {
        return Err("an argument is unknown or given twice".into());
    }
    if !is_name(name) {
        return Err("name is not a name".into());
    }
    let bounds = bounds(range).ok_or("range is not NAME=LO..HI, joined by commas")?;
    let count = bounds.len();
    let (source, reference) = (fs::read_to_string(text)?, fs::read_to_string(reference)?);
    let broken = source.replacen(from, to, 1);
    if broken == source {
        return Err(format!("nothing is changed by {from:?} -> {to:?}").into());
    }
    // Without this, a call could reach a built-in function of WGSL, which no text defines.
    for (what, code) in [("the text", &source), ("the broken copy", &broken)] {
        let defined = definitions(text.ends_with(".wgsl"), code, name).map_err(|e| format!("{what}: {e}"))?;
        if defined != 1 {
            return Err(format!("{what} has the function {name} {defined} times, not once").into());
        }
    }
    let inputs = fs::read(inputs)?;
    if inputs.is_empty() || inputs.len() % (4 * count) != 0 {
        return Err(format!("the inputs are {} bytes, not rows of {count} words", inputs.len()).into());
    }
    let input_words = words(&inputs);
    let rows: Vec<&[u32]> = input_words.chunks_exact(count).collect();
    if planned.parse() != Ok(rows.len()) {
        return Err(format!("{planned} inputs are planned, but {} are given", rows.len()).into());
    }
    if let Some(row) = rows.iter().find(|r| r.iter().zip(&bounds).any(|(w, (lo, hi))| w < lo || w > hi)) {
        return Err(format!("the input {row:?} is outside {range}").into());
    }
    let mut sorted = rows.clone();
    sorted.sort_unstable();
    if let Some(pair) = sorted.windows(2).find(|p| p[0] == p[1]) {
        return Err(format!("the input {:?} is given twice", pair[0]).into());
    }

    let out = Path::new(out);
    fs::create_dir(out).map_err(|e| format!("{} must be a new directory: {e}", out.display()))?;
    let row = arguments(count, |k| format!("w[{k}]"));
    let expected = run_rust(&out.join("reference"), &reference, &format!("text::expected([{row}])"), count, &inputs)?;
    let rustc = format!("{}, option -O,", String::from_utf8(output(Command::new("rustc").arg("--version"), &[])?)?.trim());
    let (language, tool, measured, unchecked, found, control);
    if text.ends_with(".rs") {
        language = "rust";
        tool = format!("{rustc} for the text and the reference");
        measured = "rust, Cpu".to_string();
        unchecked = "the printer, rustc and the CPU";
        let run = |dir: &str, source: &str| run_rust(&out.join(dir), source, &format!("text::{name}({row})"), count, &inputs);
        (found, control) = (run("text", &source)?, run("broken", &broken)?);
    } else if text.ends_with(".wgsl") {
        let (info, device, queue) = vulkan()?;
        language = "wgsl";
        let (driver, place) = wgsl_place(&info);
        measured = place;
        tool = format!("wgpu {} with naga {}, {driver}, for the text, and {rustc} for the reference", locked("wgpu"), locked("naga"));
        unchecked = "the printer, naga, wgpu, the Vulkan driver and its device, rustc and the CPU";
        let run = |source: &str| run_wgsl(&device, &queue, source, name, count, &inputs);
        (found, control) = (run(&source)?, run(&broken)?);
    } else {
        return Err("text is neither .rs nor .wgsl".into());
    }
    if environment != measured {
        return Err(format!("the run was in {measured:?}, not in {environment:?}").into());
    }

    let differing = |values: &[u32]| (0..rows.len()).filter(|&i| values[i] != expected[i]).collect::<Vec<_>>();
    let (differ, control_differ) = (differing(&found), differing(&control).len());
    // A difference of the text itself is always reported, also when the change happens to repair it.
    if differ.is_empty() && control_differ == 0 {
        return Err("the broken copy gives the values of the reference: these inputs do not see the change".into());
    }
    let bytes: Vec<u8> = found.iter().flat_map(|w| w.to_le_bytes()).collect();
    let digest = bytes.iter().fold(0xcbf2_9ce4_8422_2325u64, |h, b| (h ^ *b as u64).wrapping_mul(0x100_0000_01b3));
    fs::write(out.join("found"), bytes)?;
    let first = differ.first().map_or(String::new(), |&i| {
        eprintln!("{:?} gave {}, expected {}", rows[i], found[i], expected[i]);
        format!("first={}\n", rows[i].iter().map(u32::to_string).collect::<Vec<_>>().join(","))
    });
    let (planned, samples, differ) = (rows.len(), found.len(), differ.len());
    let (subject, reference_sha256, inputs_sha256) = (sha256(source.as_bytes()), sha256(reference.as_bytes()), sha256(&inputs));
    let program = sha256(concat!(include_str!("main.rs"), include_str!("../Cargo.toml"), include_str!("../Cargo.lock")).as_bytes());
    keep(out, &format!("subject={language}: sha256:{subject}
entry={entry}
environment={environment}
range={range}
planned={planned}
samples={samples}
differ={differ}
{first}control=the function {name}, the first {from:?} of the text changed to {to:?}, the same inputs
control_differ={control_differ}
coverage=sampled
inputs={about}, {planned} rows with the sha256 {inputs_sha256}
seed={seed}
against={against}: {differ} of {samples} values differ from it, FNV-1a 64 of the values {digest:016x}
reference_sha256={reference_sha256}
program_sha256={program}
tool={tool}
trusted=that {unchecked} are right; other inputs, compilers, drivers and devices: nothing is said of them
end=ok
"))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// "abc" is the example of FIPS 180-4; the other value is that of Python's hashlib, on the digests of 0 to 200 times "a".
    #[test]
    fn sha256_of_every_length_to_three_blocks() {
        assert_eq!(sha256(b"abc"), "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad");
        let digests: String = (0..=200).map(|n| sha256(&vec![b'a'; n])).collect();
        assert_eq!(sha256(digests.as_bytes()), "eb555248bd20c7831e511d4461b42c9b084e3a64b44d57b00051172f8afe03ff");
    }

    #[test]
    fn the_environment_names_the_device() {
        let place = |device_type, backend| wgsl_place(&wgpu::AdapterInfo::new(device_type, backend)).1;
        assert_eq!(place(wgpu::DeviceType::DiscreteGpu, wgpu::Backend::Vulkan), "wgsl, Vulkan, DiscreteGpu");
        assert_eq!(place(wgpu::DeviceType::Cpu, wgpu::Backend::Metal), "wgsl, Metal, Cpu");
    }

    /// `definitions` refuses the first two texts before they reach a device; here they do. Needs the Vulkan device.
    #[test]
    fn a_value_that_was_there_before_is_refused() {
        let (_, device, queue) = vulkan().unwrap();
        let inputs: Vec<u8> = (0..5000u32).flat_map(u32::to_le_bytes).collect();
        let run = |body: &str| run_wgsl(&device, &queue, &format!("fn f(a: u32) -> u32 {{ {body} }}"), "f", 1, &inputs).map_err(|e| e.to_string());
        let held = |row| Err(format!("the value of row {row} depends on what the output held before the run"));
        assert_eq!(run("return ~Runner_Found[a] ^ 0u;"), held(0), "a text that reads the output");
        assert_eq!(run("if a == 4999u { return Runner_Found[a]; } return a ^ 5u;"), held(4999), "a row left as it was");
        assert_eq!(run("return a ^ 5u;"), Ok((0..5000).map(|a| a ^ 5).collect()));
    }

    /// Another name of the earlier file still holds the earlier text: the file was replaced and not written over.
    #[test]
    fn a_result_is_never_partly_there() {
        let out = std::env::temp_dir().join(format!("evidence-runner-keep-{}", std::process::id()));
        fs::create_dir(&out).unwrap();
        fs::write(out.join("result.txt"), "earlier").unwrap();
        fs::hard_link(out.join("result.txt"), out.join("other-name")).unwrap();
        keep(&out, "new").unwrap();
        let read = |name: &str| fs::read_to_string(out.join(name)).unwrap();
        assert_eq!((read("other-name"), read("result.txt")), ("earlier".to_string(), "new".to_string()));
        assert!(!out.join("result.part").exists());
        fs::remove_dir_all(out).unwrap();
    }
}
