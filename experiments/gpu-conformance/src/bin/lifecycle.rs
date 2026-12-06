// A GPU host of the lifecycle contract of experiments/stateful-lifecycle (section 3 of its
// PREREGISTRATION.md, and its PREREGISTRATION-gpu.md), on the wgpu Vulkan backend. It is written
// from those documents, not from the Lean code or from the CPU host host.rs.
//
// The step is the WGSL function heat_advance that experiments/heat-grid generates
// (`lake exe generate wesl`), unchanged; a hand-written compute entry (`entry`) wraps it. One
// invocation copies the source buffer into a function variable, calls heat_advance on it and
// stores the variable into the destination buffer.
//
// The contract's bookkeeping (instances, versions, tickets, pending steps and the failures) is
// `Front`; where the cells live is a `Realization`:
//
// * `Resident`: each instance owns two storage buffers (ping-pong: committed and scratch), one
//   bind group per direction and a staging buffer for queries, created at init and destroyed at
//   dispose. `submit` dispatches committed -> scratch and submits; the ticket is bound to that
//   submission and to a flag set by Queue::on_submitted_work_done. `complete` waits for that
//   submission (Device::poll, PollType::Wait with its index) and checks the flag before it reports
//   anything; with a fault it then overwrites the second half of scratch. `commit` swaps the roles
//   of the buffers; `query` copies the committed buffer to staging and maps it; `reset` writes the
//   initial cells into the committed buffer.
// * `Fresh`: the cells stay on the host; each `submit` allocates a source buffer (uploading the
//   committed cells), a destination and a staging buffer, and `complete` waits for the map
//   callback of the staging buffer and reads the result back.
// * `Resident` in place (`--mutant in-place`, and a realization of `measure`): one storage buffer
//   per instance, computed into at submit.
//
// Usage:
//   lifecycle diff WGSL TRACE [--realization resident|fresh] [--mutant VARIANT]
//   lifecycle measure DIR
//
// `diff` runs every sequence of TRACE (`lake exe generate trace` of stateful-lifecycle) on a new
// host and compares every result, cells bit for bit. Exit code: without --mutant, 0 when every
// result equals the trace, every kind occurs and every completion was signalled, 1 otherwise;
// with --mutant, 0 when the variant is detected (a sequence differs, or a completion was reported
// without its signal), 1 when not. `measure` runs the workload of section 6 of
// PREREGISTRATION-gpu.md with DIR/nN/heat_grid.wesl for N = 8, 16, 32, and compares the final
// cells with the CPU iteration of the generated Rust heat_advance (out/lifecycle/nN/heat_grid.rs,
// compiled in); exit code 0 when every final state matched and the counts per step are whole
// numbers. Exit code 2 on a usage, input or setup error.
#[allow(dead_code)]
#[path = "../../out/lifecycle/n8/heat_grid.rs"]
mod n8;
#[allow(dead_code)]
#[path = "../../out/lifecycle/n16/heat_grid.rs"]
mod n16;
#[allow(dead_code)]
#[path = "../../out/lifecycle/n32/heat_grid.rs"]
mod n32;

use std::collections::BTreeMap;
use std::process::exit;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::Arc;
use std::time::Instant;

use wgpu::util::DeviceExt;

/// The cells of the trace (HeatGrid.defaultParams).
const TRACE_CELLS: usize = 8;
/// The word a fault leaves in the second half of the buffer it overwrites (as host.rs).
const POISON: u32 = 0xDEAD_BEEF;

fn fail(msg: String) -> ! {
    eprintln!("lifecycle: {msg}");
    exit(2);
}

// ---------------------------------------------------------------------------------------------
// The device

#[derive(Clone, Copy, PartialEq)]
enum Mutant {
    None,
    UninitializedDeviceBuffer,
    SubmissionAsCompletion,
    SharedScratch,
    InPlace,
    StaleBindGroup,
    StaleRead,
    FailedCommit,
    FaultInCommitted,
    WrongBinding,
}

const MUTANTS: [(&str, Mutant); 9] = [
    ("uninitialized-device-buffer", Mutant::UninitializedDeviceBuffer),
    ("submission-as-completion", Mutant::SubmissionAsCompletion),
    ("shared-scratch", Mutant::SharedScratch),
    ("in-place", Mutant::InPlace),
    ("stale-bind-group", Mutant::StaleBindGroup),
    ("stale-read", Mutant::StaleRead),
    ("failed-commit", Mutant::FailedCommit),
    ("fault-in-committed", Mutant::FaultInCommitted),
    ("wrong-binding", Mutant::WrongBinding),
];

/// What a host asked of the device. `buffers`: buffers created; `uploads`: writes of host data
/// into a buffer (at creation or by Queue::write_buffer); `readbacks`: buffers mapped and read;
/// `dispatches`; `submissions`: Queue::submit calls.
#[derive(Clone, Copy, Default)]
struct Counts {
    buffers: u64,
    uploads: u64,
    readbacks: u64,
    dispatches: u64,
    submissions: u64,
}

impl Counts {
    fn minus(self, o: Counts) -> Counts {
        Counts {
            buffers: self.buffers - o.buffers,
            uploads: self.uploads - o.uploads,
            readbacks: self.readbacks - o.readbacks,
            dispatches: self.dispatches - o.dispatches,
            submissions: self.submissions - o.submissions,
        }
    }

    fn text(self) -> String {
        format!(
            "buffers {}, uploads {}, readbacks {}, dispatches {}, submissions {}",
            self.buffers, self.uploads, self.readbacks, self.dispatches, self.submissions
        )
    }
}

struct Gpu {
    device: wgpu::Device,
    queue: wgpu::Queue,
    n: usize,
    /// source (read) -> destination (read_write)
    copy_pipe: wgpu::ComputePipeline,
    /// one read_write buffer
    in_place_pipe: wgpu::ComputePipeline,
}

fn device() -> (wgpu::Device, wgpu::Queue) {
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
    pollster::block_on(adapter.request_device(&Default::default()))
        .unwrap_or_else(|e| fail(format!("cannot create the device: {e}")))
}

/// The compute entry around the generated heat_advance of `n` cells.
fn entry(n: usize, in_place: bool) -> String {
    if in_place {
        format!(
            "
@group(0) @binding(0) var<storage, read_write> cells: array<u32, {n}>;

@compute @workgroup_size(1)
fn main() {{
    var state: array<u32, {n}> = cells;
    heat_advance(&state);
    cells = state;
}}
"
        )
    } else {
        format!(
            "
@group(0) @binding(0) var<storage, read> src: array<u32, {n}>;
@group(0) @binding(1) var<storage, read_write> dst: array<u32, {n}>;

@compute @workgroup_size(1)
fn main() {{
    var state: array<u32, {n}> = src;
    heat_advance(&state);
    dst = state;
}}
"
        )
    }
}

impl Gpu {
    fn new(device: wgpu::Device, queue: wgpu::Queue, wgsl: &str, n: usize) -> Gpu {
        let pipe = |in_place: bool| {
            let module = device.create_shader_module(wgpu::ShaderModuleDescriptor {
                label: None,
                source: wgpu::ShaderSource::Wgsl(format!("{wgsl}\n{}", entry(n, in_place)).into()),
            });
            device.create_compute_pipeline(&wgpu::ComputePipelineDescriptor {
                label: None,
                layout: None,
                module: &module,
                entry_point: Some("main"),
                compilation_options: Default::default(),
                cache: None,
            })
        };
        let copy_pipe = pipe(false);
        let in_place_pipe = pipe(true);
        Gpu { device, queue, n, copy_pipe, in_place_pipe }
    }

    fn bytes(&self) -> u64 {
        (self.n * 4) as u64
    }

    fn storage(&self, c: &mut Counts, contents: Option<&[u32]>) -> wgpu::Buffer {
        c.buffers += 1;
        let usage = wgpu::BufferUsages::STORAGE | wgpu::BufferUsages::COPY_SRC | wgpu::BufferUsages::COPY_DST;
        match contents {
            Some(u) => {
                c.uploads += 1;
                let bytes: Vec<u8> = u.iter().flat_map(|w| w.to_le_bytes()).collect();
                self.device.create_buffer_init(&wgpu::util::BufferInitDescriptor { label: None, contents: &bytes, usage })
            }
            None => self.device.create_buffer(&wgpu::BufferDescriptor {
                label: None,
                size: self.bytes(),
                usage,
                mapped_at_creation: false,
            }),
        }
    }

    fn staging(&self, c: &mut Counts) -> wgpu::Buffer {
        c.buffers += 1;
        self.device.create_buffer(&wgpu::BufferDescriptor {
            label: None,
            size: self.bytes(),
            usage: wgpu::BufferUsages::MAP_READ | wgpu::BufferUsages::COPY_DST,
            mapped_at_creation: false,
        })
    }

    fn bind_copy(&self, src: &wgpu::Buffer, dst: &wgpu::Buffer) -> wgpu::BindGroup {
        self.device.create_bind_group(&wgpu::BindGroupDescriptor {
            label: None,
            layout: &self.copy_pipe.get_bind_group_layout(0),
            entries: &[
                wgpu::BindGroupEntry { binding: 0, resource: src.as_entire_binding() },
                wgpu::BindGroupEntry { binding: 1, resource: dst.as_entire_binding() },
            ],
        })
    }

    fn bind_in_place(&self, buf: &wgpu::Buffer) -> wgpu::BindGroup {
        self.device.create_bind_group(&wgpu::BindGroupDescriptor {
            label: None,
            layout: &self.in_place_pipe.get_bind_group_layout(0),
            entries: &[wgpu::BindGroupEntry { binding: 0, resource: buf.as_entire_binding() }],
        })
    }

    /// Writes `words` at word `at` of `buf` (ordered before the next submission).
    fn write(&self, c: &mut Counts, buf: &wgpu::Buffer, at: usize, words: &[u32]) {
        c.uploads += 1;
        let bytes: Vec<u8> = words.iter().flat_map(|w| w.to_le_bytes()).collect();
        self.queue.write_buffer(buf, (at * 4) as u64, &bytes);
    }

    /// Overwrites the second half of `buf`: the injected fault.
    fn poison(&self, c: &mut Counts, buf: &wgpu::Buffer) {
        let half = self.n / 2;
        self.write(c, buf, half, &vec![POISON; self.n - half]);
    }

    /// Records one dispatch with `bind` (and optionally a copy after it), submits it, and returns
    /// the submission with a flag that Queue::on_submitted_work_done sets.
    fn dispatch(&self, c: &mut Counts, in_place: bool, bind: &wgpu::BindGroup, copy: Option<(&wgpu::Buffer, &wgpu::Buffer)>) -> Submission {
        let mut encoder = self.device.create_command_encoder(&Default::default());
        {
            let mut pass = encoder.begin_compute_pass(&Default::default());
            pass.set_pipeline(if in_place { &self.in_place_pipe } else { &self.copy_pipe });
            pass.set_bind_group(0, bind, &[]);
            pass.dispatch_workgroups(1, 1, 1);
        }
        if let Some((from, to)) = copy {
            encoder.copy_buffer_to_buffer(from, 0, to, 0, self.bytes());
        }
        c.dispatches += 1;
        self.submit(c, encoder)
    }

    fn submit(&self, c: &mut Counts, encoder: wgpu::CommandEncoder) -> Submission {
        c.submissions += 1;
        let index = self.queue.submit([encoder.finish()]);
        let done = Arc::new(AtomicBool::new(false));
        let flag = done.clone();
        self.queue.on_submitted_work_done(move || flag.store(true, Ordering::SeqCst));
        Submission { index, done }
    }

    /// Blocks until `index` has completed and its callbacks have run.
    fn wait(&self, index: &wgpu::SubmissionIndex) {
        self.device
            .poll(wgpu::PollType::Wait { submission_index: Some(index.clone()), timeout: None })
            .unwrap_or_else(|e| fail(format!("waiting for the GPU failed: {e}")));
    }

    /// Maps `staging` after the submission `sub` that filled it, waits, and reads it.
    fn read_back(&self, c: &mut Counts, staging: &wgpu::Buffer, sub: &Submission) -> Vec<u32> {
        let mapped = Arc::new(AtomicBool::new(false));
        let flag = mapped.clone();
        staging.map_async(wgpu::MapMode::Read, .., move |r| {
            r.expect("mapping a staging buffer failed");
            flag.store(true, Ordering::SeqCst);
        });
        self.wait(&sub.index);
        if !mapped.load(Ordering::SeqCst) {
            fail("a staging buffer was not mapped after its submission completed".to_string());
        }
        c.readbacks += 1;
        let out = read_words(staging);
        staging.unmap();
        out
    }
}

fn read_words(staging: &wgpu::Buffer) -> Vec<u32> {
    staging
        .get_mapped_range(..)
        .unwrap_or_else(|e| fail(format!("cannot read a staging buffer: {e}")))
        .chunks_exact(4)
        .map(|c| u32::from_le_bytes(c.try_into().unwrap()))
        .collect()
}

struct Submission {
    index: wgpu::SubmissionIndex,
    done: Arc<AtomicBool>,
}

// ---------------------------------------------------------------------------------------------
// Realizations: where the cells of an instance live. The front calls these only for operations
// that the contract accepts (with the variant failed-commit, also for a commit of a faulted step).

trait Realization {
    fn create(&mut self, id: usize, cells: &[u32]);
    fn submit(&mut self, id: usize);
    /// Waits for the pending submission of `id`; with `ok` false injects the fault. Returns
    /// whether the completion signal of the submission was observed before reporting.
    fn complete(&mut self, id: usize, ok: bool) -> bool;
    fn commit(&mut self, id: usize);
    fn discard(&mut self, id: usize);
    fn query(&mut self, id: usize) -> Vec<u32>;
    fn reset(&mut self, id: usize, initial: &[u32]);
    fn dispose(&mut self, id: usize);
    fn counts(&self) -> Counts;
}

struct ResInst {
    /// Two storage buffers (one in place), ping-pong.
    bufs: Vec<wgpu::Buffer>,
    /// binds[k]: bufs[k] -> the other buffer (or the shared scratch); in place: bufs[0].
    binds: Vec<wgpu::BindGroup>,
    staging: wgpu::Buffer,
    front: usize,
    /// The front before the last commit (for the variant stale-read).
    before_commit: Option<usize>,
    sub: Option<Submission>,
}

struct Resident {
    gpu: Gpu,
    mutant: Mutant,
    in_place: bool,
    insts: Vec<Option<ResInst>>,
    /// The scratch buffer of the whole component (variant shared-scratch).
    shared: Option<wgpu::Buffer>,
    c: Counts,
}

impl Resident {
    fn new(gpu: Gpu, mutant: Mutant, in_place: bool) -> Resident {
        let mut c = Counts::default();
        let shared = (mutant == Mutant::SharedScratch).then(|| gpu.storage(&mut c, None));
        Resident { gpu, mutant, in_place: in_place || mutant == Mutant::InPlace, insts: Vec::new(), shared, c }
    }

    fn inst(&mut self, id: usize) -> &mut ResInst {
        self.insts[id].as_mut().expect("the front names live instances only")
    }

    /// The buffer that a step of `id` writes.
    fn scratch(&self, id: usize) -> wgpu::Buffer {
        let i = self.insts[id].as_ref().unwrap();
        match (&self.shared, self.in_place) {
            (Some(s), _) => s.clone(),
            (None, true) => i.bufs[0].clone(),
            (None, false) => i.bufs[1 - i.front].clone(),
        }
    }
}

impl Realization for Resident {
    fn create(&mut self, id: usize, cells: &[u32]) {
        let init = (self.mutant != Mutant::UninitializedDeviceBuffer).then_some(cells);
        let first = self.gpu.storage(&mut self.c, init);
        let mut bufs = vec![first];
        if !self.in_place {
            bufs.push(self.gpu.storage(&mut self.c, None));
        }
        let binds = if self.in_place {
            vec![self.gpu.bind_in_place(&bufs[0])]
        } else {
            (0..2)
                .map(|k| self.gpu.bind_copy(&bufs[k], self.shared.as_ref().unwrap_or(&bufs[1 - k])))
                .collect()
        };
        let staging = self.gpu.staging(&mut self.c);
        assert_eq!(self.insts.len(), id);
        self.insts.push(Some(ResInst { bufs, binds, staging, front: 0, before_commit: None, sub: None }));
    }

    fn submit(&mut self, id: usize) {
        // The instance created last, for the variant wrong-binding.
        let last = self.insts.len() - 1;
        let foreign = match (self.mutant, &self.insts[last]) {
            (Mutant::WrongBinding, Some(o)) if last != id => {
                let dst = self.scratch(id);
                Some(self.gpu.bind_copy(&o.bufs[o.front], &dst))
            }
            _ => None,
        };
        let stale = self.mutant == Mutant::StaleBindGroup;
        let in_place = self.in_place;
        let i = self.insts[id].as_ref().unwrap();
        let bind = match &foreign {
            Some(b) => b,
            None if in_place => &i.binds[0],
            None if stale => &i.binds[0],
            None => &i.binds[i.front],
        };
        let sub = self.gpu.dispatch(&mut self.c, in_place, bind, None);
        self.inst(id).sub = Some(sub);
    }

    fn complete(&mut self, id: usize, ok: bool) -> bool {
        let sub = self.inst(id).sub.take().expect("a submitted step has a submission");
        if self.mutant != Mutant::SubmissionAsCompletion {
            self.gpu.wait(&sub.index);
        }
        let signalled = sub.done.load(Ordering::SeqCst);
        if !ok {
            let target = if self.mutant == Mutant::FaultInCommitted {
                let i = self.insts[id].as_ref().unwrap();
                i.bufs[i.front].clone()
            } else {
                self.scratch(id)
            };
            self.gpu.poison(&mut self.c, &target);
        }
        signalled
    }

    fn commit(&mut self, id: usize) {
        if let Some(shared) = self.shared.clone() {
            let i = self.insts[id].as_ref().unwrap();
            let front = i.bufs[i.front].clone();
            let mut encoder = self.gpu.device.create_command_encoder(&Default::default());
            encoder.copy_buffer_to_buffer(&shared, 0, &front, 0, self.gpu.bytes());
            self.gpu.submit(&mut self.c, encoder);
            return;
        }
        let in_place = self.in_place;
        let i = self.inst(id);
        i.before_commit = Some(i.front);
        if !in_place {
            i.front = 1 - i.front;
        }
    }

    fn discard(&mut self, id: usize) {
        self.inst(id).sub = None;
    }

    fn query(&mut self, id: usize) -> Vec<u32> {
        let stale = self.mutant == Mutant::StaleRead;
        let i = self.insts[id].as_ref().unwrap();
        let k = if stale { i.before_commit.unwrap_or(i.front) } else { i.front };
        let (src, staging) = (i.bufs[k].clone(), i.staging.clone());
        let mut encoder = self.gpu.device.create_command_encoder(&Default::default());
        encoder.copy_buffer_to_buffer(&src, 0, &staging, 0, self.gpu.bytes());
        let sub = self.gpu.submit(&mut self.c, encoder);
        self.gpu.read_back(&mut self.c, &staging, &sub)
    }

    fn reset(&mut self, id: usize, initial: &[u32]) {
        let i = self.insts[id].as_ref().unwrap();
        let front = i.bufs[i.front].clone();
        self.gpu.write(&mut self.c, &front, 0, initial);
        let i = self.inst(id);
        i.before_commit = None;
        i.sub = None;
    }

    fn dispose(&mut self, id: usize) {
        let i = self.insts[id].take().expect("the front names live instances only");
        for b in &i.bufs {
            b.destroy();
        }
        i.staging.destroy();
    }

    fn counts(&self) -> Counts {
        self.c
    }
}

/// The resources of one step of the fresh realization, alive until its completion.
struct FreshStep {
    bufs: [wgpu::Buffer; 3],
    sub: Submission,
    mapped: Arc<AtomicBool>,
}

struct FreshInst {
    committed: Vec<u32>,
    scratch: Vec<u32>,
    step: Option<FreshStep>,
}

struct Fresh {
    gpu: Gpu,
    insts: Vec<Option<FreshInst>>,
    c: Counts,
}

impl Fresh {
    fn inst(&mut self, id: usize) -> &mut FreshInst {
        self.insts[id].as_mut().expect("the front names live instances only")
    }
}

impl Realization for Fresh {
    fn create(&mut self, id: usize, cells: &[u32]) {
        assert_eq!(self.insts.len(), id);
        self.insts.push(Some(FreshInst { committed: cells.to_vec(), scratch: cells.to_vec(), step: None }));
    }

    fn submit(&mut self, id: usize) {
        let committed = self.inst(id).committed.clone();
        let gpu = &self.gpu;
        let src = gpu.storage(&mut self.c, Some(&committed));
        let dst = gpu.storage(&mut self.c, None);
        let staging = gpu.staging(&mut self.c);
        let bind = gpu.bind_copy(&src, &dst);
        let sub = gpu.dispatch(&mut self.c, false, &bind, Some((&dst, &staging)));
        // The flag is set when the mapping succeeds; a step still submitted when its sequence ends
        // is dropped with its buffers, and its mapping then fails, which is not an error here.
        let mapped = Arc::new(AtomicBool::new(false));
        let flag = mapped.clone();
        staging.map_async(wgpu::MapMode::Read, .., move |r| flag.store(r.is_ok(), Ordering::SeqCst));
        self.inst(id).step = Some(FreshStep { bufs: [src, dst, staging], sub, mapped });
    }

    fn complete(&mut self, id: usize, ok: bool) -> bool {
        let step = self.inst(id).step.take().expect("a submitted step has its resources");
        self.gpu.wait(&step.sub.index);
        // The completion signal of this realization is the map callback of the staging buffer.
        let signalled = step.mapped.load(Ordering::SeqCst);
        if signalled {
            self.c.readbacks += 1;
            let out = read_words(&step.bufs[2]);
            step.bufs[2].unmap();
            self.inst(id).scratch = out;
        }
        for b in &step.bufs {
            b.destroy();
        }
        if !ok {
            let n = self.gpu.n;
            for w in self.inst(id).scratch[n / 2..].iter_mut() {
                *w = POISON;
            }
        }
        signalled
    }

    fn commit(&mut self, id: usize) {
        let i = self.inst(id);
        std::mem::swap(&mut i.committed, &mut i.scratch);
    }

    fn discard(&mut self, id: usize) {
        self.inst(id).step = None;
    }

    fn query(&mut self, id: usize) -> Vec<u32> {
        self.inst(id).committed.clone()
    }

    fn reset(&mut self, id: usize, initial: &[u32]) {
        let i = self.inst(id);
        i.committed = initial.to_vec();
        i.step = None;
    }

    fn dispose(&mut self, id: usize) {
        self.insts[id] = None;
    }

    fn counts(&self) -> Counts {
        self.c
    }
}

// ---------------------------------------------------------------------------------------------
// The contract (section 3 of PREREGISTRATION.md): instances, versions, tickets, failures.

#[derive(Clone, Copy, PartialEq)]
enum Pending {
    None,
    Submitted(u64),
    Completed(u64),
    Faulted(u64),
}

impl Pending {
    fn ticket(self) -> Option<u64> {
        match self {
            Pending::None => None,
            Pending::Submitted(t) | Pending::Completed(t) | Pending::Faulted(t) => Some(t),
        }
    }
}

struct Live {
    initial: Vec<u32>,
    version: u64,
    pending: Pending,
}

enum Slot {
    Live(Live),
    Disposed,
}

enum Op {
    Init(Vec<u32>),
    Submit(usize),
    Complete(usize, u64, bool),
    Commit(usize, u64),
    Discard(usize, u64),
    Query(usize, u64),
    Reset(usize),
    Dispose(usize),
}

impl Op {
    fn kind(&self) -> &'static str {
        match self {
            Op::Init(_) => "init",
            Op::Submit(_) => "submit",
            Op::Complete(..) => "complete",
            Op::Commit(..) => "commit",
            Op::Discard(..) => "discard",
            Op::Query(..) => "query",
            Op::Reset(_) => "reset",
            Op::Dispose(_) => "dispose",
        }
    }
}

fn err(name: &str) -> String {
    format!("err {name}")
}

fn cells_text(u: &[u32]) -> String {
    u.iter().map(|c| c.to_string()).collect::<Vec<_>>().join(" ")
}

/// The failure of an operation with ticket `t` on the pending step `p`, if `t` is not its ticket.
fn ticket_failure(p: Pending, t: u64) -> Option<String> {
    match p.ticket() {
        None => Some(err("idle")),
        Some(t2) if t2 != t => Some(err("stale_ticket")),
        Some(_) => None,
    }
}

struct Front {
    n: usize,
    slots: Vec<Slot>,
    next_ticket: u64,
    failed_commit: bool,
    real: Box<dyn Realization>,
    /// Completions reported without the completion signal of their submission.
    unsignalled: u64,
}

impl Front {
    fn new(n: usize, real: Box<dyn Realization>, mutant: Mutant) -> Front {
        Front { n, slots: Vec::new(), next_ticket: 0, failed_commit: mutant == Mutant::FailedCommit, real, unsignalled: 0 }
    }

    fn live(&mut self, id: usize) -> &mut Live {
        match &mut self.slots[id] {
            Slot::Live(l) => l,
            Slot::Disposed => unreachable!("resolved as live before"),
        }
    }

    fn run(&mut self, op: &Op) -> String {
        let id = match op {
            Op::Init(u) => return self.init(u),
            Op::Submit(id) | Op::Complete(id, ..) | Op::Commit(id, _) | Op::Discard(id, _) | Op::Query(id, _) => *id,
            Op::Reset(id) | Op::Dispose(id) => *id,
        };
        match self.slots.get(id) {
            None => return err("uninitialized"),
            Some(Slot::Disposed) => return err("disposed"),
            Some(Slot::Live(_)) => {}
        }
        match *op {
            Op::Init(_) => unreachable!(),
            Op::Submit(id) => self.submit(id),
            Op::Complete(id, t, ok) => self.complete(id, t, ok),
            Op::Commit(id, t) => self.commit(id, t),
            Op::Discard(id, t) => self.discard(id, t),
            Op::Query(id, v) => self.query(id, v),
            Op::Reset(id) => self.reset(id),
            Op::Dispose(id) => self.dispose(id),
        }
    }

    fn init(&mut self, u: &[u32]) -> String {
        if u.len() != self.n {
            return err("bad_init");
        }
        let id = self.slots.len();
        self.real.create(id, u);
        self.slots.push(Slot::Live(Live { initial: u.to_vec(), version: 0, pending: Pending::None }));
        format!("ok created {id}")
    }

    fn submit(&mut self, id: usize) -> String {
        if self.live(id).pending != Pending::None {
            return err("busy");
        }
        let t = self.next_ticket;
        self.real.submit(id);
        self.live(id).pending = Pending::Submitted(t);
        self.next_ticket += 1;
        format!("ok submitted {t}")
    }

    fn complete(&mut self, id: usize, t: u64, ok: bool) -> String {
        let p = self.live(id).pending;
        if let Some(e) = ticket_failure(p, t) {
            return e;
        }
        if !matches!(p, Pending::Submitted(_)) {
            return err("already_completed");
        }
        if !self.real.complete(id, ok) {
            self.unsignalled += 1;
        }
        self.live(id).pending = if ok { Pending::Completed(t) } else { Pending::Faulted(t) };
        format!("ok {} {t}", if ok { "completed" } else { "faulted" })
    }

    fn commit(&mut self, id: usize, t: u64) -> String {
        let p = self.live(id).pending;
        if let Some(e) = ticket_failure(p, t) {
            return e;
        }
        match p {
            Pending::Completed(_) => {}
            Pending::Faulted(_) if self.failed_commit => {}
            Pending::Faulted(_) => return err("step_failed"),
            _ => return err("not_completed"),
        }
        self.real.commit(id);
        let l = self.live(id);
        l.version += 1;
        l.pending = Pending::None;
        format!("ok committed {}", l.version)
    }

    fn discard(&mut self, id: usize, t: u64) -> String {
        let p = self.live(id).pending;
        if let Some(e) = ticket_failure(p, t) {
            return e;
        }
        if matches!(p, Pending::Submitted(_)) {
            return err("busy");
        }
        self.real.discard(id);
        self.live(id).pending = Pending::None;
        format!("ok discarded {t}")
    }

    fn query(&mut self, id: usize, v: u64) -> String {
        let version = self.live(id).version;
        if v == version {
            format!("ok state {v} {}", cells_text(&self.real.query(id)))
        } else if v < version {
            err("stale_version")
        } else {
            err("not_committed")
        }
    }

    fn reset(&mut self, id: usize) -> String {
        if matches!(self.live(id).pending, Pending::Submitted(_)) {
            return err("busy");
        }
        let initial = self.live(id).initial.clone();
        self.real.reset(id, &initial);
        let l = self.live(id);
        l.version = 0;
        l.pending = Pending::None;
        "ok reset".to_string()
    }

    fn dispose(&mut self, id: usize) -> String {
        if matches!(self.live(id).pending, Pending::Submitted(_)) {
            return err("busy");
        }
        self.real.dispose(id);
        self.slots[id] = Slot::Disposed;
        "ok disposed".to_string()
    }
}

// ---------------------------------------------------------------------------------------------
// The trace

fn num<T: std::str::FromStr>(s: Option<&str>, line: &str) -> T {
    s.and_then(|x| x.parse().ok()).unwrap_or_else(|| fail(format!("bad line: {line}")))
}

fn parse_op(text: &str) -> Op {
    let mut w = text.split_whitespace();
    let kind = w.next().unwrap_or("");
    let op = match kind {
        "init" => Op::Init(w.by_ref().map(|x| num(Some(x), text)).collect()),
        "submit" => Op::Submit(num(w.next(), text)),
        "complete" => {
            let id = num(w.next(), text);
            let t = num(w.next(), text);
            let ok: u8 = num(w.next(), text);
            Op::Complete(id, t, ok == 1)
        }
        "commit" => Op::Commit(num(w.next(), text), num(w.next(), text)),
        "discard" => Op::Discard(num(w.next(), text), num(w.next(), text)),
        "query" => Op::Query(num(w.next(), text), num(w.next(), text)),
        "reset" => Op::Reset(num(w.next(), text)),
        "dispose" => Op::Dispose(num(w.next(), text)),
        _ => fail(format!("unknown operation: {text}")),
    };
    if w.next().is_some() {
        fail(format!("trailing words: {text}"));
    }
    op
}

/// The kind of a result line: `ok <observation>` or `err <failure>`.
fn result_kind(r: &str) -> String {
    r.split_whitespace().take(2).collect::<Vec<_>>().join(" ")
}

const KINDS: [&str; 28] = [
    "op init", "op submit", "op complete", "op commit", "op discard", "op query", "op reset", "op dispose",
    "ok created", "ok submitted", "ok completed", "ok faulted", "ok committed", "ok discarded", "ok state",
    "ok reset", "ok disposed", "err uninitialized", "err disposed", "err bad_init", "err busy", "err idle",
    "err stale_ticket", "err already_completed", "err not_completed", "err step_failed", "err not_committed",
    "err stale_version",
];

fn make(real: &str, wgsl: &str, n: usize, mutant: Mutant, dq: &(wgpu::Device, wgpu::Queue)) -> Box<dyn Realization> {
    let gpu = Gpu::new(dq.0.clone(), dq.1.clone(), wgsl, n);
    match real {
        "resident" => Box::new(Resident::new(gpu, mutant, false)),
        "in-place" => Box::new(Resident::new(gpu, mutant, true)),
        "fresh" => Box::new(Fresh { gpu, insts: Vec::new(), c: Counts::default() }),
        r => fail(format!("unknown realization {r}")),
    }
}

fn diff(args: &[String]) {
    let (wgsl_path, trace_path) = match args {
        [w, t, ..] => (w, t),
        _ => fail("usage: lifecycle diff WGSL TRACE [--realization resident|fresh] [--mutant VARIANT]".to_string()),
    };
    let mut real = "resident".to_string();
    let mut mutant = (Mutant::None, "none");
    let mut rest = &args[2..];
    while let [flag, v, tail @ ..] = rest {
        match flag.as_str() {
            "--realization" if v == "resident" || v == "fresh" => real = v.clone(),
            "--mutant" => match MUTANTS.iter().find(|(n, _)| n == v) {
                Some((n, m)) => mutant = (*m, n),
                None => fail(format!("unknown variant {v}")),
            },
            _ => fail(format!("unknown option {flag} {v}")),
        }
        rest = tail;
    }
    if !rest.is_empty() || (mutant.0 != Mutant::None && real != "resident") {
        fail("the variants are of the resident realization; options come in pairs".to_string());
    }
    let wgsl = std::fs::read_to_string(wgsl_path).unwrap_or_else(|e| fail(format!("{wgsl_path}: {e}")));
    let text = std::fs::read_to_string(trace_path).unwrap_or_else(|e| fail(format!("{trace_path}: {e}")));
    let dq = device();

    let mut front: Option<Front> = None;
    let mut totals = Counts::default();
    let (mut sequences, mut operations, mut mismatched_ops, mut mismatched_seqs) = (0u64, 0u64, 0u64, 0u64);
    let mut this_seq = false;
    let mut first: Option<String> = None;
    let mut coverage: BTreeMap<String, u64> = BTreeMap::new();
    let mut unsignalled = 0u64;
    let mut finish = |front: &mut Option<Front>, totals: &mut Counts| {
        if let Some(f) = front.take() {
            unsignalled += f.unsignalled;
            let c = f.real.counts();
            totals.buffers += c.buffers;
            totals.uploads += c.uploads;
            totals.readbacks += c.readbacks;
            totals.dispatches += c.dispatches;
            totals.submissions += c.submissions;
        }
    };
    for line in text.lines() {
        if line.starts_with("seq ") {
            mismatched_seqs += this_seq as u64;
            this_seq = false;
            sequences += 1;
            finish(&mut front, &mut totals);
            front = Some(Front::new(TRACE_CELLS, make(&real, &wgsl, TRACE_CELLS, mutant.0, &dq), mutant.0));
            continue;
        }
        let (op_text, expected) = line.split_once(" => ").unwrap_or_else(|| fail(format!("bad line: {line}")));
        let f = front.as_mut().unwrap_or_else(|| fail("an operation before the first sequence".to_string()));
        let op = parse_op(op_text);
        *coverage.entry(format!("op {}", op.kind())).or_insert(0) += 1;
        *coverage.entry(result_kind(expected)).or_insert(0) += 1;
        let got = f.run(&op);
        operations += 1;
        if got != expected {
            mismatched_ops += 1;
            this_seq = true;
            if first.is_none() {
                first = Some(format!("sequence {}: {op_text}: expected {expected}, got {got}", sequences - 1));
            }
        }
    }
    mismatched_seqs += this_seq as u64;
    finish(&mut front, &mut totals);
    drop(finish);

    if mutant.0 == Mutant::None {
        println!("realization {real}: sequences: {sequences}, operations: {operations}");
        for (k, n) in &coverage {
            println!("coverage {k}: {n}");
        }
        let missing: Vec<&str> = KINDS.iter().copied().filter(|k| !coverage.contains_key(*k)).collect();
        let unknown: Vec<&String> = coverage.keys().filter(|k| !KINDS.contains(&k.as_str())).collect();
        println!("realization {real}: kinds covered: {} of {}", KINDS.len() - missing.len(), KINDS.len());
        println!("realization {real}: mismatched operations: {mismatched_ops} in {mismatched_seqs} sequences");
        println!("realization {real}: completions without a signal: {unsignalled}");
        println!("realization {real}: device work: {}", totals.text());
        if let Some(m) = &first {
            println!("first mismatch: {m}");
        }
        if mismatched_ops != 0 || unsignalled != 0 || !missing.is_empty() || !unknown.is_empty() {
            if !missing.is_empty() {
                println!("kinds that do not occur: {missing:?}");
            }
            if !unknown.is_empty() {
                println!("kinds not in the contract: {unknown:?}");
            }
            exit(1);
        }
    } else {
        let name = mutant.1;
        // The number of completions without a signal varies between runs (wgpu also runs the
        // work-done callbacks of finished submissions during later submissions), so it is printed
        // apart from what detected the variant.
        let by = match (mismatched_seqs > 0, unsignalled > 0) {
            (true, true) => "trace and signal",
            (true, false) => "trace",
            (false, true) => "signal",
            (false, false) => "none",
        };
        println!("mutant {name}: differs in {mismatched_seqs} of {sequences} sequences ({mismatched_ops} operations), detected by {by}");
        println!("mutant {name}: completions without a signal: {unsignalled}");
        if let Some(m) = &first {
            println!("first mismatch: {m}");
        }
        if mismatched_seqs == 0 && unsignalled == 0 {
            println!("mutant {name}: not detected");
            exit(1);
        }
        // Section 4 of PREREGISTRATION-gpu.md allows detection by the signal alone for
        // submission-as-completion only; every other variant must change the trace.
        if mismatched_seqs == 0 && name != "submission-as-completion" {
            println!("mutant {name}: detected by the signal alone, which only submission-as-completion may be");
            exit(1);
        }
    }
}

// ---------------------------------------------------------------------------------------------
// Measurements (section 6 of PREREGISTRATION-gpu.md)

const SIZES: [usize; 3] = [8, 16, 32];
const STEP_COUNTS: [u64; 2] = [16, 256];
const REPEATS: usize = 5;

/// One step of the generated Rust heat_advance on `u` (`u.len()` cells).
fn cpu_step(u: &mut [u32]) {
    match u.len() {
        8 => n8::heat_advance(u.try_into().unwrap()),
        16 => n16::heat_advance(u.try_into().unwrap()),
        32 => n32::heat_advance(u.try_into().unwrap()),
        n => fail(format!("no generated Rust for {n} cells")),
    }
}

/// `count` words below 2^24 from splitmix64 started at `seed`.
fn cells(seed: u64, count: usize) -> Vec<u32> {
    let mut s = seed;
    (0..count)
        .map(|_| {
            s = s.wrapping_add(0x9e37_79b9_7f4a_7c15);
            let mut z = s;
            z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
            z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
            z ^= z >> 31;
            (z as u32) >> 8
        })
        .collect()
}

fn expect_ok(r: String, prefix: &str) {
    if !r.starts_with(prefix) {
        fail(format!("the measured workload got {r}, expected {prefix}"));
    }
}

fn measure(args: &[String]) {
    let dir = match args {
        [d] => d,
        _ => fail("usage: lifecycle measure DIR".to_string()),
    };
    let dq = device();
    let mut failed = false;
    for &n in &SIZES {
        let path = format!("{dir}/n{n}/heat_grid.wesl");
        let wgsl = std::fs::read_to_string(&path).unwrap_or_else(|e| fail(format!("{path}: {e}")));
        let initial = cells(0x4c49_4645 + n as u64, n);
        for &steps in &STEP_COUNTS {
            let mut expected = initial.clone();
            for _ in 0..steps {
                cpu_step(&mut expected);
            }
            for real in ["fresh", "resident", "in-place"] {
                let mut times = Vec::new();
                let mut summary: Option<(Counts, Counts, u64)> = None;
                for _ in 0..REPEATS {
                    let mut f = Front::new(n, make(real, &wgsl, n, Mutant::None, &dq), Mutant::None);
                    expect_ok(f.run(&Op::Init(initial.clone())), "ok created 0");
                    let before = f.real.counts();
                    let start = Instant::now();
                    for k in 0..steps {
                        expect_ok(f.run(&Op::Submit(0)), "ok submitted");
                        expect_ok(f.run(&Op::Complete(0, k, true)), "ok completed");
                        expect_ok(f.run(&Op::Commit(0, k)), "ok committed");
                    }
                    let looped = f.real.counts();
                    let got = f.run(&Op::Query(0, steps));
                    let elapsed = start.elapsed();
                    times.push(elapsed.as_secs_f64() * 1e3 / steps as f64);
                    let want = format!("ok state {steps} {}", cells_text(&expected));
                    let mismatched = match got.strip_prefix(&format!("ok state {steps} ")) {
                        Some(rest) => {
                            let g: Vec<&str> = rest.split(' ').collect();
                            let w: Vec<String> = expected.iter().map(|c| c.to_string()).collect();
                            (0..n).filter(|&k| g.get(k).copied() != Some(w[k].as_str())).count() as u64
                        }
                        None => n as u64,
                    };
                    if got != want && mismatched == 0 {
                        fail(format!("unexpected answer of the final query: {got}"));
                    }
                    if f.unsignalled != 0 {
                        fail(format!("{} completions without a signal in a measured run", f.unsignalled));
                    }
                    let run = f.real.counts();
                    let per_loop = looped.minus(before);
                    let this = (per_loop, run, mismatched);
                    if let Some(prev) = &summary {
                        if prev.0.text() != this.0.text() || prev.1.text() != this.1.text() || prev.2 != this.2 {
                            fail("the counts differ between repeats".to_string());
                        }
                    }
                    summary = Some(this);
                }
                let (per_loop, run, mismatched) = summary.unwrap();
                let whole = [
                    per_loop.buffers,
                    per_loop.uploads,
                    per_loop.readbacks,
                    per_loop.dispatches,
                    per_loop.submissions,
                ]
                .iter()
                .all(|x| x % steps == 0);
                let per = |x: u64| x / steps;
                println!(
                    "measure {real} n{n} steps{steps}: {mismatched} mismatched cells; per step: buffers {}, uploads {}, readbacks {}, dispatches {}, submissions {}; per run: {}",
                    per(per_loop.buffers),
                    per(per_loop.uploads),
                    per(per_loop.readbacks),
                    per(per_loop.dispatches),
                    per(per_loop.submissions),
                    run.text()
                );
                times.sort_by(|a, b| a.partial_cmp(b).unwrap());
                println!("time {real} n{n} steps{steps}: median {:.4} ms per step of {REPEATS} runs", times[REPEATS / 2]);
                if mismatched != 0 || !whole {
                    failed = true;
                }
            }
        }
    }
    if failed {
        println!("FAILED: a final state differs from the CPU, or a count is not the same at every step");
        exit(1);
    }
    println!("measure: every final state equal to the CPU");
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    match args.get(1).map(String::as_str) {
        Some("diff") => diff(&args[2..]),
        Some("measure") => measure(&args[2..]),
        _ => fail("usage: lifecycle (diff WGSL TRACE [--realization R] [--mutant V] | measure DIR)".to_string()),
    }
}
