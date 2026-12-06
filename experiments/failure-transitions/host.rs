//! A CPU host of the failure-dependent transitions of PREREGISTRATION.md (section 3), written from
//! its tables and not from the Lean code, and the differential test against the trace of the Lean
//! model (`lake exe generate trace`).
//!
//! The host simulates the device on the CPU and realizes each injection:
//! - memory comes from a capped allocator (`Vec::try_reserve_exact` against a budget); an
//!   injected `resource` sets the budget to zero for that allocation, which is then refused;
//! - a heat instance keeps its committed cells; a job allocates a scratch buffer and a checkpoint
//!   (the cells after the last completed step) and runs the emitted `heat_advance` (crate
//!   `heat_grid`) step by step on the scratch buffer; before each step the host checks the
//!   declared failure `range` (a cell at or above 2^24) on its input; `retry r` runs `r` attempts
//!   that each write the scratch buffer and are rejected, then one from the committed cells (if
//!   `r <= R`); `fault j` stops while running step `j` and overwrites half of the scratch buffer;
//!   a commit takes the scratch buffer (all steps) or the checkpoint (a declared prefix);
//! - a pattern instance keeps its parameters and pixels with their stamps; values are computed by
//!   the emitted `tile_pattern_masked_pixel` (crate `tile_pattern_pixel`); the cache is a hash map
//!   from (instance, x, y, profile) to the stamps and the value;
//! - `lose` poisons every buffer of every live instance and marks it lost; `reinit` allocates new
//!   buffers and writes the host-held initial data into them.
//!
//! Usage: host TRACE [--mutant VARIANT]. Every sequence of the trace starts from a new host. On
//! every `query_value` the answered value is also compared with a direct call of the emitted
//! function on the host's own semantic state. Exit code: without --mutant, 0 when every result
//! equals the trace, no direct call differs and every kind occurs, 1 otherwise; with --mutant, 0
//! when the variant differs in at least one sequence (it is detected), 1 when it is not; 2 on a
//! usage or input error. The variants are the negative controls of section 6 of
//! PREREGISTRATION.md.

use std::collections::{BTreeMap, HashMap};
use std::fs;
use std::process::exit;

use heat_grid::heat_advance;
use tile_pattern_pixel::tile_pattern_masked_pixel;

/// The cells of a heat state, the retry bound and the largest number of steps of a job.
const N: usize = 8;
const R: u64 = 2;
const K: u64 = 3;
/// 2^(32 - s) with s = 8: below it, heat-grid proves the u32 step exact.
const BOUND: u32 = 1 << 24;
/// What a loss or a fault leaves in a buffer.
const POISON: u32 = 0xDEAD_BEEF;
/// The memory of the simulated device, in u32 words.
const BUDGET: usize = 1 << 20;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Mutant {
    None,
    CommitOnFailure,
    PublishOnFailure,
    RetryDoubleApply,
    StaleServed,
    LossRecoverable,
    PrefixOvercommit,
    RecoveryKeepsFaultedState,
    FallbackInPlace,
}

const MUTANTS: [(&str, Mutant); 8] = [
    ("commit-on-failure", Mutant::CommitOnFailure),
    ("publish-on-failure", Mutant::PublishOnFailure),
    ("retry-double-apply", Mutant::RetryDoubleApply),
    ("stale-served", Mutant::StaleServed),
    ("loss-recoverable", Mutant::LossRecoverable),
    ("prefix-overcommit", Mutant::PrefixOvercommit),
    ("recovery-keeps-faulted-state", Mutant::RecoveryKeepsFaultedState),
    ("fallback-in-place", Mutant::FallbackInPlace),
];

type Res = Result<String, String>;

fn fail(s: &str) -> Res {
    Err(s.to_string())
}

/// A capped allocator: every buffer is reserved with `try_reserve_exact` against the budget.
struct Allocator {
    budget: usize,
}

impl Allocator {
    /// A buffer of `n` words, or `None` when refused. `refuse` (the injection `resource`) sets the
    /// budget to zero for this allocation.
    fn alloc(&mut self, n: usize, refuse: bool) -> Option<Vec<u32>> {
        let saved = self.budget;
        if refuse {
            self.budget = 0;
        }
        let mut v: Vec<u32> = Vec::new();
        let ok = n <= self.budget && v.try_reserve_exact(n).is_ok();
        if refuse {
            self.budget = saved;
        }
        if !ok {
            return None;
        }
        self.budget -= n;
        v.resize(n, 0);
        Some(v)
    }
    fn free(&mut self, n: usize) {
        self.budget += n;
    }
}

fn cells_of(v: &[u32]) -> [u32; N] {
    let mut a = [0u32; N];
    a.copy_from_slice(&v[..N]);
    a
}

/// The index of the first cell at or above the bound.
fn first_high(u: &[u32; N]) -> Option<usize> {
    u.iter().position(|&c| c >= BOUND)
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Mode {
    All,
    Prefix,
}

#[derive(Clone, PartialEq, Eq, Debug)]
enum HPhase {
    Submitted,
    Completed,
    Failed(u64, String),
}

struct HJob {
    ticket: u64,
    k: u64,
    mode: Mode,
    phase: HPhase,
    /// The scratch buffer and the checkpoint (the cells after the last completed step).
    scratch: Vec<u32>,
    prev: Vec<u32>,
    /// The variant fallback-in-place: no scratch buffer, the steps run on the committed cells.
    in_place: bool,
}

struct HeatInst {
    /// Host-held initial data, which a loss does not destroy.
    init: [u32; N],
    cells: Vec<u32>,
    version: u64,
    lost: bool,
    job: Option<HJob>,
}

enum HSlot {
    Live(HeatInst),
    Disposed,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
enum Prof {
    Exact,
    Preview,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum PPhase {
    Submitted,
    Completed(u32),
    /// A faulted computation, with the partial value it had written.
    Faulted(u32),
}

#[derive(Clone, Debug)]
struct PJob {
    ticket: u64,
    x: u64,
    y: u64,
    prof: Prof,
    stamps: [u64; 6],
    vals: [u32; 6],
    phase: PPhase,
}

/// The number of parameters before the pixels: g0, g1, mask, scale, amp.
const PARAMS: usize = 5;

struct PatInst {
    w: u64,
    h: u64,
    /// Host-held initial data.
    init: Vec<u32>,
    val: Vec<u32>,
    stamp: Vec<u64>,
    jobs: Vec<PJob>,
    lost: bool,
}

enum PSlot {
    Live(PatInst),
    Disposed,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
struct Key {
    id: u64,
    x: u64,
    y: u64,
    prof: Prof,
}

#[derive(Clone, Debug)]
struct Entry {
    stamps: [u64; 6],
    value: u32,
    /// The index of the operation that stored it, for the coverage of section 5.2.
    time: u64,
}

/// The calls of the generated functions, for the measurement.
#[derive(Default, Clone, Copy)]
struct Calls {
    heat: u64,
    pixel: u64,
}

struct Host {
    mutant: Mutant,
    mem: Allocator,
    heat: Vec<HSlot>,
    pat: Vec<PSlot>,
    next_ticket: u64,
    pat_ticket: u64,
    next_stamp: u64,
    cache: HashMap<Key, Entry>,
    calls: Calls,
    /// The index of the current operation, and of the last successful reinit of each pattern
    /// instance.
    now: u64,
    reinit_at: HashMap<u64, u64>,
    /// Set by an operation for the coverage: a commit of a declared prefix, a query_value miss
    /// whose key had an entry stored before the last reinit of its instance.
    special: Vec<&'static str>,
    /// Measured, for information: the versions of the heat instances lost, and the cache entries
    /// of the pattern instances lost.
    lost_steps: u64,
    orphaned: u64,
}

fn eval(prof: Prof, x: u64, y: u64, v: &[u32; 6]) -> u32 {
    let amp = match prof {
        Prof::Exact => v[4],
        Prof::Preview => v[4] / 16 * 16,
    };
    tile_pattern_masked_pixel(v[0], v[1], x as u32, y as u32, v[2], v[3], amp, v[5])
}

impl PatInst {
    fn deps(&self, x: u64, y: u64) -> [usize; 6] {
        [0, 1, 2, 3, 4, PARAMS + (y * self.w + x) as usize]
    }
    fn cur(&self, x: u64, y: u64) -> [u64; 6] {
        self.deps(x, y).map(|d| self.stamp[d])
    }
    fn vals(&self, x: u64, y: u64) -> [u32; 6] {
        self.deps(x, y).map(|d| self.val[d])
    }
    fn in_range(&self, x: u64, y: u64) -> bool {
        x < self.w && y < self.h
    }
    fn busy(&self) -> bool {
        self.jobs.iter().any(|j| j.phase == PPhase::Submitted)
    }
    fn job(&self, t: u64) -> Option<usize> {
        self.jobs.iter().position(|j| j.ticket == t)
    }
    /// Ends every submitted computation as a fault (after a loss).
    fn drain(&mut self) {
        for j in self.jobs.iter_mut() {
            if j.phase == PPhase::Submitted {
                j.phase = PPhase::Faulted(0);
            }
        }
    }
}

/// The outcome of running a job.
enum Run {
    Done,
    Failed(u64, String),
}

impl Host {
    fn new(mutant: Mutant) -> Host {
        Host {
            mutant,
            mem: Allocator { budget: BUDGET },
            heat: Vec::new(),
            pat: Vec::new(),
            next_ticket: 0,
            pat_ticket: 0,
            next_stamp: 0,
            cache: HashMap::new(),
            calls: Calls::default(),
            now: 0,
            reinit_at: HashMap::new(),
            special: Vec::new(),
            lost_steps: 0,
            orphaned: 0,
        }
    }

    /// An allocation of `n` words with the injection `resource`: the allocator refuses it.
    fn refused(&mut self, n: usize) -> Res {
        match self.mem.alloc(n, true) {
            None => fail("out_of_memory"),
            Some(b) => {
                self.mem.free(b.len());
                fail("allocator granted a refused allocation")
            }
        }
    }

    fn fresh(&mut self) -> u64 {
        let s = self.next_stamp;
        self.next_stamp += 1;
        s
    }

    /// The heat instance `id`, live, lost or not.
    fn heat_any(&mut self, id: u64) -> Result<&mut HeatInst, String> {
        match self.heat.get_mut(id as usize) {
            None => Err("heat.uninitialized".into()),
            Some(HSlot::Disposed) => Err("heat.disposed".into()),
            Some(HSlot::Live(i)) => Ok(i),
        }
    }

    /// The heat instance `id`, live and not lost.
    fn heat_live(&mut self, id: u64) -> Result<&mut HeatInst, String> {
        let i = self.heat_any(id)?;
        if i.lost {
            return Err("device_lost".into());
        }
        Ok(i)
    }

    fn pat_any(&mut self, id: u64) -> Result<&mut PatInst, String> {
        match self.pat.get_mut(id as usize) {
            None => Err("pattern.uninitialized".into()),
            Some(PSlot::Disposed) => Err("pattern.disposed".into()),
            Some(PSlot::Live(i)) => Ok(i),
        }
    }

    fn pat_live(&mut self, id: u64) -> Result<&mut PatInst, String> {
        let i = self.pat_any(id)?;
        if i.lost {
            return Err("device_lost".into());
        }
        Ok(i)
    }

    fn free_job(&mut self, id: u64) {
        if let Ok(i) = self.heat_any(id) {
            if let Some(j) = i.job.take() {
                let n = j.scratch.len() + j.prev.len();
                self.mem.free(n);
            }
        }
    }

    // ---- heat part ----

    fn init_heat(&mut self, refuse: bool, u: Vec<u32>) -> Res {
        if refuse {
            // The allocation of the committed buffer is refused.
            return self.refused(N);
        }
        if u.len() != N {
            return fail("heat.bad_init");
        }
        let mut cells = self.mem.alloc(N, false).ok_or("out_of_memory")?;
        cells.copy_from_slice(&u);
        let id = self.heat.len();
        self.heat.push(HSlot::Live(HeatInst { init: cells_of(&u), cells, version: 0, lost: false, job: None }));
        Ok(format!("heat.created {id}"))
    }

    fn submit_step(&mut self, id: u64, k: u64, mode: Mode, refuse: bool) -> Res {
        let t = self.next_ticket;
        let mutant = self.mutant;
        self.heat_live(id)?;
        if k == 0 || k > K {
            return fail("unsupported");
        }
        if self.heat_live(id)?.job.is_some() {
            return fail("heat.busy");
        }
        let job = match self.mem.alloc(2 * N, refuse) {
            Some(mut b) => {
                let prev = b.split_off(N);
                HJob { ticket: t, k, mode, phase: HPhase::Submitted, scratch: b, prev, in_place: false }
            }
            None if mutant == Mutant::FallbackInPlace => HJob {
                ticket: t,
                k,
                mode,
                phase: HPhase::Submitted,
                scratch: Vec::new(),
                prev: Vec::new(),
                in_place: true,
            },
            None => return fail("out_of_memory"),
        };
        self.heat_live(id)?.job = Some(job);
        self.next_ticket += 1;
        Ok(format!("submitted {t}"))
    }

    /// Runs the `k` steps of a job on `buf` from its current content, checking the declared
    /// failure on the input of each step; a fault at step `fault` stops while running it. `prev`
    /// keeps the cells after the last completed step.
    fn run_steps(calls: &mut Calls, buf: &mut [u32; N], prev: &mut [u32; N], k: u64, fault: Option<u64>) -> Run {
        for i in 0..k {
            *prev = *buf;
            if let Some(p) = first_high(buf) {
                // The declared failure: the step runs and its u32 result may have wrapped; it is
                // kept in the scratch buffer, not committed.
                calls.heat += 1;
                heat_advance(buf);
                return Run::Failed(i, format!("declared range {p} realization"));
            }
            calls.heat += 1;
            heat_advance(buf);
            if fault == Some(i) {
                // The device stopped while running step i: half of the scratch buffer is garbage.
                for c in buf[N / 2..].iter_mut() {
                    *c = POISON;
                }
                return Run::Failed(i, "device_fault".into());
            }
        }
        Run::Done
    }

    fn complete_step(&mut self, id: u64, t: u64, inj: &Inj) -> Res {
        let mutant = self.mutant;
        let mut calls = self.calls;
        let i = self.heat_live(id)?;
        let committed = cells_of(&i.cells);
        let job = i.job.as_mut().ok_or("heat.idle")?;
        if job.ticket != t {
            return fail("heat.stale_ticket");
        }
        if job.phase != HPhase::Submitted {
            return fail("heat.already_completed");
        }
        let mut buf = committed;
        let mut prev = committed;
        let run = match *inj {
            Inj::Ok => Host::run_steps(&mut calls, &mut buf, &mut prev, job.k, None),
            Inj::Retry(r) => {
                // r attempts write the scratch buffer and are rejected (at most R + 1 are tried).
                for _ in 0..r.min(R + 1) {
                    buf = committed;
                    calls.heat += 1;
                    heat_advance(&mut buf);
                }
                if r <= R {
                    if mutant != Mutant::RetryDoubleApply {
                        buf = committed;
                    }
                    Host::run_steps(&mut calls, &mut buf, &mut prev, job.k, None)
                } else {
                    Run::Failed(0, "retry_exhausted".into())
                }
            }
            Inj::Fault(j) => Host::run_steps(&mut calls, &mut buf, &mut prev, job.k, Some(j.min(job.k - 1))),
        };
        let out = match run {
            Run::Done => {
                job.phase = HPhase::Completed;
                format!("completed {t}")
            }
            Run::Failed(j, cause) => {
                let s = format!("failed {t} {j} {cause}");
                job.phase = HPhase::Failed(j, cause);
                s
            }
        };
        if job.in_place {
            // The variant fallback-in-place: the steps ran on the committed buffer.
            i.cells.copy_from_slice(&buf);
        } else {
            job.scratch.copy_from_slice(&buf);
            job.prev.copy_from_slice(&prev);
        }
        self.calls = calls;
        Ok(out)
    }

    fn commit(&mut self, id: u64, t: u64) -> Res {
        let mutant = self.mutant;
        let i = self.heat_live(id)?;
        let job = i.job.as_ref().ok_or("heat.idle")?;
        if job.ticket != t {
            return fail("heat.stale_ticket");
        }
        let (src, n, special): (&Vec<u32>, u64, bool) = match (&job.phase, job.mode) {
            (HPhase::Submitted, _) => return fail("heat.not_completed"),
            (HPhase::Completed, _) => (&job.scratch, job.k, false),
            (HPhase::Failed(j, _), Mode::Prefix) if *j >= 1 => {
                if mutant == Mutant::PrefixOvercommit {
                    (&job.scratch, j + 1, true)
                } else {
                    (&job.prev, *j, true)
                }
            }
            (HPhase::Failed(_, _), _) if mutant == Mutant::CommitOnFailure => (&job.scratch, job.k, false),
            (HPhase::Failed(_, _), _) => return fail("heat.step_failed"),
        };
        if !job.in_place {
            let src = src.clone();
            i.cells.copy_from_slice(&src);
        }
        i.version += n;
        let v = i.version;
        self.free_job(id);
        if special {
            self.special.push("special commit-prefix");
        }
        Ok(format!("committed {v}"))
    }

    fn discard_step(&mut self, id: u64, t: u64) -> Res {
        let i = self.heat_live(id)?;
        let job = i.job.as_ref().ok_or("heat.idle")?;
        if job.ticket != t {
            return fail("heat.stale_ticket");
        }
        if job.phase == HPhase::Submitted {
            return fail("heat.busy");
        }
        self.free_job(id);
        Ok(format!("discarded {t}"))
    }

    fn query_state(&mut self, id: u64, v: u64) -> Res {
        let i = self.heat_live(id)?;
        if v == i.version {
            Ok(format!("heat.state {v} {}", cells_text(&i.cells)))
        } else if v < i.version {
            fail("heat.stale_version")
        } else {
            fail("heat.not_committed")
        }
    }

    fn reset_heat(&mut self, id: u64) -> Res {
        let i = self.heat_live(id)?;
        if matches!(&i.job, Some(j) if j.phase == HPhase::Submitted) {
            return fail("heat.busy");
        }
        let init = i.init;
        i.cells.copy_from_slice(&init);
        i.version = 0;
        self.free_job(id);
        Ok("heat.reset".into())
    }

    fn reinit_heat(&mut self, id: u64, refuse: bool) -> Res {
        let mutant = self.mutant;
        if !self.heat_any(id)?.lost {
            return fail("not_lost");
        }
        let mut cells = self.mem.alloc(N, refuse).ok_or("out_of_memory")?;
        let i = self.heat_any(id)?;
        if mutant == Mutant::RecoveryKeepsFaultedState {
            // The new buffer is not written: it holds what the loss left.
            cells.copy_from_slice(&i.cells);
        } else {
            cells.copy_from_slice(&i.init);
        }
        let old = std::mem::replace(&mut i.cells, cells);
        i.version = 0;
        i.lost = false;
        self.mem.free(old.len());
        self.free_job(id);
        Ok("reinitialized".into())
    }

    fn dispose_heat(&mut self, id: u64) -> Res {
        let i = self.heat_any(id)?;
        if !i.lost && matches!(&i.job, Some(j) if j.phase == HPhase::Submitted) {
            return fail("heat.busy");
        }
        let n = i.cells.len();
        self.free_job(id);
        self.mem.free(n);
        self.heat[id as usize] = HSlot::Disposed;
        Ok("heat.disposed".into())
    }

    // ---- pattern part ----

    fn init_pattern(&mut self, refuse: bool, w: u64, h: u64, vs: Vec<u32>) -> Res {
        if refuse {
            return self.refused(vs.len().max(1));
        }
        if w == 0 || h == 0 || vs.len() as u64 != PARAMS as u64 + w * h {
            return fail("pattern.bad_init");
        }
        let mut val = self.mem.alloc(vs.len(), false).ok_or("out_of_memory")?;
        val.copy_from_slice(&vs);
        let s = self.fresh();
        let id = self.pat.len();
        let n = vs.len();
        self.pat.push(PSlot::Live(PatInst { w, h, init: vs, val, stamp: vec![s; n], jobs: Vec::new(), lost: false }));
        Ok(format!("pattern.created {id}"))
    }

    fn write_dep(&mut self, id: u64, d: usize, v: Option<u32>) {
        let s = self.fresh();
        if let Ok(i) = self.pat_live(id) {
            if let Some(v) = v {
                i.val[d] = v;
            }
            i.stamp[d] = s;
        }
    }

    fn query_value(&mut self, id: u64, x: u64, y: u64, prof: Prof, fail_policy: bool, refuse: bool) -> Res {
        let mutant = self.mutant;
        let i = self.pat_live(id)?;
        if !i.in_range(x, y) {
            return fail("pattern.out_of_range");
        }
        let (cur, vals) = (i.cur(x, y), i.vals(x, y));
        let reinit = self.reinit_at.get(&id).copied();
        let k = Key { id, x, y, prof };
        if let Some(e) = self.cache.get(&k) {
            let stale = e.stamps != cur;
            if stale && fail_policy {
                if mutant == Mutant::StaleServed {
                    return Ok(format!("pattern.value {} hit", e.value));
                }
                return fail("stale_cache");
            }
            let valid = if mutant == Mutant::StaleServed { e.stamps[5] == cur[5] } else { !stale };
            if valid {
                return Ok(format!("pattern.value {} hit", e.value));
            }
            if matches!(reinit, Some(r) if e.time < r) {
                self.special.push("special reinit-key-miss");
            }
        }
        self.calls.pixel += 1;
        let v = eval(prof, x, y, &vals);
        if refuse {
            // The insertion is refused: the value is answered, the key keeps no entry.
            self.cache.remove(&k);
        } else {
            self.cache.insert(k, Entry { stamps: cur, value: v, time: self.now });
        }
        Ok(format!("pattern.value {v} miss"))
    }

    fn submit_value(&mut self, id: u64, x: u64, y: u64, prof: Prof, refuse: bool) -> Res {
        let t = self.pat_ticket;
        let i = self.pat_live(id)?;
        if !i.in_range(x, y) {
            return fail("pattern.out_of_range");
        }
        if refuse {
            // The buffer of the computation is refused.
            return self.refused(1);
        }
        let i = self.pat_live(id)?;
        let (stamps, vals) = (i.cur(x, y), i.vals(x, y));
        i.jobs.push(PJob { ticket: t, x, y, prof, stamps, vals, phase: PPhase::Submitted });
        self.pat_ticket += 1;
        Ok(format!("pattern.submitted {t}"))
    }

    fn complete_value(&mut self, id: u64, t: u64, inj: &Inj) -> Res {
        let mut calls = self.calls;
        let i = self.pat_live(id)?;
        let j = i.job(t).ok_or("pattern.stale_ticket")?;
        let job = &mut i.jobs[j];
        if job.phase != PPhase::Submitted {
            return fail("pattern.already_completed");
        }
        let out = match *inj {
            Inj::Retry(r) if r > R => {
                for _ in 0..R + 1 {
                    calls.pixel += 1;
                    let _ = eval(job.prof, job.x, job.y, &job.vals);
                }
                job.phase = PPhase::Faulted(0);
                format!("failed {t} 0 retry_exhausted")
            }
            Inj::Fault(_) => {
                // The computation stopped after writing the low lanes of its input pixel.
                job.phase = PPhase::Faulted(job.vals[5] & 0xFFFF);
                format!("failed {t} 0 device_fault")
            }
            _ => {
                if let Inj::Retry(r) = *inj {
                    for _ in 0..r {
                        calls.pixel += 1;
                        let _ = eval(job.prof, job.x, job.y, &job.vals);
                    }
                }
                calls.pixel += 1;
                job.phase = PPhase::Completed(eval(job.prof, job.x, job.y, &job.vals));
                format!("completed {t}")
            }
        };
        self.calls = calls;
        Ok(out)
    }

    fn publish(&mut self, id: u64, t: u64) -> Res {
        let mutant = self.mutant;
        let now = self.now;
        let i = self.pat_live(id)?;
        let j = i.job(t).ok_or("pattern.stale_ticket")?;
        let job = i.jobs[j].clone();
        let cur = i.cur(job.x, job.y);
        let value = match job.phase {
            PPhase::Completed(r) if job.stamps == cur => r,
            PPhase::Completed(_) => return fail("pattern.stale_version"),
            PPhase::Submitted => return fail("pattern.not_completed"),
            PPhase::Faulted(partial) if mutant == Mutant::PublishOnFailure => partial,
            PPhase::Faulted(_) => return fail("pattern.step_failed"),
        };
        i.jobs.remove(j);
        let k = Key { id, x: job.x, y: job.y, prof: job.prof };
        self.cache.insert(k, Entry { stamps: job.stamps, value, time: now });
        Ok(format!("pattern.published {t}"))
    }

    fn discard_value(&mut self, id: u64, t: u64) -> Res {
        let i = self.pat_live(id)?;
        let j = i.job(t).ok_or("pattern.stale_ticket")?;
        if i.jobs[j].phase == PPhase::Submitted {
            return fail("pattern.busy");
        }
        i.jobs.remove(j);
        Ok(format!("pattern.discarded {t}"))
    }

    /// The reset of a pattern instance: its initial data, one fresh stamp, no computation.
    fn restore(&mut self, id: u64, write_init: bool) {
        let s = self.fresh();
        if let Ok(i) = self.pat_any(id) {
            if write_init {
                let init = i.init.clone();
                i.val.copy_from_slice(&init);
            }
            i.stamp.iter_mut().for_each(|t| *t = s);
            i.jobs.clear();
        }
    }

    fn reset_pattern(&mut self, id: u64) -> Res {
        if self.pat_live(id)?.busy() {
            return fail("pattern.busy");
        }
        self.restore(id, true);
        Ok("pattern.reset".into())
    }

    fn reinit_pattern(&mut self, id: u64, refuse: bool) -> Res {
        let mutant = self.mutant;
        let i = self.pat_any(id)?;
        if !i.lost {
            return fail("not_lost");
        }
        let n = i.val.len();
        let mut val = self.mem.alloc(n, refuse).ok_or("out_of_memory")?;
        let i = self.pat_any(id)?;
        i.drain();
        // The new buffer: the variant recovery-keeps-faulted-state leaves what the loss left.
        val.copy_from_slice(&i.val);
        let old = std::mem::replace(&mut i.val, val);
        i.lost = false;
        self.mem.free(old.len());
        self.restore(id, mutant != Mutant::RecoveryKeepsFaultedState);
        self.reinit_at.insert(id, self.now);
        Ok("reinitialized".into())
    }

    fn dispose_pattern(&mut self, id: u64) -> Res {
        let i = self.pat_any(id)?;
        if i.lost {
            i.drain();
        } else if i.busy() {
            return fail("pattern.busy");
        }
        let n = i.val.len();
        self.mem.free(n);
        self.pat[id as usize] = PSlot::Disposed;
        Ok("pattern.disposed".into())
    }

    fn lose(&mut self) -> Res {
        if self.mutant == Mutant::LossRecoverable {
            // The host keeps its buffers and answers as before.
            return Ok("lost".into());
        }
        let mut freed = 0;
        for s in self.heat.iter_mut() {
            if let HSlot::Live(i) = s {
                if !i.lost {
                    self.lost_steps += i.version;
                }
                i.lost = true;
                i.cells.iter_mut().for_each(|c| *c = POISON);
                if let Some(j) = i.job.take() {
                    freed += j.scratch.len() + j.prev.len();
                }
            }
        }
        self.mem.free(freed);
        for (id, s) in self.pat.iter_mut().enumerate() {
            if let PSlot::Live(i) = s {
                if !i.lost {
                    self.orphaned += self.cache.keys().filter(|k| k.id == id as u64).count() as u64;
                }
                i.lost = true;
                i.val.iter_mut().for_each(|c| *c = POISON);
            }
        }
        Ok("lost".into())
    }

    /// The value of `(x, y)` computed directly from the semantic state, without the cache.
    fn direct(&self, id: u64, x: u64, y: u64, prof: Prof) -> Option<u32> {
        match self.pat.get(id as usize) {
            Some(PSlot::Live(i)) if i.in_range(x, y) => Some(eval(prof, x, y, &i.vals(x, y))),
            _ => None,
        }
    }

    fn op(&mut self, w: &[&str]) -> Res {
        let n = |k: usize| -> u64 { w.get(k).and_then(|s| s.parse().ok()).unwrap_or_else(|| bad_input(w)) };
        let words_u32 = |from: usize| -> Vec<u32> {
            w[from..].iter().map(|s| s.parse().unwrap_or_else(|_| bad_input(w))).collect()
        };
        match w[0] {
            "init_heat" => self.init_heat(alloc_of(w, 1), words_u32(2)),
            "submit_step" => {
                let mode = match w.get(3) {
                    Some(&"all") => Mode::All,
                    Some(&"prefix") => Mode::Prefix,
                    _ => bad_input(w),
                };
                self.submit_step(n(1), n(2), mode, alloc_of(w, 4))
            }
            "complete_step" => self.complete_step(n(1), n(2), &inj_of(w, 3)),
            "commit" => self.commit(n(1), n(2)),
            "discard_step" => self.discard_step(n(1), n(2)),
            "query_state" => self.query_state(n(1), n(2)),
            "reset_heat" => self.reset_heat(n(1)),
            "reinit_heat" => self.reinit_heat(n(1), alloc_of(w, 2)),
            "dispose_heat" => self.dispose_heat(n(1)),
            "init_pattern" => self.init_pattern(alloc_of(w, 1), n(2), n(3), words_u32(4)),
            "set" => {
                let d = match w.get(2) {
                    Some(&"g0") => 0,
                    Some(&"g1") => 1,
                    Some(&"mask") => 2,
                    Some(&"scale") => 3,
                    Some(&"amp") => 4,
                    _ => bad_input(w),
                };
                self.pat_live(n(1))?;
                self.write_dep(n(1), d, Some(n(3) as u32));
                Ok("pattern.updated".into())
            }
            "write" | "invalidate" => {
                let (id, x, y) = (n(1), n(2), n(3));
                let i = self.pat_live(id)?;
                if !i.in_range(x, y) {
                    return fail("pattern.out_of_range");
                }
                let d = i.deps(x, y)[5];
                if w[0] == "write" {
                    self.write_dep(id, d, Some(n(4) as u32));
                    Ok("pattern.updated".into())
                } else {
                    self.write_dep(id, d, None);
                    Ok("pattern.invalidated".into())
                }
            }
            "query_value" => {
                let pol = match w.get(5) {
                    Some(&"fail") => true,
                    Some(&"recompute") => false,
                    _ => bad_input(w),
                };
                self.query_value(n(1), n(2), n(3), prof_of(w, 4), pol, alloc_of(w, 6))
            }
            "submit_value" => self.submit_value(n(1), n(2), n(3), prof_of(w, 4), alloc_of(w, 5)),
            "complete_value" => self.complete_value(n(1), n(2), &inj_of(w, 3)),
            "publish" => self.publish(n(1), n(2)),
            "discard_value" => self.discard_value(n(1), n(2)),
            "evict" => {
                self.cache.remove(&Key { id: n(1), x: n(2), y: n(3), prof: prof_of(w, 4) });
                Ok("pattern.evicted".into())
            }
            "reset_pattern" => self.reset_pattern(n(1)),
            "reinit_pattern" => self.reinit_pattern(n(1), alloc_of(w, 2)),
            "dispose_pattern" => self.dispose_pattern(n(1)),
            "lose" => self.lose(),
            _ => bad_input(w),
        }
    }
}

enum Inj {
    Ok,
    Retry(u64),
    Fault(u64),
}

fn inj_of(w: &[&str], k: usize) -> Inj {
    let num = |k: usize| -> u64 { w.get(k).and_then(|s| s.parse().ok()).unwrap_or_else(|| bad_input(w)) };
    match w.get(k) {
        Some(&"ok") => Inj::Ok,
        Some(&"retry") => Inj::Retry(num(k + 1)),
        Some(&"fault") => Inj::Fault(num(k + 1)),
        _ => bad_input(w),
    }
}

fn alloc_of(w: &[&str], k: usize) -> bool {
    match w.get(k) {
        Some(&"ok") => false,
        Some(&"resource") => true,
        _ => bad_input(w),
    }
}

fn prof_of(w: &[&str], k: usize) -> Prof {
    match w.get(k) {
        Some(&"exact") => Prof::Exact,
        Some(&"preview") => Prof::Preview,
        _ => bad_input(w),
    }
}

fn cells_text(u: &[u32]) -> String {
    u.iter().map(|c| c.to_string()).collect::<Vec<_>>().join(" ")
}

fn bad_input(words: &[&str]) -> ! {
    eprintln!("malformed line: {}", words.join(" "));
    exit(2)
}

fn result_text(r: &Res) -> String {
    match r {
        Ok(o) => format!("ok {o}"),
        Err(e) => format!("err {e}"),
    }
}

/// The kinds of an operation of the trace and of its expected result, as `generate coverage`
/// names them (without the special kinds, which the host counts from its own state).
fn kinds(w: &[&str], expected: &str) -> Vec<String> {
    let mut out = vec![format!("op {}", w[0])];
    let alloc = |k: usize| format!("alloc {}", w[k]);
    let inj = |k: usize| match w[k] {
        "retry" => {
            let r: u64 = w[k + 1].parse().unwrap_or_else(|_| bad_input(w));
            if r <= R { "inj retry-within".to_string() } else { "inj retry-beyond".to_string() }
        }
        x => format!("inj {x}"),
    };
    match w[0] {
        "init_heat" | "init_pattern" => out.push(alloc(1)),
        "reinit_heat" | "reinit_pattern" => out.push(alloc(2)),
        "submit_value" => out.push(alloc(5)),
        "submit_step" => {
            out.push(alloc(4));
            out.push(format!("mode {}", w[3]));
        }
        "complete_step" | "complete_value" => out.push(inj(3)),
        "query_value" => {
            out.push(alloc(6));
            out.push(format!("policy {}", w[5]));
        }
        _ => {}
    }
    let e: Vec<&str> = expected.split(' ').collect();
    if e.len() >= 4 && e[0] == "ok" && e[1] == "pattern.value" {
        out.push(format!("ok pattern.value-{}", e[3]));
    } else {
        out.push(format!("{} {}", e[0], e.get(1).unwrap_or(&"")));
    }
    if e.len() >= 5 && e[0] == "ok" && e[1] == "failed" {
        out.push(match e[4] {
            "declared" => format!("cause {}", e.get(5).unwrap_or(&"")),
            c => format!("cause {c}"),
        });
    }
    out
}

/// How an operation differs from the trace: another heat state or pattern value (value), the
/// same value with another hit flag (hit), or another result (result).
fn difference(expected: &str, got: &str) -> &'static str {
    let (e, g): (Vec<&str>, Vec<&str>) = (expected.split(' ').collect(), got.split(' ').collect());
    let state = |w: &Vec<&str>| w.len() >= 3 && w[0] == "ok" && w[1] == "heat.state";
    let value = |w: &Vec<&str>| w.len() == 4 && w[0] == "ok" && w[1] == "pattern.value";
    if state(&e) && state(&g) && e[2] == g[2] {
        "value"
    } else if value(&e) && value(&g) {
        if e[2] != g[2] { "value" } else { "hit" }
    } else {
        "result"
    }
}

const KINDS: [&str; 86] = [
    "op init_heat", "op submit_step", "op complete_step", "op commit", "op discard_step",
    "op query_state", "op reset_heat", "op reinit_heat", "op dispose_heat", "op init_pattern",
    "op set", "op write", "op invalidate", "op query_value", "op submit_value", "op complete_value",
    "op publish", "op discard_value", "op evict", "op reset_pattern", "op reinit_pattern",
    "op dispose_pattern", "op lose", "inj ok", "inj retry-within", "inj retry-beyond", "inj fault",
    "alloc ok", "alloc resource", "policy recompute", "policy fail", "mode all", "mode prefix",
    "cause range", "cause retry_exhausted", "cause device_fault", "ok heat.created",
    "ok heat.state", "ok heat.reset", "ok heat.disposed", "ok pattern.created",
    "ok pattern.updated", "ok pattern.invalidated", "ok pattern.value-hit",
    "ok pattern.value-miss", "ok pattern.submitted", "ok pattern.published",
    "ok pattern.discarded", "ok pattern.evicted", "ok pattern.reset", "ok pattern.disposed",
    "ok submitted", "ok completed", "ok failed", "ok committed", "ok discarded",
    "ok reinitialized", "ok lost", "err heat.uninitialized", "err heat.disposed",
    "err heat.bad_init", "err heat.busy", "err heat.idle", "err heat.stale_ticket",
    "err heat.already_completed", "err heat.not_completed", "err heat.step_failed",
    "err heat.not_committed", "err heat.stale_version", "err pattern.uninitialized",
    "err pattern.disposed", "err pattern.bad_init", "err pattern.out_of_range",
    "err pattern.busy", "err pattern.stale_ticket", "err pattern.already_completed",
    "err pattern.not_completed", "err pattern.step_failed", "err pattern.stale_version",
    "err out_of_memory", "err unsupported", "err device_lost", "err not_lost", "err stale_cache",
    "special commit-prefix", "special reinit-key-miss",
];

fn run_trace(path: &str, mutant: Mutant, name: &str) -> bool {
    let text = fs::read_to_string(path).unwrap_or_else(|e| {
        eprintln!("cannot read {path}: {e}");
        exit(2)
    });
    let kinds_list: Vec<&str> = KINDS.to_vec();
    let mut host = Host::new(mutant);
    let mut counts: BTreeMap<String, u64> = BTreeMap::new();
    let (mut seqs, mut ops, mut mismatched, mut direct_mismatched, mut bad_seqs) = (0u64, 0u64, 0u64, 0u64, 0u64);
    let mut seq_bad = false;
    let mut by: HashMap<&'static str, u64> = HashMap::new();
    // Measured, for information: per injection, operations and calls of each generated function.
    let mut per_inj: BTreeMap<String, (u64, u64, u64)> = BTreeMap::new();
    let (mut lost_steps, mut orphaned) = (0u64, 0u64);
    for line in text.lines() {
        if line.starts_with("seq ") {
            if seq_bad {
                bad_seqs += 1;
            }
            seq_bad = false;
            seqs += 1;
            lost_steps += host.lost_steps;
            orphaned += host.orphaned;
            host = Host::new(mutant);
            continue;
        }
        let (op, expected) = line.split_once(" => ").unwrap_or_else(|| bad_input(&[line]));
        let words: Vec<&str> = op.split(' ').collect();
        ops += 1;
        host.special.clear();
        let before = host.calls;
        let got = result_text(&host.op(&words));
        host.now += 1;
        let ks = kinds(&words, expected);
        for k in ks.iter().chain(host.special.iter().map(|s| s.to_string()).collect::<Vec<_>>().iter()) {
            *counts.entry(k.clone()).or_default() += 1;
        }
        if let Some(k) = ks.iter().find(|k| k.starts_with("inj ")) {
            let e = per_inj.entry(k.clone()).or_default();
            e.0 += 1;
            e.1 += host.calls.heat - before.heat;
            e.2 += host.calls.pixel - before.pixel;
        }
        if got != expected {
            mismatched += 1;
            seq_bad = true;
            *by.entry(difference(expected, &got)).or_default() += 1;
            if mutant == Mutant::None {
                eprintln!("sequence {}: {op}: expected {expected}, got {got}", seqs - 1);
            }
        }
        if words[0] == "query_value" && got.starts_with("ok pattern.value ") {
            let g: Vec<&str> = got.split(' ').collect();
            let num = |k: usize| words[k].parse::<u64>().unwrap_or_else(|_| bad_input(&words));
            let d = host.direct(num(1), num(2), num(3), prof_of(&words, 4));
            if d.map(|v| v.to_string()) != Some(g[2].to_string()) {
                direct_mismatched += 1;
                seq_bad = true;
                *by.entry("direct").or_default() += 1;
            }
        }
    }
    if seq_bad {
        bad_seqs += 1;
    }
    lost_steps += host.lost_steps;
    orphaned += host.orphaned;
    let by_text = ["result", "value", "hit", "direct"]
        .map(|k| format!("{k} {}", by.get(k).copied().unwrap_or(0)))
        .join(", ");
    if mutant == Mutant::None {
        println!("sequences: {seqs}, operations: {ops}");
        println!("mismatched operations: {mismatched} in {bad_seqs} sequences");
        println!("direct mismatches: {direct_mismatched}");
        let covered = kinds_list.iter().filter(|k| counts.get(**k).copied().unwrap_or(0) > 0).count();
        println!("kinds covered: {covered} of {}", kinds_list.len());
        for k in &kinds_list {
            println!("coverage {k}: {}", counts.get(*k).copied().unwrap_or(0));
        }
        for (k, (o, h, p)) in &per_inj {
            println!("measure {k}: operations {o}, heat_advance calls {h}, tile_pattern_masked_pixel calls {p}");
        }
        println!("measure loss: committed steps lost {lost_steps}, cache entries orphaned {orphaned}");
        mismatched == 0 && direct_mismatched == 0 && covered == kinds_list.len()
    } else {
        println!("mutant {name}: differs in {bad_seqs} of {seqs} sequences (operations: {by_text})");
        bad_seqs > 0
    }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let ok = match args.iter().map(|s| s.as_str()).collect::<Vec<_>>()[1..] {
        [path] => run_trace(path, Mutant::None, ""),
        [path, "--mutant", m] => match MUTANTS.iter().find(|(n, _)| *n == m) {
            Some((n, v)) => run_trace(path, *v, n),
            None => {
                eprintln!("unknown variant {m}");
                exit(2)
            }
        },
        _ => {
            eprintln!("usage: host TRACE [--mutant VARIANT]");
            exit(2)
        }
    };
    exit(if ok { 0 } else { 1 })
}
