//! A CPU host of the derived-value cache of PREREGISTRATION.md (section 3), written from its table
//! and not from the Lean code. Each instance keeps its semantic state (the five parameters and the
//! pixels, their initial values and their stamps) and its pending computations; the cache is a
//! hash map from (instance, x, y, profile) to the stamps of the six dependencies and the value,
//! outside every instance. Values are computed by the emitted `tile_pattern_masked_pixel`.
//!
//! Usage:
//!   host TRACE [--mutant VARIANT]   run the trace of `lake exe generate trace` and compare
//!   host --measure                  the repeated workload of section 4, for information
//!
//! With a trace, every operation is run and its result compared with the expected one; on every
//! query the answered value is also compared with a direct call of the emitted function on the
//! host's own semantic state. Exit code 0 when nothing differs, 1 otherwise, 2 on a malformed
//! input. With `--mutant`, the comparison is expected to differ; the summary line says in how many
//! sequences it did, and by which check.

use std::collections::{HashMap, VecDeque};
use std::fs;
use std::process::exit;
use std::time::Instant;

use tile_pattern_pixel::tile_pattern_masked_pixel;

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
enum Prof {
    Exact,
    Preview,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Mutant {
    None,
    IgnoresDependency,
    IgnoresVersion,
    VersionReuse,
    IgnoresProfile,
    WrongInstance,
    ServesAfterInvalidate,
    PublishIncomplete,
    PublishFailed,
    PublishStale,
    EvictsSemanticState,
}

const MUTANTS: [(&str, Mutant); 10] = [
    ("ignores-dependency", Mutant::IgnoresDependency),
    ("ignores-version", Mutant::IgnoresVersion),
    ("version-reuse", Mutant::VersionReuse),
    ("ignores-profile", Mutant::IgnoresProfile),
    ("wrong-instance", Mutant::WrongInstance),
    ("serves-after-invalidate", Mutant::ServesAfterInvalidate),
    ("publish-incomplete", Mutant::PublishIncomplete),
    ("publish-failed", Mutant::PublishFailed),
    ("publish-stale", Mutant::PublishStale),
    ("evicts-semantic-state", Mutant::EvictsSemanticState),
];

/// The number of parameters before the pixels: g0, g1, mask, scale, amp.
const PARAMS: usize = 5;
const MASK: usize = 2;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Phase {
    Submitted,
    Completed(u32),
    Faulted,
}

#[derive(Clone, Debug)]
struct Job {
    ticket: u64,
    x: u64,
    y: u64,
    prof: Prof,
    stamps: [u64; 6],
    vals: [u32; 6],
    phase: Phase,
}

#[derive(Clone, Debug)]
struct Inst {
    w: u64,
    h: u64,
    init: Vec<u32>,
    val: Vec<u32>,
    stamp: Vec<u64>,
    jobs: Vec<Job>,
    /// The stamp counter of this instance, used only by the variant `version-reuse`.
    local: u64,
}

enum Slot {
    Live(Inst),
    Disposed,
}

/// The key of a cache entry. The variants that leave a part of the key out store a fixed value
/// there.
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
}

/// What the cache did, counted by the measurement.
#[derive(Default, Clone, Copy)]
struct Counts {
    hits: u64,
    misses: u64,
    calls: u64,
    peak: usize,
    evicted: u64,
}

struct Host {
    slots: Vec<Slot>,
    next_ticket: u64,
    next_stamp: u64,
    cache: HashMap<Key, Entry>,
    mutant: Mutant,
    counts: Counts,
    /// A bound on the number of entries (the measurement only); the oldest inserted key is evicted
    /// first.
    capacity: Option<usize>,
    order: VecDeque<Key>,
}

type Res = Result<String, &'static str>;

fn eval(prof: Prof, x: u64, y: u64, v: &[u32; 6]) -> u32 {
    let amp = match prof {
        Prof::Exact => v[4],
        Prof::Preview => v[4] / 16 * 16,
    };
    tile_pattern_masked_pixel(v[0], v[1], x as u32, y as u32, v[2], v[3], amp, v[5])
}

impl Inst {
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
        self.jobs.iter().any(|j| j.phase == Phase::Submitted)
    }
    fn job(&self, t: u64) -> Option<usize> {
        self.jobs.iter().position(|j| j.ticket == t)
    }
}

impl Host {
    fn new(mutant: Mutant, capacity: Option<usize>) -> Host {
        Host {
            slots: Vec::new(),
            next_ticket: 0,
            next_stamp: 0,
            cache: HashMap::new(),
            mutant,
            counts: Counts::default(),
            capacity,
            order: VecDeque::new(),
        }
    }

    /// A fresh stamp for instance `id`: from the component's counter, or, in the variant
    /// `version-reuse`, from the instance's own counter, which `reset` sets back.
    fn fresh(&mut self, id: usize) -> u64 {
        if self.mutant == Mutant::VersionReuse {
            if let Some(Slot::Live(i)) = self.slots.get_mut(id) {
                i.local += 1;
                return i.local;
            }
        }
        let s = self.next_stamp;
        self.next_stamp += 1;
        s
    }

    fn live(&mut self, id: u64) -> Result<&mut Inst, &'static str> {
        match self.slots.get_mut(id as usize) {
            None => Err("uninitialized"),
            Some(Slot::Disposed) => Err("disposed"),
            Some(Slot::Live(i)) => Ok(i),
        }
    }

    fn key(&self, id: u64, x: u64, y: u64, prof: Prof) -> Key {
        Key {
            id: if self.mutant == Mutant::WrongInstance { 0 } else { id },
            x,
            y,
            prof: if self.mutant == Mutant::IgnoresProfile { Prof::Exact } else { prof },
        }
    }

    fn valid(&self, e: &Entry, cur: &[u64; 6]) -> bool {
        match self.mutant {
            Mutant::IgnoresVersion => true,
            Mutant::IgnoresDependency => (0..6).all(|k| k == MASK || e.stamps[k] == cur[k]),
            _ => e.stamps == *cur,
        }
    }

    fn insert(&mut self, k: Key, e: Entry) {
        if let Some(cap) = self.capacity {
            while self.cache.len() >= cap && !self.cache.contains_key(&k) {
                match self.order.pop_front() {
                    Some(old) => {
                        if self.cache.remove(&old).is_some() {
                            self.counts.evicted += 1;
                        }
                    }
                    None => break,
                }
            }
            self.order.push_back(k);
        }
        self.cache.insert(k, e);
        self.counts.peak = self.counts.peak.max(self.cache.len());
    }

    fn op(&mut self, words: &[&str]) -> Res {
        let n = |k: usize| -> u64 { words[k].parse().unwrap_or_else(|_| bad_input(words)) };
        match words[0] {
            "init" => {
                let (w, h) = (n(1), n(2));
                let vs: Vec<u32> = words[3..]
                    .iter()
                    .map(|s| s.parse().unwrap_or_else(|_| bad_input(words)))
                    .collect();
                if w == 0 || h == 0 || vs.len() as u64 != PARAMS as u64 + w * h {
                    return Err("bad_init");
                }
                let id = self.slots.len();
                let inst = Inst {
                    w,
                    h,
                    init: vs.clone(),
                    val: vs.clone(),
                    stamp: vec![0; vs.len()],
                    jobs: Vec::new(),
                    local: 0,
                };
                self.slots.push(Slot::Live(inst));
                let s = self.fresh(id);
                if let Some(Slot::Live(i)) = self.slots.get_mut(id) {
                    i.stamp.iter_mut().for_each(|t| *t = s);
                }
                Ok(format!("created {id}"))
            }
            "set" => {
                let id = n(1);
                let d = match words[2] {
                    "g0" => 0,
                    "g1" => 1,
                    "mask" => 2,
                    "scale" => 3,
                    "amp" => 4,
                    _ => bad_input(words),
                };
                let v = n(3) as u32;
                self.live(id)?;
                let s = self.fresh(id as usize);
                let i = self.live(id)?;
                i.val[d] = v;
                i.stamp[d] = s;
                Ok("updated".into())
            }
            "write" | "invalidate" => {
                let (id, x, y) = (n(1), n(2), n(3));
                let i = self.live(id)?;
                if !i.in_range(x, y) {
                    return Err("out_of_range");
                }
                let d = i.deps(x, y)[5];
                if words[0] == "write" {
                    let v = n(4) as u32;
                    let s = self.fresh(id as usize);
                    let i = self.live(id)?;
                    i.val[d] = v;
                    i.stamp[d] = s;
                    Ok("updated".into())
                } else {
                    if self.mutant != Mutant::ServesAfterInvalidate {
                        let s = self.fresh(id as usize);
                        self.live(id)?.stamp[d] = s;
                    }
                    Ok("invalidated".into())
                }
            }
            "query" => {
                let (v, hit) = self.query(n(1), n(2), n(3), prof_of(words[4], words))?;
                Ok(format!("value {v} {}", if hit { "hit" } else { "miss" }))
            }
            "submit" => {
                let (id, x, y, prof) = (n(1), n(2), n(3), prof_of(words[4], words));
                let t = self.next_ticket;
                let i = self.live(id)?;
                if !i.in_range(x, y) {
                    return Err("out_of_range");
                }
                let (stamps, vals) = (i.cur(x, y), i.vals(x, y));
                i.jobs.push(Job { ticket: t, x, y, prof, stamps, vals, phase: Phase::Submitted });
                self.next_ticket += 1;
                Ok(format!("submitted {t}"))
            }
            "complete" => {
                let (id, t, ok) = (n(1), n(2), n(3) == 1);
                let i = self.live(id)?;
                let j = i.job(t).ok_or("stale_ticket")?;
                let job = &mut i.jobs[j];
                if job.phase != Phase::Submitted {
                    return Err("already_completed");
                }
                if ok {
                    job.phase = Phase::Completed(eval(job.prof, job.x, job.y, &job.vals));
                    self.counts.calls += 1;
                    Ok(format!("completed {t}"))
                } else {
                    job.phase = Phase::Faulted;
                    Ok(format!("faulted {t}"))
                }
            }
            "publish" => {
                let (id, t) = (n(1), n(2));
                let mutant = self.mutant;
                let i = self.live(id)?;
                let j = i.job(t).ok_or("stale_ticket")?;
                let job = i.jobs[j].clone();
                let cur = i.cur(job.x, job.y);
                let (stamps, value) = match job.phase {
                    Phase::Completed(r) if job.stamps == cur => (job.stamps, r),
                    Phase::Completed(r) if mutant == Mutant::PublishStale => (cur, r),
                    Phase::Completed(_) => return Err("stale_version"),
                    // A computation in flight has written nothing yet.
                    Phase::Submitted if mutant == Mutant::PublishIncomplete => (job.stamps, 0),
                    Phase::Submitted => return Err("not_completed"),
                    // A fault leaves what was computed before it: here the low lanes of the
                    // input pixel.
                    Phase::Faulted if mutant == Mutant::PublishFailed => (job.stamps, job.vals[5] & 0xFFFF),
                    Phase::Faulted => return Err("step_failed"),
                };
                i.jobs.remove(j);
                let k = self.key(id, job.x, job.y, job.prof);
                self.insert(k, Entry { stamps, value });
                Ok(format!("published {t}"))
            }
            "discard" => {
                let (id, t) = (n(1), n(2));
                let i = self.live(id)?;
                let j = i.job(t).ok_or("stale_ticket")?;
                if i.jobs[j].phase == Phase::Submitted {
                    return Err("busy");
                }
                i.jobs.remove(j);
                Ok(format!("discarded {t}"))
            }
            "evict" => {
                let (id, x, y, prof) = (n(1), n(2), n(3), prof_of(words[4], words));
                let k = self.key(id, x, y, prof);
                self.cache.remove(&k);
                if self.mutant == Mutant::EvictsSemanticState {
                    // The input pixel of the entry is dropped with it, as if it were derived.
                    if let Some(Slot::Live(i)) = self.slots.get_mut(id as usize) {
                        if i.in_range(x, y) {
                            let d = i.deps(x, y)[5];
                            i.val[d] = 0;
                        }
                    }
                }
                Ok("evicted".into())
            }
            "reset" => {
                let id = n(1);
                let i = self.live(id)?;
                if i.busy() {
                    return Err("busy");
                }
                i.local = 0;
                let s = self.fresh(id as usize);
                let i = self.live(id)?;
                i.val = i.init.clone();
                i.stamp.iter_mut().for_each(|t| *t = s);
                i.jobs.clear();
                Ok("reset".into())
            }
            "dispose" => {
                let id = n(1);
                if self.live(id)?.busy() {
                    return Err("busy");
                }
                self.slots[id as usize] = Slot::Disposed;
                Ok("disposed".into())
            }
            _ => bad_input(words),
        }
    }

    /// A query: the value and whether the cache answered it.
    fn query(&mut self, id: u64, x: u64, y: u64, prof: Prof) -> Result<(u32, bool), &'static str> {
        let i = self.live(id)?;
        if !i.in_range(x, y) {
            return Err("out_of_range");
        }
        let (cur, vals) = (i.cur(x, y), i.vals(x, y));
        let k = self.key(id, x, y, prof);
        if let Some(e) = self.cache.get(&k) {
            if self.valid(e, &cur) {
                self.counts.hits += 1;
                return Ok((e.value, true));
            }
        }
        self.counts.misses += 1;
        self.counts.calls += 1;
        let v = eval(prof, x, y, &vals);
        self.insert(k, Entry { stamps: cur, value: v });
        Ok((v, false))
    }

    /// The value of `(x, y)` in the profile computed directly from the semantic state, without
    /// the cache.
    fn direct(&self, id: u64, x: u64, y: u64, prof: Prof) -> Option<u32> {
        match self.slots.get(id as usize) {
            Some(Slot::Live(i)) if i.in_range(x, y) => Some(eval(prof, x, y, &i.vals(x, y))),
            _ => None,
        }
    }
}

fn prof_of(s: &str, words: &[&str]) -> Prof {
    match s {
        "exact" => Prof::Exact,
        "preview" => Prof::Preview,
        _ => bad_input(words),
    }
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

/// The kind of a result, as `generate coverage` names it.
fn result_kind(r: &str) -> String {
    let w: Vec<&str> = r.split(' ').collect();
    if w.len() >= 4 && w[0] == "ok" && w[1] == "value" {
        format!("ok value-{}", w[3])
    } else {
        format!("{} {}", w[0], w.get(1).unwrap_or(&""))
    }
}

/// How an operation differs from the trace: a different value, the same value with another hit
/// flag, or another result (another observation or a failure).
fn difference(expected: &str, got: &str) -> &'static str {
    let (e, g): (Vec<&str>, Vec<&str>) = (expected.split(' ').collect(), got.split(' ').collect());
    let is_value = |w: &Vec<&str>| w.len() == 4 && w[0] == "ok" && w[1] == "value";
    if is_value(&e) && is_value(&g) {
        if e[2] != g[2] {
            "value"
        } else {
            "hit"
        }
    } else {
        "result"
    }
}

const KINDS: [&str; 35] = [
    "op init", "op set", "op write", "op invalidate", "op query", "op submit", "op complete",
    "op publish", "op discard", "op evict", "op reset", "op dispose", "ok created", "ok updated",
    "ok invalidated", "ok value-hit", "ok value-miss", "ok submitted", "ok completed", "ok faulted",
    "ok published", "ok discarded", "ok evicted", "ok reset", "ok disposed", "err uninitialized",
    "err disposed", "err bad_init", "err out_of_range", "err busy", "err stale_ticket",
    "err already_completed", "err not_completed", "err step_failed", "err stale_version",
];

fn run_trace(path: &str, mutant: Mutant, name: &str) -> bool {
    let text = fs::read_to_string(path).unwrap_or_else(|e| {
        eprintln!("cannot read {path}: {e}");
        exit(2)
    });
    let mut host = Host::new(mutant, None);
    let mut kinds: HashMap<String, u64> = HashMap::new();
    let (mut seqs, mut ops, mut mismatched, mut direct_mismatched) = (0u64, 0u64, 0u64, 0u64);
    let (mut bad_seqs, mut hits, mut misses) = (0u64, 0u64, 0u64);
    let mut seq_bad = false;
    let mut by: HashMap<&'static str, u64> = HashMap::new();
    for line in text.lines() {
        if line.starts_with("seq ") {
            if seq_bad {
                bad_seqs += 1;
            }
            seq_bad = false;
            seqs += 1;
            hits += host.counts.hits;
            misses += host.counts.misses;
            host = Host::new(mutant, None);
            continue;
        }
        let (op, expected) = line.split_once(" => ").unwrap_or_else(|| bad_input(&[line]));
        let words: Vec<&str> = op.split(' ').collect();
        ops += 1;
        let got = result_text(&host.op(&words));
        *kinds.entry(format!("op {}", words[0])).or_default() += 1;
        *kinds.entry(result_kind(expected)).or_default() += 1;
        if got != expected {
            mismatched += 1;
            seq_bad = true;
            *by.entry(difference(expected, &got)).or_default() += 1;
            if mutant == Mutant::None {
                eprintln!("sequence {}: {op}: expected {expected}, got {got}", seqs - 1);
            }
        }
        if words[0] == "query" && got.starts_with("ok value ") {
            let w: Vec<&str> = got.split(' ').collect();
            let p = prof_of(words[4], &words);
            let n = |k: usize| words[k].parse::<u64>().unwrap_or_else(|_| bad_input(&words));
            let d = host.direct(n(1), n(2), n(3), p);
            if d.map(|v| v.to_string()) != Some(w[2].to_string()) {
                direct_mismatched += 1;
                seq_bad = true;
                *by.entry("direct").or_default() += 1;
            }
        }
    }
    if seq_bad {
        bad_seqs += 1;
    }
    hits += host.counts.hits;
    misses += host.counts.misses;
    let by_text = ["value", "hit", "result", "direct"]
        .map(|k| format!("{k} {}", by.get(k).copied().unwrap_or(0)))
        .join(", ");
    if mutant == Mutant::None {
        println!("sequences: {seqs}, operations: {ops}");
        println!("mismatched operations: {mismatched} in {bad_seqs} sequences");
        println!("direct mismatches: {direct_mismatched}");
        let covered = KINDS.iter().filter(|k| kinds.get(**k).copied().unwrap_or(0) > 0).count();
        println!("kinds covered: {covered} of {}", KINDS.len());
        for k in KINDS {
            println!("coverage {k}: {}", kinds.get(k).copied().unwrap_or(0));
        }
        println!("cache: {hits} hits, {misses} misses");
        mismatched == 0 && direct_mismatched == 0 && covered == KINDS.len()
    } else {
        println!("mutant {name}: differs in {bad_seqs} of {seqs} sequences (operations: {by_text})");
        bad_seqs > 0
    }
}

/// The repeated workload of section 4: an image of SIDE x SIDE pixels; each frame writes about 1%
/// of the pixels, sets a parameter in one frame of PARAM_EVERY, and queries every pixel in the
/// profile exact (and in preview every tenth frame). Every answer is compared with a direct call.
const SIDE: u64 = 128;
const FRAMES: u64 = 600;
const PARAM_EVERY: u64 = 50;

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E3779B97F4A7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58476D1CE4E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D049BB133111EB);
        z ^ (z >> 31)
    }
    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }
}

/// One run of the workload: with no cache (`cache = false`) every query calls the function. With
/// `check`, every answer is compared with a direct call. Returns the counts, the mismatches, the
/// queries and the seconds.
fn workload(cache: bool, capacity: Option<usize>, check: bool) -> (Counts, u64, u64, f64) {
    let mut host = Host::new(Mutant::None, capacity);
    let mut rng = Rng(0x5EED);
    let mut init = vec![0x80000000u32 | 0x00F0F00F, 0x0F0F0F0F, 15, 4, 24];
    for _ in 0..SIDE * SIDE {
        init.push(rng.next() as u32);
    }
    let line = format!("init {SIDE} {SIDE} {}", init.iter().map(|v| v.to_string()).collect::<Vec<_>>().join(" "));
    let words: Vec<&str> = line.split(' ').collect();
    host.op(&words).expect("init");
    let (mut mismatches, mut queries) = (0u64, 0u64);
    let start = Instant::now();
    for frame in 0..FRAMES {
        for _ in 0..SIDE * SIDE / 100 {
            let (x, y, v) = (rng.below(SIDE), rng.below(SIDE), rng.next() as u32);
            host.op(&["write", "0", &x.to_string(), &y.to_string(), &v.to_string()]).expect("write");
        }
        if frame % PARAM_EVERY == PARAM_EVERY - 1 {
            let p = ["g0", "g1", "mask", "scale", "amp"][rng.below(5) as usize];
            let v = match p {
                "mask" => rng.below(16),
                "scale" => 1 + rng.below(8),
                "amp" => rng.below(256),
                _ => rng.next() & 0xFFFF_FFFF,
            };
            host.op(&["set", "0", p, &v.to_string()]).expect("set");
        }
        let profs: &[Prof] = if frame % 10 == 0 { &[Prof::Exact, Prof::Preview] } else { &[Prof::Exact] };
        for &p in profs {
            for y in 0..SIDE {
                for x in 0..SIDE {
                    queries += 1;
                    let v = if cache {
                        host.query(0, x, y, p).expect("query").0
                    } else {
                        host.counts.calls += 1;
                        host.direct(0, x, y, p).expect("direct")
                    };
                    if check && Some(v) != host.direct(0, x, y, p) {
                        mismatches += 1;
                    }
                }
            }
        }
    }
    (host.counts, mismatches, queries, start.elapsed().as_secs_f64())
}

fn measure() -> bool {
    let entry_bytes = std::mem::size_of::<Key>() + std::mem::size_of::<Entry>();
    println!("workload: {SIDE}x{SIDE} pixels, {FRAMES} frames, 1% of the pixels written per frame, a parameter set every {PARAM_EVERY} frames, every pixel queried exact per frame and preview every tenth frame");
    println!("entry: {entry_bytes} bytes of key and value (hash map overhead not counted)");
    let mut ok = true;
    for (name, cache, cap) in [
        ("recompute", false, None),
        ("cache-unbounded", true, None),
        ("cache-4096", true, Some(4096usize)),
    ] {
        let (c, mismatches, queries, _) = workload(cache, cap, true);
        let (_, _, _, secs) = workload(cache, cap, false);
        ok &= mismatches == 0;
        println!(
            "measure {name}: queries {queries}, function calls {}, hits {}, misses {}, peak entries {}, evicted {}, direct mismatches {mismatches}, seconds {secs:.3}",
            c.calls, c.hits, c.misses, c.peak, c.evicted
        );
    }
    ok
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let ok = match args.iter().map(|s| s.as_str()).collect::<Vec<_>>()[1..] {
        ["--measure"] => measure(),
        [path] => run_trace(path, Mutant::None, ""),
        [path, "--mutant", m] => match MUTANTS.iter().find(|(n, _)| *n == m) {
            Some((n, v)) => run_trace(path, *v, n),
            None => {
                eprintln!("unknown variant {m}");
                exit(2)
            }
        },
        _ => {
            eprintln!("usage: host TRACE [--mutant VARIANT] | host --measure");
            exit(2)
        }
    };
    exit(if ok { 0 } else { 1 })
}
