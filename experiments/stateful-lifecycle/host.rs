// A CPU host of the lifecycle contract of PREREGISTRATION.md (section 3), written from that
// table and not from the Lean code, and the differential test against the trace of the Lean
// model (`lake exe generate trace`).
//
// Each live instance keeps its initial cells and two buffers of cells: `front` is the committed
// state, the other the scratch buffer. `complete` with success copies the committed cells into
// scratch and runs the generated `heat_advance` (crate `heat_grid`, built from `generate rust`)
// on it; a fault leaves scratch partly written. `commit` swaps the two buffers (ping-pong).
//
// Usage: host TRACE [--mutant VARIANT]. Every sequence of the trace starts from a new host. The
// program prints the numbers of sequences, operations and mismatches, and, without --mutant, the
// coverage of the trace by kind. Exit code: without --mutant, 0 when every result equals the
// trace and every kind occurs, 1 otherwise; with --mutant, 0 when the variant differs from the
// trace in at least one sequence (it is detected), 1 when it is not; 2 on a usage or input error.
//
// The variants are the negative controls of section 6 of PREREGISTRATION.md.
use std::collections::BTreeMap;
use std::process::exit;

use heat_grid::heat_advance;

const N: usize = 8;

#[derive(Clone, Copy, PartialEq)]
enum Mutant {
    None,
    StaleState,
    WrongInstance,
    UninitializedBuffer,
    OverlappingStep,
    MissingCompletion,
    FailedCommit,
    ResetKeepsState,
    UseAfterDispose,
}

const MUTANTS: [(&str, Mutant); 8] = [
    ("stale-state", Mutant::StaleState),
    ("wrong-instance", Mutant::WrongInstance),
    ("uninitialized-buffer", Mutant::UninitializedBuffer),
    ("overlapping-step", Mutant::OverlappingStep),
    ("missing-completion", Mutant::MissingCompletion),
    ("failed-commit", Mutant::FailedCommit),
    ("reset-keeps-state", Mutant::ResetKeepsState),
    ("use-after-dispose", Mutant::UseAfterDispose),
];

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

struct Instance {
    initial: [u32; N],
    buffers: [[u32; N]; 2],
    front: usize,
    version: u64,
    pending: Pending,
}

impl Instance {
    fn committed(&self) -> &[u32; N] {
        &self.buffers[self.front]
    }
}

enum Slot {
    Live(Instance),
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

    fn target(&self) -> Option<usize> {
        match *self {
            Op::Init(_) => None,
            Op::Submit(id)
            | Op::Complete(id, _, _)
            | Op::Commit(id, _)
            | Op::Discard(id, _)
            | Op::Query(id, _)
            | Op::Reset(id)
            | Op::Dispose(id) => Some(id),
        }
    }
}

struct Host {
    slots: Vec<Slot>,
    next_ticket: u64,
    mutant: Mutant,
}

fn cells(u: &[u32]) -> String {
    u.iter().map(|c| c.to_string()).collect::<Vec<_>>().join(" ")
}

fn err(name: &str) -> String {
    format!("err {name}")
}

/// The failure for an operation with ticket `t` on the pending step `p`, if `t` is not its ticket.
fn ticket_failure(p: Pending, t: u64) -> Option<String> {
    match p.ticket() {
        None => Some(err("idle")),
        Some(t2) if t2 != t => Some(err("stale_ticket")),
        Some(_) => None,
    }
}

impl Host {
    fn new(mutant: Mutant) -> Host {
        Host { slots: Vec::new(), next_ticket: 0, mutant }
    }

    fn run(&mut self, op: &Op) -> String {
        if let Op::Init(u) = op {
            return self.init(u);
        }
        let id = op.target().expect("every operation but init names an instance");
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

    fn live(&mut self, id: usize) -> &mut Instance {
        match &mut self.slots[id] {
            Slot::Live(inst) => inst,
            Slot::Disposed => unreachable!("resolved as live before"),
        }
    }

    fn init(&mut self, u: &[u32]) -> String {
        if u.len() != N {
            return err("bad_init");
        }
        let mut initial = [0u32; N];
        initial.copy_from_slice(u);
        let committed = if self.mutant == Mutant::UninitializedBuffer { [0u32; N] } else { initial };
        let id = self.slots.len();
        self.slots.push(Slot::Live(Instance {
            initial,
            buffers: [committed, initial],
            front: 0,
            version: 0,
            pending: Pending::None,
        }));
        format!("ok created {id}")
    }

    fn submit(&mut self, id: usize) -> String {
        let t = self.next_ticket;
        let overlapping = self.mutant == Mutant::OverlappingStep;
        let inst = self.live(id);
        if inst.pending != Pending::None && !overlapping {
            return err("busy");
        }
        inst.pending = Pending::Submitted(t);
        self.next_ticket += 1;
        format!("ok submitted {t}")
    }

    fn complete(&mut self, id: usize, t: u64, ok: bool) -> String {
        let stale = self.mutant == Mutant::StaleState;
        let inst = self.live(id);
        if let Some(e) = ticket_failure(inst.pending, t) {
            return e;
        }
        if !matches!(inst.pending, Pending::Submitted(_)) {
            return err("already_completed");
        }
        let back = 1 - inst.front;
        if !stale {
            inst.buffers[back] = inst.buffers[inst.front];
        }
        if ok {
            heat_advance(&mut inst.buffers[back]);
            inst.pending = Pending::Completed(t);
            format!("ok completed {t}")
        } else {
            // A fault: the work stopped after writing part of the scratch buffer.
            heat_advance(&mut inst.buffers[back]);
            for c in inst.buffers[back][N / 2..].iter_mut() {
                *c = 0xDEAD_BEEF;
            }
            inst.pending = Pending::Faulted(t);
            format!("ok faulted {t}")
        }
    }

    fn commit(&mut self, id: usize, t: u64) -> String {
        let mutant = self.mutant;
        let last = self.slots.len() - 1;
        let inst = self.live(id);
        if let Some(e) = ticket_failure(inst.pending, t) {
            return e;
        }
        match inst.pending {
            Pending::Completed(_) => {}
            Pending::Faulted(_) if mutant != Mutant::FailedCommit => return err("step_failed"),
            Pending::Submitted(_) if mutant != Mutant::MissingCompletion => return err("not_completed"),
            _ => {}
        }
        let back = 1 - inst.front;
        inst.version += 1;
        inst.pending = Pending::None;
        let v = inst.version;
        if mutant == Mutant::WrongInstance && last != id {
            // The result is stored into the instance created last, if it is live.
            let result = inst.buffers[back];
            if let Slot::Live(other) = &mut self.slots[last] {
                let f = other.front;
                other.buffers[f] = result;
            }
        } else {
            inst.front = back;
        }
        format!("ok committed {v}")
    }

    fn discard(&mut self, id: usize, t: u64) -> String {
        let inst = self.live(id);
        if let Some(e) = ticket_failure(inst.pending, t) {
            return e;
        }
        if matches!(inst.pending, Pending::Submitted(_)) {
            return err("busy");
        }
        inst.pending = Pending::None;
        format!("ok discarded {t}")
    }

    fn query(&mut self, id: usize, v: u64) -> String {
        let inst = self.live(id);
        if v == inst.version {
            format!("ok state {v} {}", cells(inst.committed()))
        } else if v < inst.version {
            err("stale_version")
        } else {
            err("not_committed")
        }
    }

    fn reset(&mut self, id: usize) -> String {
        let keep = self.mutant == Mutant::ResetKeepsState;
        let inst = self.live(id);
        if matches!(inst.pending, Pending::Submitted(_)) {
            return err("busy");
        }
        if !keep {
            let f = inst.front;
            inst.buffers[f] = inst.initial;
        }
        inst.version = 0;
        inst.pending = Pending::None;
        "ok reset".to_string()
    }

    fn dispose(&mut self, id: usize) -> String {
        if matches!(self.live(id).pending, Pending::Submitted(_)) {
            return err("busy");
        }
        if self.mutant != Mutant::UseAfterDispose {
            self.slots[id] = Slot::Disposed;
        }
        "ok disposed".to_string()
    }
}

fn input_error(msg: String) -> ! {
    eprintln!("host: {msg}");
    exit(2)
}

fn num<T: std::str::FromStr>(s: Option<&str>, line: &str) -> T {
    s.and_then(|x| x.parse().ok()).unwrap_or_else(|| input_error(format!("bad line: {line}")))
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
        _ => input_error(format!("unknown operation: {text}")),
    };
    if w.next().is_some() {
        input_error(format!("trailing words: {text}"));
    }
    op
}

/// The kind of a result line: `ok <observation>` or `err <failure>`.
fn result_kind(r: &str) -> String {
    r.split_whitespace().take(2).collect::<Vec<_>>().join(" ")
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let (path, mutant, name) = match args.as_slice() {
        [_, p] => (p.clone(), Mutant::None, "none".to_string()),
        [_, p, flag, m] if flag == "--mutant" => match MUTANTS.iter().find(|(n, _)| n == m) {
            Some((n, v)) => (p.clone(), *v, n.to_string()),
            None => input_error(format!("unknown variant {m}")),
        },
        _ => input_error("usage: host TRACE [--mutant VARIANT]".to_string()),
    };
    let text = std::fs::read_to_string(&path).unwrap_or_else(|e| input_error(format!("{path}: {e}")));

    let mut host = Host::new(mutant);
    let mut sequences = 0u64;
    let mut operations = 0u64;
    let mut mismatched_ops = 0u64;
    let mut mismatched_seqs = 0u64;
    let mut this_seq_mismatched = false;
    let mut first_mismatch: Option<String> = None;
    let mut coverage: BTreeMap<String, u64> = BTreeMap::new();
    for line in text.lines() {
        if let Some(_k) = line.strip_prefix("seq ") {
            if this_seq_mismatched {
                mismatched_seqs += 1;
            }
            this_seq_mismatched = false;
            sequences += 1;
            host = Host::new(mutant);
            continue;
        }
        let (op_text, expected) =
            line.split_once(" => ").unwrap_or_else(|| input_error(format!("bad line: {line}")));
        if sequences == 0 {
            input_error("an operation before the first sequence".to_string());
        }
        let op = parse_op(op_text);
        *coverage.entry(format!("op {}", op.kind())).or_insert(0) += 1;
        *coverage.entry(result_kind(expected)).or_insert(0) += 1;
        let got = host.run(&op);
        operations += 1;
        if got != expected {
            mismatched_ops += 1;
            this_seq_mismatched = true;
            if first_mismatch.is_none() {
                first_mismatch =
                    Some(format!("sequence {}: {op_text}: expected {expected}, got {got}", sequences - 1));
            }
        }
    }
    if this_seq_mismatched {
        mismatched_seqs += 1;
    }

    if mutant == Mutant::None {
        println!("sequences: {sequences}, operations: {operations}");
        for (k, n) in &coverage {
            println!("coverage {k}: {n}");
        }
        // Every kind of section 3 of PREREGISTRATION.md.
        let kinds = [
            "op init", "op submit", "op complete", "op commit", "op discard", "op query", "op reset",
            "op dispose", "ok created", "ok submitted", "ok completed", "ok faulted", "ok committed",
            "ok discarded", "ok state", "ok reset", "ok disposed", "err uninitialized", "err disposed",
            "err bad_init", "err busy", "err idle", "err stale_ticket", "err already_completed",
            "err not_completed", "err step_failed", "err not_committed", "err stale_version",
        ];
        let missing: Vec<&str> = kinds.iter().copied().filter(|k| !coverage.contains_key(*k)).collect();
        let unknown: Vec<&String> = coverage.keys().filter(|k| !kinds.contains(&k.as_str())).collect();
        println!("kinds covered: {} of {}", kinds.len() - missing.len(), kinds.len());
        println!("mismatched operations: {mismatched_ops} in {mismatched_seqs} sequences");
        if let Some(m) = &first_mismatch {
            println!("first mismatch: {m}");
        }
        if mismatched_ops != 0 || !missing.is_empty() || !unknown.is_empty() {
            if !missing.is_empty() {
                println!("kinds that do not occur: {missing:?}");
            }
            if !unknown.is_empty() {
                println!("kinds not in the contract: {unknown:?}");
            }
            exit(1);
        }
    } else {
        println!(
            "mutant {name}: differs in {mismatched_seqs} of {sequences} sequences ({mismatched_ops} operations)"
        );
        if let Some(m) = &first_mismatch {
            println!("first mismatch: {m}");
        }
        if mismatched_seqs == 0 {
            println!("mutant {name}: not detected");
            exit(1);
        }
    }
}
