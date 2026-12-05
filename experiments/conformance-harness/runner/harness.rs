// The shared part of the conformance runner: test specifications, comparator contracts,
// outcomes, the verdict and the report. A target adapter (one file per model and target, for
// example runner/rust_two_sum.rs) includes this file as a module, implements `Target` and calls
// `main_with`. The adapter supplies only how a case's inputs are encoded and passed to the
// target and how its results are read back as words; what is compared, under which contract,
// and what counts as covered are fixed here and by the specification file.
//
// The definitions follow the Lean definitions of ConformanceHarness (Contract.lean,
// Verdict.lean), where their properties are proven; `self-test TABLE` compares the decisions of
// this file with the table that `lake exe generate table` prints from the Lean definitions.
//
// Specification file (one directive per line, `#` starts a comment):
//
//     model NAME
//     fields N              every line of the vectors file has N decimal u32 fields
//     inputs F...           the fields that are the inputs of every operation
//     op NAME CONTRACT F... an operation: its expected result words are the fields F...;
//                           CONTRACT is exact-bits, nan-equal, ulps:K or declared-failure
//
// Every operation of the specification is required: a run passes only if each has a passed
// case. Each line of the vectors file gives one case per operation.
//
// Usage of an adapter built with this file:
//
//     ADAPTER self-test TABLE
//     ADAPTER agree SPEC DUMP_A DUMP_B
//     ADAPTER run SPEC VECTORS [--name NAME] [--select-every K] [--drop OP]
//                 [--unavailable REASON] [--control NAME] [--dump FILE]
//
// --select-every K executes only every K-th case and leaves the others skipped; --drop OP
// removes the target's capability for OP (its cases are unsupported); --unavailable makes the
// target report that it cannot run; --control NAME is passed to the adapter (for its negative
// controls). The run prints a report and exits with 0 when the verdict is pass, 1 when it is
// fail or incomplete, and 2 on a usage or input error. `agree` compares the dumps of two runs
// with each other (exit code 0 when they agree on every case): a report on targets, never a
// verdict, since two targets can agree on a result that the model rejects.
#![allow(dead_code)]

use std::fmt::Write as _;
use std::process::exit;

#[path = "../../../scripts/f32_results.rs"]
pub mod f32_results;
use f32_results::Agreement;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Contract {
    ExactBits,
    NanEqual,
    Ulps(u64),
    DeclaredFailure,
}

impl Contract {
    pub fn parse(s: &str) -> Option<Contract> {
        match s {
            "exact-bits" => Some(Contract::ExactBits),
            "nan-equal" => Some(Contract::NanEqual),
            "declared-failure" => Some(Contract::DeclaredFailure),
            _ => s.strip_prefix("ulps:").and_then(|k| k.parse().ok()).map(Contract::Ulps),
        }
    }

    pub fn name(&self) -> String {
        match self {
            Contract::ExactBits => "exact-bits".into(),
            Contract::NanEqual => "nan-equal".into(),
            Contract::Ulps(k) => format!("ulps:{k}"),
            Contract::DeclaredFailure => "declared-failure".into(),
        }
    }

    /// `Contract.word`.
    pub fn word(&self, a: u32, b: u32) -> bool {
        match self {
            Contract::ExactBits => a == b,
            Contract::NanEqual => f32_results::same(a, b),
            Contract::Ulps(k) => !f32_results::is_nan(a) && !f32_results::is_nan(b) && ulp_dist(a, b) <= *k,
            Contract::DeclaredFailure => false,
        }
    }

    /// `Contract.accepts`.
    pub fn accepts(&self, want: &Obs, got: &Obs) -> bool {
        match (self, want, got) {
            (Contract::DeclaredFailure, Obs::Failure, Obs::Failure) => true,
            (Contract::DeclaredFailure, _, _) => false,
            (c, Obs::Value(e), Obs::Value(g)) => e.len() == g.len() && e.iter().zip(g).all(|(a, b)| c.word(*a, *b)),
            _ => false,
        }
    }
}

/// `key`: the position of a pattern on the ordered line of binary32 values.
fn key(w: u32) -> u64 {
    if w >> 31 == 1 {
        (1u64 << 31) - u64::from(w & 0x7fff_ffff)
    } else {
        (1u64 << 31) + u64::from(w)
    }
}

fn ulp_dist(a: u32, b: u32) -> u64 {
    key(a).abs_diff(key(b))
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Obs {
    Value(Vec<u32>),
    Failure,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Outcome {
    Passed,
    Failed,
    Unsupported,
    Skipped,
    Unavailable,
}

pub const OUTCOMES: [Outcome; 5] =
    [Outcome::Passed, Outcome::Failed, Outcome::Unsupported, Outcome::Skipped, Outcome::Unavailable];

impl Outcome {
    pub fn name(&self) -> &'static str {
        match self {
            Outcome::Passed => "passed",
            Outcome::Failed => "failed",
            Outcome::Unsupported => "unsupported",
            Outcome::Skipped => "skipped",
            Outcome::Unavailable => "unavailable",
        }
    }
}

/// `classify`. `got` is `None` when the case was not executed.
pub fn classify(available: bool, supported: bool, selected: bool, c: Contract, want: &Obs, got: Option<&Obs>) -> Outcome {
    if !available {
        Outcome::Unavailable
    } else if !supported {
        Outcome::Unsupported
    } else if !selected {
        Outcome::Skipped
    } else {
        match got {
            None => Outcome::Skipped,
            Some(o) => {
                if c.accepts(want, o) {
                    Outcome::Passed
                } else {
                    Outcome::Failed
                }
            }
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Verdict {
    Pass,
    Fail,
    Incomplete,
}

impl Verdict {
    pub fn name(&self) -> &'static str {
        match self {
            Verdict::Pass => "pass",
            Verdict::Fail => "fail",
            Verdict::Incomplete => "incomplete",
        }
    }
}

/// `verdict` on results given as (operation, outcome).
pub fn verdict<'a>(required: &[&str], rs: impl Iterator<Item = (&'a str, Outcome)> + Clone) -> Verdict {
    if rs.clone().any(|(_, o)| o == Outcome::Failed) {
        return Verdict::Fail;
    }
    let admissible = rs
        .clone()
        .all(|(op, o)| o == Outcome::Passed || (o == Outcome::Unsupported && !required.contains(&op)));
    let covered = required.iter().all(|r| rs.clone().any(|(op, o)| op == *r && o == Outcome::Passed));
    if !required.is_empty() && admissible && covered {
        Verdict::Pass
    } else {
        Verdict::Incomplete
    }
}

/// What a target adapter supplies.
pub trait Target {
    /// Err(reason) when the target cannot run on this machine.
    fn available(&self) -> Result<(), String>;
    /// The target has the capability that the operation needs.
    fn supports(&self, op: &str) -> bool;
    /// Encodes the input words, calls the target and reads its results back as words.
    fn call(&mut self, op: &str, inputs: &[u32]) -> Obs;
}

pub struct Op {
    pub name: String,
    pub contract: Contract,
    pub fields: Vec<usize>,
}

pub struct Spec {
    pub model: String,
    pub fields: usize,
    pub inputs: Vec<usize>,
    pub ops: Vec<Op>,
}

fn fail_input(msg: String) -> ! {
    eprintln!("{msg}");
    exit(2)
}

impl Spec {
    pub fn parse(text: &str) -> Result<Spec, String> {
        let (mut model, mut fields, mut inputs, mut ops) = (None, None, None, Vec::new());
        let num = |t: &str| t.parse::<usize>().map_err(|_| format!("not a field number: {t}"));
        for (n, line) in text.lines().enumerate() {
            let line = line.split('#').next().unwrap_or("").trim();
            let w: Vec<&str> = line.split_whitespace().collect();
            match w.as_slice() {
                [] => {}
                ["model", m] => model = Some(m.to_string()),
                ["fields", f] => fields = Some(num(f)?),
                ["inputs", fs @ ..] if !fs.is_empty() => inputs = Some(fs.iter().map(|f| num(f)).collect::<Result<_, _>>()?),
                ["op", name, contract, fs @ ..] => {
                    let contract = Contract::parse(contract).ok_or(format!("line {}: unknown contract {contract}", n + 1))?;
                    if fs.is_empty() && contract != Contract::DeclaredFailure {
                        return Err(format!("line {}: operation {name} without result fields", n + 1));
                    }
                    if ops.iter().any(|o: &Op| o.name == *name) {
                        return Err(format!("line {}: operation {name} twice", n + 1));
                    }
                    ops.push(Op { name: name.to_string(), contract, fields: fs.iter().map(|f| num(f)).collect::<Result<_, _>>()? });
                }
                _ => return Err(format!("line {}: not a directive: {line}", n + 1)),
            }
        }
        let spec = Spec {
            model: model.ok_or("no model")?,
            fields: fields.ok_or("no fields")?,
            inputs: inputs.ok_or("no inputs")?,
            ops,
        };
        if spec.ops.is_empty() {
            return Err("no operation".into());
        }
        let max = spec.inputs.iter().chain(spec.ops.iter().flat_map(|o| &o.fields)).max().copied().unwrap_or(0);
        if max >= spec.fields {
            return Err(format!("field {max} out of range of {} fields", spec.fields));
        }
        Ok(spec)
    }
}

/// The counts of one operation.
#[derive(Default, Clone)]
struct OpCounts {
    outcomes: [u64; 5],
    /// The words of the executed cases compared under the operation's contract (NaN counts for
    /// nan-equal only).
    words: Agreement,
}

fn index(o: Outcome) -> usize {
    OUTCOMES.iter().position(|x| *x == o).unwrap()
}

fn outcome_counts(c: &[u64; 5]) -> String {
    OUTCOMES.iter().zip(c).map(|(o, n)| format!("{n} {}", o.name())).collect::<Vec<_>>().join(", ")
}

pub struct Options {
    pub name: String,
    pub select_every: u64,
    pub drop: Vec<String>,
    pub unavailable: Option<String>,
    pub control: Option<String>,
    pub dump: Option<String>,
}

/// Runs every case of the specification on the target and prints the report. Returns the verdict.
pub fn run(spec: &Spec, vectors: &str, target: &mut dyn Target, opt: &Options) -> Verdict {
    let available = match opt.unavailable.clone().map_or_else(|| target.available(), Err) {
        Err(r) => {
            println!("target {}: unavailable: {r}", opt.name);
            false
        }
        Ok(()) => {
            println!("target {}: available", opt.name);
            true
        }
    };
    let required: Vec<&str> = spec.ops.iter().map(|o| o.name.as_str()).collect();
    let mut counts = vec![OpCounts::default(); spec.ops.len()];
    let mut results: Vec<(usize, Outcome)> = Vec::new();
    let mut dump = String::new();
    let mut shown = 0;
    let mut case = 0u64;
    for (n, line) in vectors.lines().enumerate() {
        let w: Vec<u32> = line
            .split_whitespace()
            .map(|t| t.parse().unwrap_or_else(|_| fail_input(format!("vectors line {}: not a u32: {t}", n + 1))))
            .collect();
        if w.len() != spec.fields {
            fail_input(format!("vectors line {}: {} fields, expected {}", n + 1, w.len(), spec.fields));
        }
        let inputs: Vec<u32> = spec.inputs.iter().map(|&i| w[i]).collect();
        for (k, op) in spec.ops.iter().enumerate() {
            case += 1;
            let want = if op.contract == Contract::DeclaredFailure { Obs::Failure } else { Obs::Value(op.fields.iter().map(|&i| w[i]).collect()) };
            let supported = !opt.drop.contains(&op.name) && target.supports(&op.name);
            let selected = case % opt.select_every == 0;
            let got = if available && supported && selected { Some(target.call(&op.name, &inputs)) } else { None };
            let o = classify(available, supported, selected, op.contract, &want, got.as_ref());
            if let (Some(Obs::Value(g)), Obs::Value(e)) = (&got, &want) {
                for (a, b) in g.iter().zip(e) {
                    if op.contract == Contract::NanEqual {
                        counts[k].words.compare(*a, *b);
                    } else {
                        // NaN counts mean nothing for other contracts: only words and mismatches.
                        counts[k].words.compared += 1;
                        counts[k].words.mismatched += u64::from(!op.contract.word(*a, *b));
                    }
                }
                if g.len() != e.len() {
                    counts[k].words.mismatched += 1;
                }
            }
            if let Some(g) = &got {
                let _ = writeln!(dump, "{}", dump_line(n + 1, &op.name, g));
            }
            if o == Outcome::Failed && shown < 5 {
                shown += 1;
                println!("failed: line {} {} inputs {:x?}: got {:x?}, expected {:x?}", n + 1, op.name, inputs, got.as_ref().unwrap(), want);
            }
            counts[k].outcomes[index(o)] += 1;
            results.push((k, o));
        }
    }
    let mut total = [0u64; 5];
    let mut all_nan = Agreement::default();
    let mut all_exact = Agreement::default();
    for (op, c) in spec.ops.iter().zip(&counts) {
        for i in 0..5 {
            total[i] += c.outcomes[i];
        }
        println!("op {} ({}): {} cases: {}", op.name, op.contract.name(), c.outcomes.iter().sum::<u64>(), outcome_counts(&c.outcomes));
        if op.contract == Contract::NanEqual {
            println!("{}", c.words.line(&format!("op {} words", op.name)));
        } else {
            println!("op {} words: {} results compared, {} mismatched", op.name, c.words.compared, c.words.mismatched);
        }
        let all = if op.contract == Contract::NanEqual { &mut all_nan } else { &mut all_exact };
        all.compared += c.words.compared;
        all.nan += c.words.nan;
        all.nan_bits_differ += c.words.nan_bits_differ;
        all.mismatched += c.words.mismatched;
    }
    println!("model {}: {} vectors lines, {} operations", spec.model, vectors.lines().count(), spec.ops.len());
    println!("cases: {case}: {}", outcome_counts(&total));
    if all_nan.compared > 0 {
        println!("{}", all_nan.line("reference vector words"));
    }
    if all_exact.compared > 0 {
        println!("exact words: {} results compared, {} mismatched", all_exact.compared, all_exact.mismatched);
    }
    for (op, c) in spec.ops.iter().zip(&counts) {
        if c.outcomes[index(Outcome::Passed)] == 0 {
            println!("not covered: {} has no passed case", op.name);
        }
    }
    if case == 0 {
        println!("not covered: no case");
    }
    let v = verdict(&required, results.iter().map(|(k, o)| (required[*k], *o)));
    println!("verdict: {}", v.name());
    if let Some(path) = &opt.dump {
        std::fs::write(path, dump).unwrap_or_else(|e| fail_input(format!("cannot write {path}: {e}")));
    }
    v
}

fn parse_obs(s: &str) -> Obs {
    if s == "fail" {
        return Obs::Failure;
    }
    let v = s.strip_prefix("v:").unwrap_or_else(|| fail_input(format!("not an observation: {s}")));
    Obs::Value(if v.is_empty() { vec![] } else { v.split(',').map(hex).collect() })
}

fn hex(s: &str) -> u32 {
    u32::from_str_radix(s.trim_start_matches("0x"), 16).unwrap_or_else(|_| fail_input(format!("not a hex word: {s}")))
}

fn contract(s: &str) -> Contract {
    Contract::parse(s).unwrap_or_else(|| fail_input(format!("not a contract: {s}")))
}

fn bit(s: &str) -> bool {
    s == "1"
}

/// One line of a dump: `LINE OP fail` for a failure, `LINE OP v W...` for a value of zero or
/// more words (decimal).
fn dump_line(n: usize, op: &str, o: &Obs) -> String {
    match o {
        Obs::Failure => format!("{n} {op} fail"),
        Obs::Value(v) => std::iter::once(format!("{n} {op} v")).chain(v.iter().map(|x| x.to_string())).collect::<Vec<_>>().join(" "),
    }
}

fn parse_dump(text: &str) -> Result<std::collections::BTreeMap<(usize, String), Obs>, String> {
    let mut m = std::collections::BTreeMap::new();
    for line in text.lines() {
        let bad = || format!("not a dump line: {line:?}");
        let w: Vec<&str> = line.split(' ').collect();
        let n: usize = w.first().and_then(|t| t.parse().ok()).ok_or_else(bad)?;
        let op = w.get(1).filter(|t| !t.is_empty()).ok_or_else(bad)?;
        let o = match w.get(2..) {
            Some(["fail"]) => Obs::Failure,
            Some(["v", ws @ ..]) => Obs::Value(ws.iter().map(|t| t.parse().map_err(|_| bad())).collect::<Result<_, _>>()?),
            _ => return Err(bad()),
        };
        if m.insert((n, op.to_string()), o).is_some() {
            return Err(format!("a case twice in a dump: {line:?}"));
        }
    }
    Ok(m)
}

/// Writes observations as dump lines and reads them back: a value of no words, of one and of
/// several words, and a failure must each come back unchanged, and a malformed line must be
/// refused.
fn dump_self_test() -> Result<(), String> {
    let obs = [Obs::Value(vec![]), Obs::Value(vec![0]), Obs::Value(vec![1, 4294967295]), Obs::Failure];
    let text: String = obs.iter().enumerate().map(|(i, o)| dump_line(i + 1, "op", o) + "\n").collect();
    let back = parse_dump(&text)?;
    for (i, o) in obs.iter().enumerate() {
        if back.get(&(i + 1, "op".to_string())) != Some(o) {
            return Err(format!("dump: {o:?} read back as {:?}", back.get(&(i + 1, "op".to_string()))));
        }
    }
    for bad in ["1 op", "1 op 5", "1 op v x", "1 op fail 5", "x op v", "1  v", "1 op v\n1 op fail"] {
        if parse_dump(bad).is_ok() {
            return Err(format!("dump: the malformed text {bad:?} was read"));
        }
    }
    Ok(())
}

/// Compares the observations of two targets (dumps of `run --dump`) with each other under the
/// contracts of the specification. This is a comparison of targets, not a check against the
/// model: two targets can agree on a wrong result. Returns whether every case of either dump is
/// in both and agrees.
pub fn agree(spec: &Spec, a: &str, b: &str) -> bool {
    let (da, db) = match (parse_dump(a), parse_dump(b)) {
        (Ok(da), Ok(db)) => (da, db),
        (Err(e), _) | (_, Err(e)) => fail_input(e),
    };
    let (mut both, mut differ, mut one) = (0u64, 0u64, 0u64);
    for (k, oa) in &da {
        match (db.get(k), spec.ops.iter().find(|o| o.name == k.1)) {
            (Some(ob), Some(op)) => {
                both += 1;
                let same = match (oa, ob) {
                    (Obs::Failure, Obs::Failure) => true,
                    (Obs::Value(x), Obs::Value(y)) => {
                        let c = if op.contract == Contract::DeclaredFailure { Contract::ExactBits } else { op.contract };
                        x.len() == y.len() && x.iter().zip(y).all(|(p, q)| c.word(*p, *q))
                    }
                    _ => false,
                };
                differ += u64::from(!same);
            }
            (_, None) => fail_input(format!("dump: operation {} is not in the specification", k.1)),
            (None, _) => one += 1,
        }
    }
    one += db.keys().filter(|k| !da.contains_key(*k)).count() as u64;
    println!("targets compared with each other: {both} cases in both, {differ} differ, {one} in one only");
    both > 0 && differ == 0 && one == 0
}

/// Compares every decision of the table printed by the Lean definitions with this file's.
pub fn self_test(table: &str) -> Result<usize, String> {
    f32_results::self_test().map_err(|e| format!("scripts/f32_results.rs: {e}"))?;
    dump_self_test()?;
    let mut rows = 0;
    for line in table.lines() {
        let w: Vec<&str> = line.split(' ').collect();
        let (got, want) = match w.as_slice() {
            ["word", c, a, b, d] => (contract(c).word(hex(a), hex(b)).to_string(), bit(d).to_string()),
            ["obs", c, e, g, d] => (contract(c).accepts(&parse_obs(e), &parse_obs(g)).to_string(), bit(d).to_string()),
            ["classify", av, su, se, c, e, g, o] => {
                let g = if *g == "none" { None } else { Some(parse_obs(g)) };
                (classify(bit(av), bit(su), bit(se), contract(c), &parse_obs(e), g.as_ref()).name().to_string(), o.to_string())
            }
            ["verdict", req, rs, v] => {
                let req: Vec<&str> = if *req == "-" { vec![] } else { req.split(',').collect() };
                let rs: Vec<(&str, Outcome)> = if *rs == "-" { vec![] } else { rs.split(',').collect() }
                    .into_iter()
                    .map(|r: &str| {
                        let (op, o) = r.split_once(':').unwrap_or_else(|| fail_input(format!("not a result: {r}")));
                        (op, *OUTCOMES.iter().find(|x| x.name() == o).unwrap_or_else(|| fail_input(format!("not an outcome: {o}"))))
                    })
                    .collect();
                (verdict(&req, rs.iter().copied()).name().to_string(), v.to_string())
            }
            _ => return Err(format!("not a table row: {line}")),
        };
        if got != want {
            return Err(format!("{line}: this runner decides {got}"));
        }
        rows += 1;
    }
    if rows == 0 {
        return Err("the table has no rows".into());
    }
    Ok(rows)
}

fn read(path: &str) -> String {
    std::fs::read_to_string(path).unwrap_or_else(|e| fail_input(format!("cannot read {path}: {e}")))
}

/// The `main` of an adapter: `make` builds the target from the options (for its controls).
pub fn main_with<T: Target>(make: impl FnOnce(&Options) -> T) {
    let args: Vec<String> = std::env::args().collect();
    let usage = || -> ! {
        eprintln!("usage: {0} self-test TABLE | {0} agree SPEC DUMP_A DUMP_B | {0} run SPEC VECTORS [--name NAME] [--select-every K] [--drop OP] [--unavailable REASON] [--control NAME] [--dump FILE]", args[0]);
        exit(2)
    };
    match args.get(1).map(String::as_str) {
        Some("self-test") if args.len() == 3 => match self_test(&read(&args[2])) {
            Ok(n) => println!("self-test: {n} rows of the Lean table decided alike; dump lines read back"),
            Err(e) => {
                eprintln!("self-test: {e}");
                exit(1)
            }
        },
        Some("agree") if args.len() == 5 => {
            let spec = Spec::parse(&read(&args[2])).unwrap_or_else(|e| fail_input(format!("{}: {e}", args[2])));
            exit(if agree(&spec, &read(&args[3]), &read(&args[4])) { 0 } else { 1 })
        }
        Some("run") if args.len() >= 4 => {
            let mut opt = Options { name: "target".into(), select_every: 1, drop: vec![], unavailable: None, control: None, dump: None };
            let mut i = 4;
            while i < args.len() {
                let v = args.get(i + 1).cloned().unwrap_or_else(|| usage());
                match args[i].as_str() {
                    "--name" => opt.name = v,
                    "--select-every" => opt.select_every = v.parse().ok().filter(|k| *k > 0).unwrap_or_else(|| usage()),
                    "--drop" => opt.drop.push(v),
                    "--unavailable" => opt.unavailable = Some(v),
                    "--control" => opt.control = Some(v),
                    "--dump" => opt.dump = Some(v),
                    _ => usage(),
                }
                i += 2;
            }
            let spec = Spec::parse(&read(&args[2])).unwrap_or_else(|e| fail_input(format!("{}: {e}", args[2])));
            if let Err(e) = f32_results::self_test() {
                fail_input(format!("scripts/f32_results.rs: {e}"));
            }
            let mut target = make(&opt);
            let v = run(&spec, &read(&args[3]), &mut target, &opt);
            exit(if v == Verdict::Pass { 0 } else { 1 })
        }
        _ => usage(),
    }
}
