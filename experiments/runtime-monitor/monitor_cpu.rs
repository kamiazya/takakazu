// The CPU adapter of experiments/runtime-monitor (crate `runtime_monitor`, built from the
// emitted out/runtime_monitor.rs). Execution and IO are here; the generated functions do none.
//
// Usage: monitor_cpu vectors VECTORS_FILE
//        monitor_cpu observe CALLS_FILE ARTIFACT TOOLCHAIN TARGET RECORDS_FILE
//
// vectors: every line `name args = results` (decimal u32 words) of `lake exe generate vectors`
// must hold for the compiled function of that name. The vectors and the mismatches are counted
// for each function (`function NAME: N vectors, K mismatches`), so that check.sh can require
// that a mutant of one function fails on the vectors of that function and of no other.
//
// observe: repeats the runs of `lake exe generate calls`, one call a line,
// `run contract policy call a b = y outcome`, where `y outcome` is what the Lean model gives.
// The policy (`off`, `always`, `every:N`) decides whether the call is checked. A checked call
// of `between` calls midpoint_monitored, which returns the output and the verdict; a checked
// call of `near` calls midpoint and then monitor_near on the output; a call that is not checked
// calls midpoint alone and is `unchecked`; a contract with no monitor here is `unsupported`.
// One record a call is written to RECORDS_FILE, with the context given on the command line
// (ARTIFACT is the hash of the generated code, which check.sh computes; this program does not
// hash its own code). The output and the outcome are compared with the model's.
//
// A test of the calls that were run, not a proof. Exit code 0 if every comparison held, 1
// otherwise, 2 on a usage or input error.
use std::io::Write;
use std::process::exit;

use runtime_monitor::*;

const NAMES: [&str; 5] =
    ["midpoint", "monitor_between", "monitor_near", "midpoint_monitored", "midpoint_enforced"];

fn call(k: usize, x: &[u32]) -> Option<Vec<u32>> {
    match (k, x) {
        (0, &[a, b]) => Some(vec![midpoint(a, b)]),
        (1, &[a, b, y]) => Some(vec![monitor_between(a, b, y)]),
        (2, &[a, b, y]) => Some(vec![monitor_near(a, b, y)]),
        (3, &[a, b]) => Some(midpoint_monitored(a, b).to_vec()),
        (4, &[a, b]) => Some(midpoint_enforced(a, b).to_vec()),
        _ => None,
    }
}

fn read(path: &str) -> String {
    std::fs::read_to_string(path).unwrap_or_else(|e| {
        eprintln!("cannot read {path}: {e}");
        exit(2);
    })
}

fn words(n: usize, s: &str) -> Vec<u32> {
    s.split_whitespace()
        .map(|x| {
            x.parse().unwrap_or_else(|_| {
                eprintln!("line {n}: not a u32: {x}");
                exit(2);
            })
        })
        .collect()
}

fn vectors(path: &str) -> bool {
    let text = read(path);
    let mut per_fn = [(0usize, 0usize); 5];
    let (mut count, mut bad) = (0usize, 0usize);
    for (i, line) in text.lines().enumerate() {
        let n = i + 1;
        let Some((head, tail)) = line.split_once(" = ") else {
            eprintln!("line {n}: expected 'name args = results'");
            exit(2);
        };
        let (name, rest) = head.split_once(' ').unwrap_or((head, ""));
        let (x, want) = (words(n, rest), words(n, tail));
        let Some(k) = NAMES.iter().position(|&f| f == name) else {
            eprintln!("line {n}: unknown function: {line}");
            exit(2);
        };
        let Some(got) = call(k, &x) else {
            eprintln!("line {n}: wrong number of arguments: {line}");
            exit(2);
        };
        per_fn[k].0 += 1;
        if got != want {
            per_fn[k].1 += 1;
            if bad < 5 {
                println!("line {n}: {name}{x:?}: {got:?}, vector {want:?}");
            }
            bad += 1;
        }
        count += 1;
    }
    if count == 0 {
        eprintln!("no vectors in {path}");
        exit(2);
    }
    for (name, (vectors, mismatches)) in NAMES.iter().zip(&per_fn) {
        println!("function {name}: {vectors} vectors, {mismatches} mismatches");
    }
    println!("vectors: {count} lines, {bad} mismatches");
    bad == 0
}

/// Whether the policy checks the call with this index.
fn checks(n: usize, policy: &str, index: u64) -> bool {
    match policy {
        "off" => false,
        "always" => true,
        _ => {
            let every = policy.strip_prefix("every:").and_then(|x| x.parse::<u64>().ok());
            let Some(every) = every else {
                eprintln!("line {n}: unknown policy: {policy}");
                exit(2);
            };
            every != 0 && index % every == 0
        }
    }
}

fn verdict(word: u32) -> &'static str {
    match word {
        1 => "success",
        0 => "violation",
        // A generated monitor returns 0 or 1; any other word is not a verdict.
        _ => "unchecked",
    }
}

/// The output and the outcome of one call under a contract.
fn observe_call(contract: &str, checked: bool, a: u32, b: u32) -> (u32, &'static str) {
    match contract {
        "between" if checked => {
            let [y, code] = midpoint_monitored(a, b);
            (y, verdict(code))
        }
        "near" if checked => {
            let y = midpoint(a, b);
            (y, verdict(monitor_near(a, b, y)))
        }
        "between" | "near" => (midpoint(a, b), "unchecked"),
        // No monitor was generated for any other contract.
        _ => (midpoint(a, b), "unsupported"),
    }
}

fn observe(calls: &str, artifact: &str, toolchain: &str, target: &str, records: &str) -> bool {
    let text = read(calls);
    let mut out = std::fs::File::create(records).unwrap_or_else(|e| {
        eprintln!("cannot write {records}: {e}");
        exit(2);
    });
    let (mut count, mut bad) = (0usize, 0usize);
    for (i, line) in text.lines().enumerate() {
        let n = i + 1;
        let f: Vec<&str> = line.split_whitespace().collect();
        let [run, contract, policy, index, a, b, "=", want_y, want_outcome] = f[..] else {
            eprintln!("line {n}: expected 'run contract policy call a b = y outcome'");
            exit(2);
        };
        let nums = words(n, &format!("{a} {b} {want_y}"));
        let (a, b, want_y) = (nums[0], nums[1], nums[2]);
        let index: u64 = index.parse().unwrap_or_else(|_| {
            eprintln!("line {n}: not a call index: {index}");
            exit(2);
        });
        let (y, outcome) = observe_call(contract, checks(n, policy, index), a, b);
        writeln!(
            out,
            "run={run} contract={contract} artifact={artifact} toolchain={toolchain} \
             target={target} policy={policy} call={index} a={a} b={b} y={y} outcome={outcome}"
        )
        .unwrap_or_else(|e| {
            eprintln!("cannot write {records}: {e}");
            exit(2);
        });
        if y != want_y || outcome != want_outcome {
            if bad < 5 {
                println!("line {n}: {run} call {index}: {y} {outcome}, model {want_y} {want_outcome}");
            }
            bad += 1;
        }
        count += 1;
    }
    if count == 0 {
        eprintln!("no calls in {calls}");
        exit(2);
    }
    println!("observations: {count} calls, {bad} mismatches against the model");
    bad == 0
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let ok = match args.iter().map(String::as_str).collect::<Vec<_>>()[..] {
        [_, "vectors", path] => vectors(path),
        [_, "observe", calls, artifact, toolchain, target, records] => {
            observe(calls, artifact, toolchain, target, records)
        }
        _ => {
            eprintln!("usage: monitor_cpu vectors VECTORS_FILE");
            eprintln!("       monitor_cpu observe CALLS_FILE ARTIFACT TOOLCHAIN TARGET RECORDS_FILE");
            exit(2);
        }
    };
    if !ok {
        println!("FAILED");
        exit(1);
    }
    println!("all comparisons held");
}
