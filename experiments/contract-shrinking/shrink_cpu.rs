// The shrinker of the model, ported by hand to Rust, run on the emitted Rust function of the
// mutant, against the vectors of `lake exe generate vectors`.
//
// The port follows ContractShrinking.Problem.shrink and ContractShrinking.shrinkRuns. It is
// not emitted from the model and no theorem is about it: what this program shows is that its
// outcomes equal those of the model on the vectors. The subject, `bounded_u32_try_mutant`, is
// the emitted function (the crate `contract_shrinking`).
//
// Usage: shrink_cpu VECTORS_FILE TARGET BUILD
//
// TARGET and BUILD are the identity that the caller recorded (in check.sh, the SHA-256 of the
// emitted Rust file and the rustc version and options). They are copied into every report
// and are not verified here.
//
// Output: a line `report ...` for every vector line of the mode `checked` whose outcome is a
// shrink with the measure of the input as fuel, the first five mismatches, a line
// `mode NAME: N vectors, M mismatches` for each mode, and
// `vectors: N lines, M mismatches`. Exit code 0 if no line differs, 1 otherwise, 2 on a usage
// or input error.
use contract_shrinking::bounded_u32_try_mutant;
use std::process::exit;

type Input = (u32, u32);

const MODES: [&str; 8] = [
    "checked",
    "fails-only",
    "pre-only",
    "constant",
    "fading",
    "alternating",
    "exact",
    "parity",
];

/// The precondition of the contract: a bound that is not 0.
fn pre(x: Input) -> bool {
    x.1 != 0
}

/// The reference, written here from the C code of arc4random_uniform: one try.
fn reference(r: u32, bound: u32) -> [u32; 2] {
    if bound < 2 {
        return [0, 1];
    }
    let min = bound.wrapping_neg() % bound;
    [r % bound, (r >= min) as u32]
}

/// The subject violates the postcondition of the contract of the mode: its value is not
/// below the bound or, in the mode `exact`, its output is not the output of the reference.
fn subject_fails(mode: usize, x: Input) -> bool {
    let words = bounded_u32_try_mutant(x.0, x.1);
    if MODES[mode] == "exact" {
        words != reference(x.0, x.1)
    } else {
        !(words[0] < x.1)
    }
}

/// Whether the failure is observed on `x` in the run with index `run`.
fn oracle(mode: usize, x: Input, run: u64) -> bool {
    let observed = match MODES[mode] {
        "fading" => run < 3,
        "alternating" => run % 2 == 0,
        "parity" => run == 0 || x.0 % 2 == 1,
        _ => true,
    };
    observed && subject_fails(mode, x)
}

#[derive(PartialEq)]
enum Verdict {
    Reproduced,
    Flaky,
    NotReproduced,
}

/// The verdict of the runs 0 to k - 1 of `x`.
fn verdict(mode: usize, k: u64, x: Input) -> Verdict {
    let failed = (0..k).filter(|&run| oracle(mode, x, run)).count() as u64;
    if k != 0 && failed == k {
        Verdict::Reproduced
    } else if failed != 0 {
        Verdict::Flaky
    } else {
        Verdict::NotReproduced
    }
}

/// Whether the mode checks the precondition, and whether it checks the failure.
fn checks(mode: usize) -> (bool, bool) {
    (MODES[mode] != "fails-only", MODES[mode] != "pre-only")
}

/// A candidate is accepted when it passes every check of the mode.
fn accept(mode: usize, k: u64, x: Input) -> bool {
    let (checks_pre, checks_failure) = checks(mode);
    (!checks_pre || pre(x)) && (!checks_failure || verdict(mode, k, x) == Verdict::Reproduced)
}

/// The candidates of a word: 0, half of it and its predecessor, those below the word.
fn shrink_word(w: u32) -> Vec<u32> {
    [0, w >> 1, w.wrapping_sub(1)].into_iter().filter(|&c| c < w).collect()
}

/// The candidates of a pair: a smaller candidate with the same bound, then a smaller bound.
fn shrink_pair(x: Input) -> Vec<Input> {
    let mut out: Vec<Input> = shrink_word(x.0).into_iter().map(|c| (c, x.1)).collect();
    out.extend(shrink_word(x.1).into_iter().map(|c| (x.0, c)));
    out
}

/// The outcome of the mode for the reported input `x`, in the text of the vectors.
fn outcome(mode: usize, x: Input, fuel: u64, k: u64) -> String {
    let (checks_pre, checks_failure) = checks(mode);
    if checks_pre && !pre(x) {
        return "outside-domain".to_string();
    }
    if checks_failure {
        match verdict(mode, k, x) {
            Verdict::Reproduced => {}
            Verdict::Flaky => return "flaky".to_string(),
            Verdict::NotReproduced => return "not-reproduced".to_string(),
        }
    }
    let (mut current, mut steps) = (x, 0u64);
    let stop = loop {
        let Some(next) = shrink_pair(current).into_iter().find(|&c| accept(mode, k, c)) else {
            break "local-minimum";
        };
        if steps == fuel {
            break "fuel-exhausted";
        }
        current = next;
        steps += 1;
    };
    format!(
        "shrunk {} {} {steps} {stop} {k} {} {}",
        current.0,
        current.1,
        pre(current) as u32,
        subject_fails(mode, current) as u32
    )
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() != 4 {
        eprintln!("usage: shrink_cpu VECTORS_FILE TARGET BUILD");
        exit(2);
    }
    let (target, build) = (&args[2], &args[3]);
    let text = std::fs::read_to_string(&args[1]).unwrap_or_else(|e| {
        eprintln!("cannot read {}: {e}", args[1]);
        exit(2);
    });
    let mut per_mode = [(0usize, 0usize); 8];
    let (mut count, mut bad) = (0usize, 0usize);
    for (i, line) in text.lines().enumerate() {
        let n = i + 1;
        let malformed = || -> ! {
            eprintln!("line {n}: expected 'MODE R BOUND FUEL K = OUTCOME': {line}");
            exit(2);
        };
        let Some((head, want)) = line.split_once(" = ") else { malformed() };
        let fields: Vec<&str> = head.split(' ').collect();
        let (Some(mode), 5) = (MODES.iter().position(|&m| m == fields[0]), fields.len()) else {
            malformed()
        };
        let number = |s: &str| -> u64 { s.parse().unwrap_or_else(|_| malformed()) };
        let (r, bound, fuel, k) =
            (number(fields[1]), number(fields[2]), number(fields[3]), number(fields[4]));
        if r > u32::MAX as u64 || bound > u32::MAX as u64 {
            malformed();
        }
        let x = (r as u32, bound as u32);
        let got = outcome(mode, x, fuel, k);
        per_mode[mode].0 += 1;
        if got != want {
            per_mode[mode].1 += 1;
            if bad < 5 {
                println!("line {n}: {head}: {got}, vector {want}");
            }
            bad += 1;
        } else if MODES[mode] == "checked" && fuel == r + bound {
            let words: Vec<&str> = got.split(' ').collect();
            if words[0] == "shrunk" {
                // The record of a shrink: the original input is kept beside the shrunk one.
                println!(
                    "report original=({r}, {bound}) shrunk=({}, {}) steps={} stop={} runs={} target={target} build={build}",
                    words[1], words[2], words[3], words[4], words[5]
                );
            }
        }
        count += 1;
    }
    if count == 0 {
        eprintln!("no vectors in {}", args[1]);
        exit(2);
    }
    for (name, (vectors, mismatches)) in MODES.iter().zip(&per_mode) {
        println!("mode {name}: {vectors} vectors, {mismatches} mismatches");
    }
    println!("vectors: {count} lines, {bad} mismatches");
    if bad != 0 {
        exit(1);
    }
}
