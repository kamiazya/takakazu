// Runs one generated function of batch_failures on the vectors of `lake exe generate vectors`
// and reports a verdict.
//
// Usage: driver VECTORS FUNCTION CONTRACT
//
// A line of VECTORS after the header `params N BOUND` holds the 2N operand words of a batch
// and the 4N + 2 words that the reference leaves (decimal u32). For each line the driver fills
// an array with the operands and sets the 2N + 2 words that the program writes to 0xA5A5A5A5,
// calls FUNCTION on it, and compares the words under CONTRACT:
//
//   words           every word equals the expected word;
//   first-identity  every word but word 4N equals the expected word, and word 4N equals the
//                   status word of the expected cell at the minimum failing index (the
//                   expected word 4N + 1), or 0 when that word is N (no failure).
//
// Each case is passed or failed; the verdict is pass when there is at least one case and none
// failed, fail when a case failed, and incomplete when there is no case. The words of the
// outcomes and the verdict are those of the conformance runner of this repository; nothing
// else is taken from it. Exit code 0 for pass, 1 for fail, 3 for incomplete, 2 for wrong
// arguments or input.

use std::env;
use std::fs;
use std::process::exit;

const N: usize = 8;
const WORDS: usize = 4 * N + 2;

fn fail_input(msg: &str) -> ! {
    eprintln!("{msg}");
    exit(2)
}

fn function(name: &str) -> fn(&mut [u32; WORDS]) {
    match name {
        "batch" => batch_failures::batch,
        "batch_reverse" => batch_failures::batch_reverse,
        "batch_lost" => batch_failures::batch_lost,
        "batch_sentinel" => batch_failures::batch_sentinel,
        "first_forward" => batch_failures::first_forward,
        "first_reverse" => batch_failures::first_reverse,
        _ => fail_input(&format!("unknown function: {name}")),
    }
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() != 4 {
        fail_input("usage: driver VECTORS FUNCTION CONTRACT");
    }
    let f = function(&args[2]);
    let first_identity = match args[3].as_str() {
        "words" => false,
        "first-identity" => true,
        c => fail_input(&format!("unknown contract: {c}")),
    };
    let text = fs::read_to_string(&args[1]).unwrap_or_else(|e| fail_input(&format!("{}: {e}", args[1])));
    let mut lines = text.lines();
    let header = lines.next().unwrap_or_else(|| fail_input("empty vectors file"));
    if header.split_whitespace().nth(1) != Some(&N.to_string()) {
        fail_input(&format!("the vectors are not for {N} elements: {header}"));
    }
    let (mut cases, mut passed, mut failed, mut mismatched) = (0u64, 0u64, 0u64, 0u64);
    for (no, line) in lines.enumerate() {
        let w: Vec<u32> = line
            .split_whitespace()
            .map(|t| t.parse().unwrap_or_else(|_| fail_input(&format!("line {}: not a u32: {t}", no + 2))))
            .collect();
        if w.len() != 2 * N + WORDS {
            fail_input(&format!("line {}: {} words, expected {}", no + 2, w.len(), 2 * N + WORDS));
        }
        let mut state = [0xA5A5_A5A5u32; WORDS];
        state[..2 * N].copy_from_slice(&w[..2 * N]);
        let mut expected = [0u32; WORDS];
        expected.copy_from_slice(&w[2 * N..]);
        if first_identity {
            let m = expected[4 * N + 1] as usize;
            expected[4 * N] = if m < N { expected[2 * N + m] } else { 0 };
        }
        f(&mut state);
        let bad = state.iter().zip(expected.iter()).filter(|(a, b)| a != b).count() as u64;
        cases += 1;
        mismatched += bad;
        if bad == 0 {
            passed += 1;
        } else {
            failed += 1;
        }
    }
    let verdict = if failed > 0 {
        "fail"
    } else if cases == 0 {
        "incomplete"
    } else {
        "pass"
    };
    println!("function: {} contract: {}", args[2], args[3]);
    println!("cases: {cases} passed: {passed} failed: {failed} mismatched words: {mismatched}");
    println!("verdict: {verdict}");
    exit(match verdict {
        "pass" => 0,
        "fail" => 1,
        _ => 3,
    })
}
