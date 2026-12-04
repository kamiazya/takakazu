// Compares the generated API (crate refinement_api) with the vectors of the Lean model
// (`lake exe generate vectors`). Lines, words in decimal:
//
//   seed = V      the constant XORSHIFT32_SEED
//   step X = Y    the raw step xorshift32_step
//   state X = R   the checked constructor xorshift32_state; R is `none` or the word
//   next X = Y    the refined step xorshift32_next, on the state the checked constructor
//                 returns for X
//
// The functions are bound at their refined types below, so this file compiles only against an
// API with those signatures. For a `next` line the refined step is not called when the raw
// step returns 0 on X: the refined step would then construct a NonZeroU32 from 0, which is
// undefined behaviour. Such a line counts as a mismatch.
//
// Usage: vectors_cpu VECTORS_FILE. Exit code 0 if every line agrees, 1 on a mismatch, 2 on a
// usage or input error.
use core::num::NonZeroU32;
use std::process::exit;

const SEED: NonZeroU32 = refinement_api::XORSHIFT32_SEED;
const STEP: fn(u32) -> u32 = refinement_api::xorshift32_step;
const STATE: fn(u32) -> Option<NonZeroU32> = refinement_api::xorshift32_state;
const NEXT: fn(NonZeroU32) -> NonZeroU32 = refinement_api::xorshift32_next;

fn show(r: Option<u32>) -> String {
    match r {
        Some(w) => w.to_string(),
        None => "none".to_string(),
    }
}

/// What the API returns for the left side of a line, or an error for a malformed line.
fn api(fields: &[&str]) -> Result<String, String> {
    let word = |s: &str| s.parse::<u32>().map_err(|_| format!("not a u32: {s}"));
    match fields {
        ["seed"] => Ok(SEED.get().to_string()),
        ["step", x] => Ok(STEP(word(x)?).to_string()),
        ["state", x] => Ok(show(STATE(word(x)?).map(NonZeroU32::get))),
        ["next", x] => {
            let x = word(x)?;
            if STEP(x) == 0 {
                return Ok("not called: the raw step returns 0".to_string());
            }
            match STATE(x) {
                Some(s) => Ok(NEXT(s).get().to_string()),
                None => Ok("no state".to_string()),
            }
        }
        _ => Err("unknown line".to_string()),
    }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() != 2 {
        eprintln!("usage: vectors_cpu VECTORS_FILE");
        exit(2);
    }
    let text = std::fs::read_to_string(&args[1]).unwrap_or_else(|e| {
        eprintln!("{}: {e}", args[1]);
        exit(2);
    });
    let (mut lines, mut mismatches, mut rejected) = (0u32, 0u32, 0u32);
    for (i, line) in text.lines().enumerate() {
        let Some((left, want)) = line.split_once(" = ") else {
            eprintln!("line {}: expected 'name [word] = result'", i + 1);
            exit(2);
        };
        let fields: Vec<&str> = left.split(' ').collect();
        let got = api(&fields).unwrap_or_else(|e| {
            eprintln!("line {}: {e}", i + 1);
            exit(2);
        });
        lines += 1;
        if fields[0] == "state" && got == "none" {
            rejected += 1;
        }
        if got != want {
            if mismatches == 0 {
                println!("first mismatch: line {}: {left}: api {got}, vector {want}", i + 1);
            }
            mismatches += 1;
        }
    }
    if lines == 0 {
        eprintln!("no vectors");
        exit(2);
    }
    println!("words rejected by the checked constructor: {rejected}");
    println!("vectors: {lines} lines, {mismatches} mismatches");
    exit(if mismatches == 0 { 0 } else { 1 });
}
