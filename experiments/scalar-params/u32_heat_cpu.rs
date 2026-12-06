// Checks the generated heat step (crate `scalar_params_u32`, built from the emitted
// out/u32/scalar_params_u32.rs) against the vectors computed from the IR program in Lean
// (`lake exe generate u32-vectors`: a header line, then lines of the name of the parameter set,
// p, q, s, the 16 cells before and the 16 cells after the step, as decimal integers). Each vector
// calls heat_advance with its own p, q and s. Every word is compared bit for bit.
//
// Usage: u32_heat_cpu VECTORS_FILE. Prints "u32 heat vectors matched by the compiled
// heat_advance: M of T" and exits with 0 if every vector matched; otherwise "u32 heat vectors
// mismatched: K of T, in J of S sets" and 1; 2 on a usage or input error.
use std::process::exit;

use scalar_params_u32::heat_advance;

const N: usize = 16;

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() != 2 {
        eprintln!("usage: u32_heat_cpu VECTORS_FILE");
        exit(2);
    }
    let text = std::fs::read_to_string(&args[1]).unwrap_or_else(|e| {
        eprintln!("cannot read {}: {e}", args[1]);
        exit(2);
    });
    let mut lines = text.lines();
    if !lines.next().unwrap_or("").starts_with("scalar-params u32-heat len 16 ") {
        eprintln!("expected the header scalar-params u32-heat len 16 ...");
        exit(2);
    }
    let (mut count, mut failed) = (0usize, 0usize);
    let (mut sets, mut failed_sets): (Vec<String>, Vec<String>) = (Vec::new(), Vec::new());
    for line in lines {
        let mut fields = line.split(' ');
        let name = fields.next().unwrap_or("").to_string();
        let words: Vec<u32> = fields
            .map(|w| {
                w.parse().unwrap_or_else(|_| {
                    eprintln!("not a u32: {w}");
                    exit(2);
                })
            })
            .collect();
        if words.len() != 3 + 2 * N {
            eprintln!("expected {} words after the name: {line}", 3 + 2 * N);
            exit(2);
        }
        if !sets.contains(&name) {
            sets.push(name.clone());
        }
        let (p, q, s) = (words[0], words[1], words[2]);
        let mut state: [u32; N] = std::array::from_fn(|i| words[3 + i]);
        heat_advance(&mut state, p, q, s);
        if let Some(i) = (0..N).find(|&i| state[i] != words[3 + N + i]) {
            if failed < 5 {
                println!("vector {count} (set {name}): cell {i}: rust {:#010x}, lean {:#010x}", state[i], words[3 + N + i]);
            }
            failed += 1;
            if !failed_sets.contains(&name) {
                failed_sets.push(name.clone());
            }
        }
        count += 1;
    }
    if failed > 0 {
        println!("u32 heat vectors mismatched: {failed} of {count}, in {} of {} sets", failed_sets.len(), sets.len());
        exit(1);
    }
    println!("u32 heat vectors matched by the compiled heat_advance: {count} of {count}");
}
