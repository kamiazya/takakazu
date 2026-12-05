// Checks the generated wave_step (crate `scalar_params`, built from the emitted
// out/scalar_params.rs) against the test vectors computed from the IR program in Lean
// (`lake exe generate vectors`: a header line, then lines of the name of the parameter set,
// the parameters a, b and d, the 64 cells of cur, of prev and of the next field, as decimal
// f32 bit patterns). Each vector calls wave_step with its own parameter values. Every cell of
// the next field is compared under the equality of scripts/f32_results.rs (equal bits on results
// that are not NaN, the sign of zero included; a NaN for a NaN, whatever its bits), and cur must
// keep its bits.
//
// Usage: vectors_cpu VECTORS_FILE. Prints the counts of the comparison ("reference vectors: C
// results compared, N both NaN (D of them with different bits), M mismatched"), then "vectors
// matched by the compiled wave_step: M of T" and exits with 0 if every vector matched; otherwise prints "vectors mismatched: K of T" and
// exits with 1; 2 on a usage or input error.
use std::process::exit;

use scalar_params::wave_step;

#[path = "../../scripts/f32_results.rs"]
mod f32_results;
use f32_results::Agreement;

const N: usize = 64;

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() != 2 {
        eprintln!("usage: vectors_cpu VECTORS_FILE");
        exit(2);
    }
    if let Err(e) = f32_results::self_test() {
        eprintln!("scripts/f32_results.rs: {e}");
        exit(2);
    }
    let text = std::fs::read_to_string(&args[1]).unwrap_or_else(|e| {
        eprintln!("cannot read {}: {e}", args[1]);
        exit(2);
    });
    let mut lines = text.lines();
    let head = lines.next().unwrap_or("");
    if !head.starts_with("scalar-params side 8 ") {
        eprintln!("expected an 8 x 8 grid: {head}");
        exit(2);
    }
    let mut count = 0usize;
    let mut failed = 0usize;
    // Every cell of every vector is compared (and counted), not only up to the first that differs.
    let mut cells = Agreement::default();
    for line in lines {
        let mut fields = line.split(' ');
        let name = fields.next().unwrap_or("");
        let words: Vec<u32> = fields
            .map(|w| {
                w.parse().unwrap_or_else(|_| {
                    eprintln!("not a u32: {w}");
                    exit(2);
                })
            })
            .collect();
        if words.len() != 3 + 3 * N {
            eprintln!("expected {} words: {line}", 3 + 3 * N);
            exit(2);
        }
        let (a, b, d) = (f32::from_bits(words[0]), f32::from_bits(words[1]), f32::from_bits(words[2]));
        let cur: [f32; N] = std::array::from_fn(|k| f32::from_bits(words[3 + k]));
        let mut prev: [f32; N] = std::array::from_fn(|k| f32::from_bits(words[3 + N + k]));
        let cur_before = cur;
        wave_step(&cur, &mut prev, a, b, d);
        let differ: Vec<usize> = (0..N).filter(|&k| !cells.compare(prev[k].to_bits(), words[3 + 2 * N + k])).collect();
        let bad = differ.first().copied().or_else(|| (0..N).find(|&k| cur[k].to_bits() != cur_before[k].to_bits()));
        if let Some(k) = bad {
            if failed < 5 {
                println!(
                    "vector {count} (set {name}): cell {k}: rust {:#010x}, lean {:#010x}",
                    prev[k].to_bits(),
                    words[3 + 2 * N + k]
                );
            }
            failed += 1;
        }
        count += 1;
    }
    println!("{}", cells.line("reference vectors"));
    if failed > 0 {
        println!("vectors mismatched: {failed} of {count}");
        exit(1);
    }
    println!("vectors matched by the compiled wave_step: {count} of {count}");
}
