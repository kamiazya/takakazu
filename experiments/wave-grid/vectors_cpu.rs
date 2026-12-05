// Checks the generated wave_step (crate `wave_grid`, built from the emitted out/.../wave_grid.rs)
// against the test vectors computed from the IR program in Lean (`lake exe generate vectors`: a
// line "params n ...", then lines of the n * n cells of cur, of prev and of the next field, as
// decimal f32 bit patterns). Every cell of the next field is compared under the equality of
// scripts/f32_results.rs (equal bits on results that are not NaN, the sign of zero included; a
// NaN for a NaN, whatever its bits), and the counts are printed: the results compared, those NaN
// on both sides and, of those, the ones with different bits.
//
// Usage: vectors_cpu VECTORS_FILE. Exit code 0 if every check passed, 1 if one failed, 2 on a
// usage or input error.
use std::process::exit;

use wave_grid::wave_step;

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
    if head.split(' ').nth(1) != Some("8") {
        eprintln!("expected an 8 x 8 grid: {head}");
        exit(2);
    }
    let mut count = 0usize;
    let mut failed = 0usize;
    // Every cell of every vector is compared (and counted), not only up to the first that differs.
    let mut cells = Agreement::default();
    for line in lines {
        let words: Vec<u32> = line
            .split(' ')
            .map(|w| {
                w.parse().unwrap_or_else(|_| {
                    eprintln!("not a u32: {w}");
                    exit(2);
                })
            })
            .collect();
        if words.len() != 3 * N {
            eprintln!("expected {} words: {line}", 3 * N);
            exit(2);
        }
        let cur: [f32; N] = std::array::from_fn(|k| f32::from_bits(words[k]));
        let mut prev: [f32; N] = std::array::from_fn(|k| f32::from_bits(words[N + k]));
        wave_step(&cur, &mut prev);
        let bad: Vec<usize> = (0..N).filter(|&k| !cells.compare(prev[k].to_bits(), words[2 * N + k])).collect();
        if let Some(&k) = bad.first() {
            if failed < 5 {
                println!("vector {count}: cell {k}: rust {:#010x}, lean {:#010x}", prev[k].to_bits(), words[2 * N + k]);
            }
            failed += 1;
        }
        count += 1;
    }
    println!("{}", cells.line("reference vectors"));
    if failed > 0 {
        println!("{failed} of {count} vectors differ");
        exit(1);
    }
    println!("all {count} vectors equal to the Lean reference under bit equality up to NaN");
}
