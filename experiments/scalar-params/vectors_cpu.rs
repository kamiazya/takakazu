// Checks the generated wave_step (crate `scalar_params`, built from the emitted
// out/scalar_params.rs) against the test vectors computed from the IR program in Lean
// (`lake exe generate vectors`: a header line, then lines of the name of the parameter set,
// the parameters a, b and d, the 64 cells of cur, of prev and of the next field, as decimal
// f32 bit patterns). Each vector calls wave_step with its own parameter values. NaN results
// are compared as NaN; every other value bit for bit.
//
// Usage: vectors_cpu VECTORS_FILE. Prints "vectors matched by the compiled wave_step: M of T"
// and exits with 0 if every vector matched; otherwise prints "vectors mismatched: K of T" and
// exits with 1; 2 on a usage or input error.
use std::process::exit;

use scalar_params::wave_step;

const N: usize = 64;

fn same(x: f32, y: f32) -> bool {
    (x.is_nan() && y.is_nan()) || x.to_bits() == y.to_bits()
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() != 2 {
        eprintln!("usage: vectors_cpu VECTORS_FILE");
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
        let want = |k: usize| f32::from_bits(words[3 + 2 * N + k]);
        let bad = (0..N).find(|&k| !same(prev[k], want(k)) || cur[k].to_bits() != cur_before[k].to_bits());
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
    if failed > 0 {
        println!("vectors mismatched: {failed} of {count}");
        exit(1);
    }
    println!("vectors matched by the compiled wave_step: {count} of {count}");
}
