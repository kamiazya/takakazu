// Checks the generated gather (crate `scalar_params_gather`, built from the emitted
// out/gather/scalar_params_gather.rs) against the vectors computed from the IR program in Lean
// (`lake exe generate gather-vectors`: a header line, then lines of s, k, the 16 cells of src and
// the 16 cells of dst after the run, as decimal bit patterns; dst starts as zeros). Each vector
// calls gather with its own s and k. NaN results are compared as NaN; every other value bit for
// bit.
//
// Usage: gather_cpu VECTORS_FILE. Prints "gather vectors matched by the compiled gather: M of T"
// and exits with 0 if every vector matched; otherwise "gather vectors mismatched: K of T" and 1;
// 2 on a usage or input error.
use std::process::exit;

use scalar_params_gather::gather;

const N: usize = 16;

fn same(x: f32, y: f32) -> bool {
    (x.is_nan() && y.is_nan()) || x.to_bits() == y.to_bits()
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() != 2 {
        eprintln!("usage: gather_cpu VECTORS_FILE");
        exit(2);
    }
    let text = std::fs::read_to_string(&args[1]).unwrap_or_else(|e| {
        eprintln!("cannot read {}: {e}", args[1]);
        exit(2);
    });
    let mut lines = text.lines();
    if !lines.next().unwrap_or("").starts_with("scalar-params gather len 16 ") {
        eprintln!("expected the header scalar-params gather len 16 ...");
        exit(2);
    }
    let (mut count, mut failed) = (0usize, 0usize);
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
        if words.len() != 2 + 2 * N {
            eprintln!("expected {} words: {line}", 2 + 2 * N);
            exit(2);
        }
        let (s, k) = (f32::from_bits(words[0]), words[1]);
        let src: [f32; N] = std::array::from_fn(|i| f32::from_bits(words[2 + i]));
        let mut dst = [0f32; N];
        gather(&src, &mut dst, s, k);
        if let Some(i) = (0..N).find(|&i| !same(dst[i], f32::from_bits(words[2 + N + i]))) {
            if failed < 5 {
                println!("vector {count} (k {k}): cell {i}: rust {:#010x}, lean {:#010x}", dst[i].to_bits(), words[2 + N + i]);
            }
            failed += 1;
        }
        count += 1;
    }
    if failed > 0 {
        println!("gather vectors mismatched: {failed} of {count}");
        exit(1);
    }
    println!("gather vectors matched by the compiled gather: {count} of {count}");
}
