// Checks the generated wave_step (crate `wave_grid`, built from the emitted out/.../wave_grid.rs)
// against the test vectors computed from the IR program in Lean (`lake exe generate vectors`: a
// line "params n ...", then lines of the n * n cells of cur, of prev and of the next field, as
// decimal f32 bit patterns).
//
// Usage: vectors_cpu VECTORS_FILE. Exit code 0 if every check passed, 1 if one failed, 2 on a
// usage or input error.
use std::process::exit;

use wave_grid::wave_step;

const N: usize = 64;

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
    if head.split(' ').nth(1) != Some("8") {
        eprintln!("expected an 8 x 8 grid: {head}");
        exit(2);
    }
    let mut count = 0usize;
    let mut failed = 0usize;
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
        let got: Vec<u32> = prev.iter().map(|x| x.to_bits()).collect();
        if got[..] != words[2 * N..] {
            let k = (0..N).find(|&k| got[k] != words[2 * N + k]).unwrap();
            println!("vector {count}: cell {k}: rust {:#010x}, lean {:#010x}", got[k], words[2 * N + k]);
            failed += 1;
        }
        count += 1;
    }
    if failed > 0 {
        println!("{failed} of {count} vectors differ");
        exit(1);
    }
    println!("all {count} vectors equal to the Lean reference, bit for bit");
}
