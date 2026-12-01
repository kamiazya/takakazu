// Checks the generated heat_step and heat_advance (crate `heat_grid`, built from the emitted
// out/heat_grid*.rs) against the test vectors computed from the Lean reference
// (`lake exe generate vectors`: a line "params n p s boundary", then lines of n cells and the
// n cells after one step, decimal).
//
// Usage: vectors_cpu VECTORS_FILE. Exit code 0 if every check passed, 1 if one failed,
// 2 on a usage or input error.
use std::process::exit;

use heat_grid::{heat_advance, heat_step};

const N: usize = 8;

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
        eprintln!("expected 8 cells: {head}");
        exit(2);
    }
    let mut count = 0usize;
    for (n, line) in lines.enumerate() {
        let fields: Vec<u32> = line
            .split(' ')
            .map(|f| f.parse().unwrap_or_else(|_| {
                eprintln!("line {}: not a u32: {f}", n + 2);
                exit(2);
            }))
            .collect();
        if fields.len() != 2 * N {
            eprintln!("line {}: expected {} fields", n + 2, 2 * N);
            exit(2);
        }
        let u: [u32; N] = fields[..N].try_into().unwrap();
        let want: [u32; N] = fields[N..].try_into().unwrap();
        let got = heat_step(u[0], u[1], u[2], u[3], u[4], u[5], u[6], u[7]);
        let mut advanced = u;
        heat_advance(&mut advanced);
        if got != want || advanced != want {
            println!("line {}: {u:?}: step {got:?}, advance {advanced:?}, reference {want:?}", n + 2);
            exit(1);
        }
        count += 1;
    }
    if count == 0 {
        eprintln!("no vectors in {}", args[1]);
        exit(2);
    }
    println!("{head}: reference vectors matched by heat_step and heat_advance: {count}");
}
