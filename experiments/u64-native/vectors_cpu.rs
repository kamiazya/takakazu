// Checks the generated Rust functions of the three kernels against the reference values of
// `lake exe generate vectors` (lines "mix Z OUT", "seed S OUT1 OUT2" and "xorshift X OUT",
// decimal u64): the
// native functions (crate `u64_native`, from `generate rust native`) and the pair functions
// (crate `u64_pairs`, from `generate rust pairs`, with each u64 as two u32 words, upper
// first). For each kernel and each printing it prints the number of states and of mismatched
// states. The negative controls of check.sh link this program with a `u64_native` crate
// printed with a fault, and require mismatches.
//
// Usage: vectors_cpu VECTORS_FILE. Exit code 0 if every value matched, 1 if one did not, 2 on
// a usage or input error.
use std::process::exit;

fn split(x: u64) -> (u32, u32) {
    ((x >> 32) as u32, x as u32)
}

fn join(hi: u32, lo: u32) -> u64 {
    ((hi as u64) << 32) | lo as u64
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
    // (states, native mismatched, pair mismatched) for mix and seed.
    let mut mix = (0u64, 0u64, 0u64);
    let mut seed = (0u64, 0u64, 0u64);
    let mut xs = (0u64, 0u64, 0u64);
    for (i, line) in text.lines().enumerate() {
        let f: Vec<&str> = line.split_whitespace().collect();
        let n: Vec<u64> = f[1..].iter().map(|w| w.parse().unwrap_or_else(|_| {
            eprintln!("line {}: not a u64: {w}", i + 1);
            exit(2);
        })).collect();
        match (f[0], n.len()) {
            ("mix", 2) => {
                let (z, want) = (n[0], n[1]);
                mix.0 += 1;
                if u64_native::splitmix64_mix(z) != [want] {
                    mix.1 += 1;
                }
                let (h, l) = split(z);
                let w = u64_pairs::splitmix64_mix(h, l);
                if join(w[0], w[1]) != want {
                    mix.2 += 1;
                }
            }
            ("seed", 3) => {
                let (s, want) = (n[0], [n[1], n[2]]);
                seed.0 += 1;
                if u64_native::splitmix64_seed(s) != want {
                    seed.1 += 1;
                }
                let (h, l) = split(s);
                let w = u64_pairs::splitmix64_seed(h, l);
                if [join(w[0], w[1]), join(w[2], w[3])] != want {
                    seed.2 += 1;
                }
            }
            ("xorshift", 2) => {
                let (x, want) = (n[0], n[1]);
                xs.0 += 1;
                if u64_native::xorshift64_step(x) != [want] {
                    xs.1 += 1;
                }
                let (h, l) = split(x);
                let w = u64_pairs::xorshift64_step(h, l);
                if join(w[0], w[1]) != want {
                    xs.2 += 1;
                }
            }
            _ => {
                eprintln!("line {}: expected \"mix Z OUT\", \"seed S OUT1 OUT2\" or \"xorshift X OUT\"", i + 1);
                exit(2);
            }
        }
    }
    if mix.0 == 0 || seed.0 == 0 || xs.0 == 0 {
        eprintln!("no vectors of a kernel");
        exit(2);
    }
    println!("mix native: {} states, {} mismatched", mix.0, mix.1);
    println!("mix pairs: {} states, {} mismatched", mix.0, mix.2);
    println!("seed native: {} states, {} mismatched", seed.0, seed.1);
    println!("seed pairs: {} states, {} mismatched", seed.0, seed.2);
    println!("xorshift native: {} states, {} mismatched", xs.0, xs.1);
    println!("xorshift pairs: {} states, {} mismatched", xs.0, xs.2);
    exit(if mix.1 + mix.2 + seed.1 + seed.2 + xs.1 + xs.2 == 0 { 0 } else { 1 });
}
