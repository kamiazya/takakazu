// Tests the emitted Rust of experiments/integer-sqrt on the CPU.
//
// Usage: vectors_cpu VECTORS_FILE
//
// Every line of `generate vectors` must hold for the compiled functions:
//
// * `s n r f`: isqrt_u32(n) must be r, and r must meet r * r <= n < (r + 1) * (r + 1) in u64
//   arithmetic (a check of the vector itself, independent of the model). f is the value of
//   the floating-point shortcut floor(sqrt(f32(n))) in the binary32 model of the generator;
//   the shortcut computed here, (n as f32).sqrt().floor() as u32, must equal f. The inputs
//   where f differs from r are counted: the shortcut is wrong there.
// * `g x0 ... x48 g a`: window_gain on the array of the 49 samples, the gain factor g and a
//   result word must store a in word 50 and leave the other 50 words unchanged.
//
// Exit code 0 if every comparison held, 1 otherwise, 2 on a usage error.
use integer_sqrt::*;
use std::process::exit;

fn parse<T: std::str::FromStr>(s: &str, line: &str) -> T {
    s.parse().unwrap_or_else(|_| {
        eprintln!("bad field {s:?} in line: {line}");
        exit(2)
    })
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() != 2 {
        eprintln!("usage: vectors_cpu VECTORS_FILE");
        exit(2);
    }
    let text = std::fs::read_to_string(&args[1]).unwrap_or_else(|e| {
        eprintln!("{}: {e}", args[1]);
        exit(2)
    });

    let (mut ns, mut ng, mut mismatches) = (0usize, 0usize, 0usize);
    let (mut shortcut_wrong, mut model_differences) = (0usize, 0usize);
    let mut known_wrong = 0usize;
    for line in text.lines() {
        let f: Vec<&str> = line.split(' ').collect();
        match f[0] {
            "s" if f.len() == 4 => {
                ns += 1;
                let n: u32 = parse(f[1], line);
                let r: u32 = parse(f[2], line);
                let model: u32 = parse(f[3], line);
                let got = isqrt_u32(n);
                let (n64, r64) = (u64::from(n), u64::from(r));
                let spec = r64 * r64 <= n64 && n64 < (r64 + 1) * (r64 + 1);
                if got != r || !spec {
                    mismatches += 1;
                    if mismatches <= 5 {
                        println!("  mismatch: {line}: isqrt_u32 {got}, specification {spec}");
                    }
                }
                let shortcut = (n as f32).sqrt().floor() as u32;
                if shortcut != model {
                    model_differences += 1;
                    if model_differences <= 5 {
                        println!("  shortcut differs from the model: {line}: {shortcut}");
                    }
                }
                if shortcut != r {
                    shortcut_wrong += 1;
                    if n == 16_785_408 || n == u32::MAX {
                        known_wrong += 1;
                    }
                }
            }
            "g" if f.len() == 52 => {
                ng += 1;
                let mut state = [0u32; 51];
                for (w, s) in state.iter_mut().zip(&f[1..51]) {
                    *w = parse(s, line);
                }
                state[50] = 0xDEAD_BEEF;
                let before = state;
                let a: u32 = parse(f[51], line);
                window_gain(&mut state);
                if state[50] != a || state[..50] != before[..50] {
                    mismatches += 1;
                    if mismatches <= 5 {
                        println!("  mismatch: {line}: window_gain {}", state[50]);
                    }
                }
            }
            _ => {
                eprintln!("unknown line: {line}");
                exit(2);
            }
        }
    }
    println!("vectors: {ns} isqrt inputs, {ng} window inputs, {mismatches} mismatches");
    println!(
        "shortcut: wrong on {shortcut_wrong} of {ns} isqrt inputs ({known_wrong} of 16785408 and 4294967295), {model_differences} differences from the model"
    );
    if ns == 0 || ng == 0 || mismatches != 0 || model_differences != 0 || known_wrong != 2 {
        exit(1);
    }
}
