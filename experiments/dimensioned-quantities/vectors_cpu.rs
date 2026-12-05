// Tests the emitted Rust of experiments/dimensioned-quantities on the CPU.
//
// Usage: vectors_cpu VECTORS_FILE
//
// Every line `IN OUT` of `generate vectors` must hold for the compiled function: rayleigh on
// the binary32 value with the bits IN returns the bits OUT, the value of the lowered program in
// the IR's binary32 semantics (round-to-nearest-even). The results are compared under the
// equality of scripts/f32_results.rs (equal bits on results that are not NaN, the sign of zero
// included; a NaN for a NaN, whatever its bits), and the counts are printed ("binary32 vectors:
// C results compared, N both NaN (D of them with different bits), M mismatched"). The inputs are
// finite and positive, and so are the expected results.
//
// Exit code 0 if every line held, 1 otherwise, 2 on a usage error.
use dimensioned_quantities::rayleigh;
use std::process::exit;

#[path = "../../scripts/f32_results.rs"]
mod f32_results;
use f32_results::Agreement;

fn parse(s: &str, line: &str) -> u32 {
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
    if let Err(e) = f32_results::self_test() {
        eprintln!("scripts/f32_results.rs: {e}");
        exit(2);
    }
    let text = std::fs::read_to_string(&args[1]).unwrap_or_else(|e| {
        eprintln!("cannot read {}: {e}", args[1]);
        exit(2)
    });
    let (mut count, mut mismatches) = (0u64, 0u64);
    let mut results = Agreement::default();
    for line in text.lines() {
        let fields: Vec<&str> = line.split_whitespace().collect();
        if fields.len() != 2 {
            eprintln!("bad line: {line}");
            exit(2);
        }
        let (input, want) = (parse(fields[0], line), parse(fields[1], line));
        let got = rayleigh(f32::from_bits(input)).to_bits();
        count += 1;
        if !results.compare(got, want) {
            if mismatches < 5 {
                eprintln!("mismatch: rayleigh({input:#010x}) = {got:#010x}, expected {want:#010x}");
            }
            mismatches += 1;
        }
    }
    println!("{}", results.line("binary32 vectors"));
    println!("vectors: {count} input vectors, {mismatches} mismatches");
    if count == 0 || mismatches != 0 {
        exit(1);
    }
}
