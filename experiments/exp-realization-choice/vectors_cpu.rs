// H10 of PREREGISTRATION.md: the compiled Rust of both rows against the vectors of the IR
// (`lake exe generate vectors`: lines "paper wash v k y pw poly", decimal f32 bit patterns, where
// y = 0.0 - v * k and pw = paper * wash are the values of the channel's declarations and poly the
// value of the inlined channel in the IR's semantics, or "none" where it has none).
//
// * native (crate `erc_native`, the row with the assumed call): beer_lambert(paper, wash, v, k)
//   must equal pw * y.exp() computed here from the Lean values (the call cannot be in the vectors;
//   y.exp() is Rust's f32::exp, as in the emitted code);
// * polynomial (crate `erc_poly`): beer_lambert must equal poly, on the lines where it has a
//   value.
//
// Both under the equality of scripts/f32_results.rs (the same bits on results that are not NaN, a
// NaN for a NaN). Usage: vectors_cpu VECTORS_FILE. Prints "native: ..." and "polynomial: ..."
// (the line of f32_results::Agreement), "polynomial without a Lean value: N lines", and exits with
// 0 if nothing mismatched, 1 otherwise, 2 on a usage or input error.
use std::process::exit;

#[path = "../../scripts/f32_results.rs"]
mod f32_results;
use f32_results::Agreement;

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
    let word = |s: &str| -> u32 {
        s.parse().unwrap_or_else(|_| {
            eprintln!("not a u32: {s}");
            exit(2)
        })
    };
    let (mut native, mut poly) = (Agreement::default(), Agreement::default());
    let mut no_value = 0u64;
    for line in text.lines() {
        let w: Vec<&str> = line.split(' ').collect();
        if w.len() != 7 {
            eprintln!("expected 7 words: {line}");
            exit(2);
        }
        let [p, wa, v, k, y, pw] = [0, 1, 2, 3, 4, 5].map(|i| f32::from_bits(word(w[i])));
        let zn = erc_native::beer_lambert(p, wa, v, k);
        let want = pw * y.exp();
        if !native.compare_f32(zn, want) {
            println!("  native mismatch: {line}: got {:08x}, want {:08x}", zn.to_bits(), want.to_bits());
        }
        let zp = erc_poly::beer_lambert(p, wa, v, k);
        if w[6] == "none" {
            no_value += 1;
        } else if !poly.compare(zp.to_bits(), word(w[6])) {
            println!("  polynomial mismatch: {line}: got {:08x}", zp.to_bits());
        }
    }
    println!("{}", native.line("native"));
    println!("{}", poly.line("polynomial"));
    println!("polynomial without a Lean value: {no_value} lines");
    exit(if native.mismatched == 0 && poly.mismatched == 0 { 0 } else { 1 });
}
