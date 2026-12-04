// Tests the emitted Rust of experiments/complex-pairs on the CPU.
//
// Usage: vectors_cpu VECTORS_FILE
//
// Every line of `generate vectors` is sixteen bit patterns: `a b c d`, then the real and the
// imaginary part of ComplexPairs.add, mul, divNaive, smithC, smithD and divSmith32. The first
// ten compiled functions must have the bits of the first ten result words, zero signs included,
// NaN as NaN, and complex_div_smith_re and complex_div_smith_im, which choose the branch of
// Smith's algorithm themselves (ComplexPairs.divSmithSel), those of the last two. The last two
// words are also compared with Smith's division composed here from the emitted branches by
// `d.abs() <= c.abs()`.
//
// Negative control: the composition with the branch inverted must differ from the vectors on
// at least one line.
//
// Exit code 0 if every word agrees and the control differs, 1 otherwise, 2 on a usage or
// input error.
use complex_pairs::*;
use std::process::exit;

const NAMES: [&str; 12] = [
    "complex_add_re",
    "complex_add_im",
    "complex_mul_re",
    "complex_mul_im",
    "complex_div_naive_re",
    "complex_div_naive_im",
    "complex_div_smith_c_re",
    "complex_div_smith_c_im",
    "complex_div_smith_d_re",
    "complex_div_smith_d_im",
    "complex_div_smith_re",
    "complex_div_smith_im",
];

fn same(got: f32, want: u32) -> bool {
    let want = f32::from_bits(want);
    (got.is_nan() && want.is_nan()) || got.to_bits() == want.to_bits()
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() != 2 {
        eprintln!("usage: vectors_cpu VECTORS_FILE");
        exit(2);
    }
    let text = std::fs::read_to_string(&args[1]).unwrap_or_else(|e| {
        eprintln!("cannot read {}: {e}", args[1]);
        exit(2)
    });
    let mut lines = 0u64;
    let mut mismatches = [0u64; 12];
    let mut smith_mismatches = 0u64;
    let mut inverted_differs = 0u64;
    for (number, line) in text.lines().enumerate() {
        let words: Vec<u32> = line
            .split_whitespace()
            .map(|w| {
                w.parse().unwrap_or_else(|_| {
                    eprintln!("line {}: not a u32: {w}", number + 1);
                    exit(2)
                })
            })
            .collect();
        if words.len() != 16 {
            eprintln!("line {}: expected sixteen words", number + 1);
            exit(2);
        }
        lines += 1;
        let (a, b, c, d) = (
            f32::from_bits(words[0]),
            f32::from_bits(words[1]),
            f32::from_bits(words[2]),
            f32::from_bits(words[3]),
        );
        let got = [
            complex_add_re(a, c),
            complex_add_im(b, d),
            complex_mul_re(a, b, c, d),
            complex_mul_im(a, b, c, d),
            complex_div_naive_re(a, b, c, d),
            complex_div_naive_im(a, b, c, d),
            complex_div_smith_c_re(a, b, c, d),
            complex_div_smith_c_im(a, b, c, d),
            complex_div_smith_d_re(a, b, c, d),
            complex_div_smith_d_im(a, b, c, d),
            complex_div_smith_re(a, b, c, d),
            complex_div_smith_im(a, b, c, d),
        ];
        for i in 0..12 {
            if !same(got[i], words[4 + i]) {
                mismatches[i] += 1;
            }
        }
        // Smith's division: the branch for |d| <= |c| (false when either is a NaN).
        let c_branch = d.abs() <= c.abs();
        let smith = if c_branch { (got[6], got[7]) } else { (got[8], got[9]) };
        if !same(smith.0, words[14]) {
            smith_mismatches += 1;
        }
        if !same(smith.1, words[15]) {
            smith_mismatches += 1;
        }
        let inverted = if c_branch { (got[8], got[9]) } else { (got[6], got[7]) };
        if !same(inverted.0, words[14]) || !same(inverted.1, words[15]) {
            inverted_differs += 1;
        }
    }
    if lines == 0 {
        eprintln!("no vectors");
        exit(2);
    }
    let mut total = smith_mismatches;
    for i in 0..12 {
        println!("function {}: {} vectors, {} mismatches", NAMES[i], lines, mismatches[i]);
        total += mismatches[i];
    }
    println!("composition div_smith: {lines} vectors, {smith_mismatches} mismatched words");
    println!("vectors: {lines} lines, {total} mismatched words");
    println!("control inverted branch: differs from the vectors on {inverted_differs} lines");
    if total != 0 || inverted_differs == 0 {
        exit(1);
    }
}
