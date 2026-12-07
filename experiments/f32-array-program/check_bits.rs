// The Rust bits check of the experiment f32-array-program (H5, H8, C7). Hand-written, no
// crates. Reads the Lean vectors (`lake exe generate vectors`, hexadecimal bit patterns) and
// compares the compiled functions of the generated library with them, bit for bit, a NaN
// with a NaN of any bits (payloads are not compared):
//
//   oklab r g b L a b   S (oklab_l, oklab_a, oklab_b called in turn), R, D, R and D rewritten,
//                       and D0, each against the three outputs;
//   div a b c d re im   the two single-result functions and the rewritten two-result one;
//   assoc x y z o1 o2   C2's program `assoc` and a candidate in place of its rewrite: `assoc_rw`,
//                       or with --assoc-mutant the printed function of C2's mutant (C7), which
//                       must differ.
//
// Usage: check_bits VECTORS [--assoc-mutant | --dump]. Exit code 0 when nothing differs, 1
// otherwise. --dump also prints the observed bits of every variant on every input, for the
// record records/rust-check.json.
use f32_array_program as g;
use std::{env, fs, process};

fn is_nan(x: u32) -> bool {
    x & 0x7f80_0000 == 0x7f80_0000 && x & 0x007f_ffff != 0
}

/// Counts of one comparison: results compared, NaN on both sides, mismatched.
#[derive(Default)]
struct Tally {
    compared: usize,
    nan: usize,
    mismatched: usize,
    dump: bool,
}

impl Tally {
    fn add(&mut self, what: &str, got: &[f32], want: &[u32]) {
        if self.dump {
            let bits: Vec<String> = got.iter().map(|x| format!("{:08x}", x.to_bits())).collect();
            println!("observed {what}: {}", bits.join(" "));
        }
        for (a, &b) in got.iter().zip(want) {
            let a = a.to_bits();
            self.compared += 1;
            if is_nan(a) && is_nan(b) {
                self.nan += 1;
            } else if a != b {
                self.mismatched += 1;
                if self.mismatched <= 10 {
                    eprintln!("mismatch: {what}: got {a:08x}, Lean vectors {b:08x}");
                }
            }
        }
    }
}

fn hex(s: &str) -> u32 {
    u32::from_str_radix(s, 16).unwrap_or_else(|_| {
        eprintln!("not a hexadecimal word: {s}");
        process::exit(2)
    })
}

fn main() {
    let args: Vec<String> = env::args().collect();
    let (mutant, dump) = match args.get(2).map(String::as_str) {
        None => (false, false),
        Some("--assoc-mutant") => (true, false),
        Some("--dump") => (false, true),
        Some(other) => {
            eprintln!("unknown option {other}");
            process::exit(2)
        }
    };
    let text = fs::read_to_string(args.get(1).expect("usage: check_bits VECTORS [--assoc-mutant | --dump]"))
        .expect("cannot read the vectors");
    let mut oklab = Tally { dump, ..Tally::default() };
    let mut div = Tally { dump, ..Tally::default() };
    let (mut colours, mut quads, mut triples, mut differ) = (0usize, 0usize, 0usize, 0usize);
    let mut first_differs = false;
    let candidate: fn(f32, f32, f32) -> [f32; 2] = if mutant { g::assoc_mutant } else { g::assoc_rw };
    for line in text.lines() {
        let words: Vec<&str> = line.split_whitespace().collect();
        let w: Vec<u32> = words[1..].iter().map(|s| hex(s)).collect();
        let f = |i: usize| f32::from_bits(w[i]);
        match words[0] {
            "oklab" => {
                colours += 1;
                let (r, gr, b) = (f(0), f(1), f(2));
                let want = &w[3..6];
                let s = [g::oklab_l(r, gr, b), g::oklab_a(r, gr, b), g::oklab_b(r, gr, b)];
                oklab.add(&format!("S on {line}"), &s, want);
                oklab.add(&format!("R on {line}"), &g::oklab_r(r, gr, b), want);
                oklab.add(&format!("D on {line}"), &g::oklab_d(r, gr, b), want);
                oklab.add(&format!("R rewritten on {line}"), &g::oklab_r_rw(r, gr, b), want);
                oklab.add(&format!("D rewritten on {line}"), &g::oklab_d_rw(r, gr, b), want);
                oklab.add(&format!("D0 on {line}"), &g::oklab_d0(r, gr, b), want);
            }
            "div" => {
                quads += 1;
                let (a, b, c, d) = (f(0), f(1), f(2), f(3));
                let want = &w[4..6];
                let singles = [g::div_naive_re(a, b, c, d), g::div_naive_im(a, b, c, d)];
                div.add(&format!("single-result functions on {line}"), &singles, want);
                div.add(&format!("div_naive on {line}"), &g::div_naive(a, b, c, d), want);
            }
            "assoc" => {
                let (x, y, z) = (f(0), f(1), f(2));
                let want = &w[3..5];
                let base = g::assoc(x, y, z);
                let mut own = Tally::default();
                own.add(&format!("assoc on {line}"), &base, want);
                if own.mismatched > 0 {
                    eprintln!("the unmutated assoc differs from the Lean vectors");
                    process::exit(1);
                }
                let got = candidate(x, y, z);
                let differs = got.iter().zip(&base).any(|(a, b)| {
                    let (a, b) = (a.to_bits(), b.to_bits());
                    a != b && !(is_nan(a) && is_nan(b))
                });
                if differs {
                    differ += 1;
                    if triples == 0 {
                        first_differs = true;
                    }
                }
                triples += 1;
            }
            other => {
                eprintln!("unknown line kind {other}");
                process::exit(2)
            }
        }
    }
    println!(
        "oklab: {colours} inputs, {} results compared, {} NaN on both sides, {} mismatched",
        oklab.compared, oklab.nan, oklab.mismatched
    );
    println!(
        "div: {quads} inputs, {} results compared, {} NaN on both sides, {} mismatched",
        div.compared, div.nan, div.mismatched
    );
    let name = if mutant { "assoc_mutant" } else { "assoc_rw" };
    let first = if first_differs { "differs" } else { "agrees" };
    println!("assoc ({name}): {triples} triples, {differ} differ from assoc, the first {first}");
    if oklab.mismatched + div.mismatched + differ > 0 || colours == 0 || quads == 0 || triples == 0 {
        process::exit(1);
    }
}
