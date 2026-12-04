// Runs the relation-based tests of experiments/metamorphic-relations on the CPU, on the emitted
// Rust (crate `metamorphic_relations`, built from out/metamorphic_relations.rs). No test uses a
// reference output: each runs two functions, or one function twice, and compares the outputs.
//
// Usage: relations_cpu ROWS
//        relations_cpu --counterexamples ROWS
//        relations_cpu --outputs ROWS
//        relations_cpu --boundary BOUNDARY
//
// Each line of ROWS is `name w1 w2 ...`: a specification and the words of a test case, each
// `0x` and eight hexadecimal digits (an f32 is its bit pattern). The specifications, as in
// Metamorphic/U32.lean and Metamorphic/F32.lean (test case; precondition; source input;
// follow-up input; relation):
//
// * u32_saturating_add_comm, u32_wrapping_add_comm: a b; none; (a, b); (b, a); equal outputs.
// * u32_saturating_add_mono: a c b; a <= c; (a, b); (c, b); source output <= follow-up output.
// * u32_wrapping_add_mono: the same, with the precondition a <= c and c + b < 2^32.
// * sign_saturating_round_trip: x; x < 2^31; x to u32_to_i32_saturating; its output to
//   i32_to_u32_saturating; the follow-up output is x.
// * f32_add_comm: x y; none; (x, y); (y, x); equal bits, or two NaNs.
// * f32_add_sub_tolerance: x y; biased exponents in [117, 137); (x, y) to f32_add; (s, y) to
//   f32_sub with s the source output; the result d is finite and
//   2 |d - x| <= ulp(x + y) + ulp(d), x + y being the exact sum. The comparison is made in
//   integers, in units of 2^-33: under the precondition x and y are multiples of 2^-33 below
//   2^10, and a result that is not a multiple of 2^-33 below 2^30 is reported as a violation
//   (the model's result is such a multiple on every row; that is checked by check_relations.py,
//   not proven). Each term of the tolerance is rounded down to a multiple of 2^-33, which does
//   not change the comparison: the left side is an even multiple and each term a power of two.
// * f32_add_sub_identity: x y; both finite; as above; d has the bits of x. Refuted in the
//   model; it is used with --counterexamples only and needs no row.
//
// Without an option, every row must satisfy its precondition and its relation, and every
// specification except f32_add_sub_identity must have at least one row: a run that exercises
// nothing passes no test. With --counterexamples the precondition is not evaluated and every
// row must violate its relation. With --outputs nothing is checked: the source output and the
// follow-up output of every row are printed.
//
// Each line of BOUNDARY is `f32_add_sub_tolerance x y d verdict`: operands, a result d that is
// given, not computed, and what the tolerance must say of it: `accept`, `reject`, or `off-grid`
// for a result that is not a multiple of 2^-33 below 2^30, which this program reports as a
// violation whatever the tolerance says. No compiled function runs; the rows pin the bound of
// the tolerance as this program computes it (Lean theorems Metamorphic.within_boundary and
// Metamorphic.within_off_grid).
//
// Exit code 0 if the run is as required, 1 otherwise, 2 on a usage or input error.
use std::process::exit;

use metamorphic_relations::*;

/// The specifications: name, number of words, and whether a run must exercise it.
const SPECS: [(&str, usize, bool); 8] = [
    ("u32_saturating_add_comm", 2, true),
    ("u32_wrapping_add_comm", 2, true),
    ("u32_saturating_add_mono", 3, true),
    ("u32_wrapping_add_mono", 3, true),
    ("sign_saturating_round_trip", 1, true),
    ("f32_add_comm", 2, true),
    ("f32_add_sub_tolerance", 2, true),
    ("f32_add_sub_identity", 2, false),
];

/// One test case evaluated: the precondition, the relation, and the two outputs.
struct Outcome {
    pre: bool,
    rel: bool,
    source: u32,
    follow_up: u32,
}

fn exp_field(w: u32) -> u32 {
    (w >> 23) & 0xFF
}

fn is_nan(w: u32) -> bool {
    exp_field(w) == 255 && w & 0x7F_FFFF != 0
}

fn add_bits(x: u32, y: u32) -> u32 {
    f32_add(f32::from_bits(x), f32::from_bits(y)).to_bits()
}

fn sub_bits(x: u32, y: u32) -> u32 {
    f32_sub(f32::from_bits(x), f32::from_bits(y)).to_bits()
}

/// The value of a bit pattern in units of 2^-33, if it is finite, a multiple of 2^-33 and
/// below 2^30 in magnitude.
fn fixed(w: u32) -> Option<i64> {
    let e = exp_field(w) as i32;
    let f = i64::from(w & 0x7F_FFFF);
    if e == 255 {
        return None;
    }
    // The value is m * 2^(shift - 33).
    let (m, shift) = if e == 0 { (f, 1 - 150 + 33) } else { (f | 1 << 23, e - 150 + 33) };
    let v = if shift > 39 {
        return None;
    } else if shift >= 0 {
        m << shift
    } else if shift <= -24 {
        if m != 0 {
            return None;
        }
        0
    } else {
        if m & ((1 << -shift) - 1) != 0 {
            return None;
        }
        m >> -shift
    };
    Some(if w >> 31 == 1 { -v } else { v })
}

/// The spacing of binary32 values at the magnitude |v|, in units of 2^-33, rounded down to an
/// integer: 2^(floor(log2 |v|) - 23), and 0 where that is below 1.
fn ulp(v: i64) -> i64 {
    let a = v.unsigned_abs();
    if a >> 23 == 0 {
        0
    } else {
        1 << (a.ilog2() - 23)
    }
}

fn in_range(w: u32) -> bool {
    (117..137).contains(&exp_field(w))
}

fn within(x: u32, y: u32, d: u32) -> bool {
    verdict(x, y, d) == "accept"
}

/// What the tolerance says of the result d on the operands x and y, both in the range.
fn verdict(x: u32, y: u32, d: u32) -> &'static str {
    match (fixed(x), fixed(y), fixed(d)) {
        (Some(fx), Some(fy), Some(fd)) => {
            if 2 * (fd - fx).abs() <= ulp(fx + fy) + ulp(fd) {
                "accept"
            } else {
                "reject"
            }
        }
        _ => "off-grid",
    }
}

/// The mode --boundary: every line must have the verdict it states.
fn boundary(path: &str, text: &str) -> ! {
    let (mut rows, mut stated) = (0usize, 0usize);
    for (i, line) in text.lines().enumerate() {
        let n = i + 1;
        let fields: Vec<&str> = line.split_whitespace().collect();
        let words: Vec<u32> = fields.iter().skip(1).take(3).filter_map(|x| word(x)).collect();
        let ["f32_add_sub_tolerance", _, _, _, want] = fields[..] else {
            eprintln!("line {n}: expected 'f32_add_sub_tolerance x y d verdict': {line}");
            exit(2);
        };
        if words.len() != 3 || !["accept", "reject", "off-grid"].contains(&want) || !in_range(words[0]) || !in_range(words[1]) {
            eprintln!("line {n}: expected three words, the operands in the range, and a verdict: {line}");
            exit(2);
        }
        let got = verdict(words[0], words[1], words[2]);
        rows += 1;
        if got == want {
            stated += 1;
        } else {
            println!("line {n}: {line}: the verdict is {got}");
        }
    }
    if rows == 0 {
        eprintln!("no rows in {path}");
        exit(2);
    }
    println!("boundary: {rows} rows, {stated} as stated");
    if stated != rows {
        println!("FAILED");
        exit(1);
    }
    exit(0);
}

/// A word of 32 bits written as `0x` and eight hexadecimal digits.
fn word(x: &str) -> Option<u32> {
    let digits = x.strip_prefix("0x").filter(|d| d.len() == 8)?;
    u32::from_str_radix(digits, 16).ok()
}

fn evaluate(spec: usize, w: &[u32]) -> Outcome {
    match spec {
        0 | 1 => {
            let f = if spec == 0 { u32_saturating_add } else { u32_wrapping_add };
            let (source, follow_up) = (f(w[0], w[1]), f(w[1], w[0]));
            Outcome { pre: true, rel: source == follow_up, source, follow_up }
        }
        2 | 3 => {
            let f = if spec == 2 { u32_saturating_add } else { u32_wrapping_add };
            let (a, c, b) = (w[0], w[1], w[2]);
            let (source, follow_up) = (f(a, b), f(c, b));
            let pre = a <= c && (spec == 2 || u64::from(c) + u64::from(b) < 1 << 32);
            Outcome { pre, rel: source <= follow_up, source, follow_up }
        }
        4 => {
            let source = u32_to_i32_saturating(w[0]);
            let follow_up = i32_to_u32_saturating(source);
            Outcome { pre: w[0] < 1 << 31, rel: follow_up == w[0], source, follow_up }
        }
        5 => {
            let (source, follow_up) = (add_bits(w[0], w[1]), add_bits(w[1], w[0]));
            let rel = source == follow_up || (is_nan(source) && is_nan(follow_up));
            Outcome { pre: true, rel, source, follow_up }
        }
        _ => {
            let (x, y) = (w[0], w[1]);
            let source = add_bits(x, y);
            let follow_up = sub_bits(source, y);
            let (pre, rel) = if spec == 6 {
                (in_range(x) && in_range(y), within(x, y, follow_up))
            } else {
                (exp_field(x) != 255 && exp_field(y) != 255, follow_up == x)
            };
            Outcome { pre, rel, source, follow_up }
        }
    }
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let (mode, path) = match args.iter().map(String::as_str).collect::<Vec<_>>()[..] {
        [path] if !path.starts_with("--") => ("rows", path.to_string()),
        ["--counterexamples", path] => ("counterexamples", path.to_string()),
        ["--outputs", path] => ("outputs", path.to_string()),
        ["--boundary", path] => ("boundary", path.to_string()),
        _ => {
            eprintln!("usage: relations_cpu [--counterexamples | --outputs | --boundary] ROWS");
            exit(2);
        }
    };
    let text = std::fs::read_to_string(&path).unwrap_or_else(|e| {
        eprintln!("cannot read {path}: {e}");
        exit(2);
    });

    if mode == "boundary" {
        boundary(&path, &text);
    }

    // (rows, exercised, violations) for each specification.
    let mut per_spec = [(0usize, 0usize, 0usize); 8];
    let (mut rows, mut exercised, mut outside, mut violations) = (0usize, 0usize, 0usize, 0usize);
    for (i, line) in text.lines().enumerate() {
        let n = i + 1;
        let mut fields = line.split_whitespace();
        let name = fields.next().unwrap_or("");
        let words: Vec<u32> = fields
            .map(|x| {
                word(x).unwrap_or_else(|| {
                    eprintln!("line {n}: not a word of 32 bits: {x}");
                    exit(2);
                })
            })
            .collect();
        let Some(spec) = SPECS.iter().position(|s| s.0 == name && s.1 == words.len()) else {
            eprintln!("line {n}: unknown specification or number of words: {line}");
            exit(2);
        };
        let o = evaluate(spec, &words);
        rows += 1;
        per_spec[spec].0 += 1;
        match mode {
            "outputs" => println!("{line} -> 0x{:08X} 0x{:08X}", o.source, o.follow_up),
            "counterexamples" => {
                if o.rel {
                    println!("line {n}: {line}: the relation holds");
                } else {
                    violations += 1;
                }
            }
            _ if !o.pre => {
                outside += 1;
                println!("line {n}: {line}: the precondition does not hold");
            }
            _ => {
                exercised += 1;
                per_spec[spec].1 += 1;
                if !o.rel {
                    violations += 1;
                    per_spec[spec].2 += 1;
                    println!(
                        "line {n}: {line}: the relation is violated (source output 0x{:08X}, follow-up output 0x{:08X})",
                        o.source, o.follow_up
                    );
                }
            }
        }
    }
    if rows == 0 {
        eprintln!("no rows in {path}");
        exit(2);
    }
    match mode {
        "outputs" => {}
        "counterexamples" => {
            println!("counterexamples: {rows} rows, {violations} violate the relation");
            if violations != rows {
                println!("FAILED");
                exit(1);
            }
        }
        _ => {
            let mut unexercised = 0;
            for ((name, _, required), (r, e, v)) in SPECS.iter().zip(&per_spec) {
                if *required || *r != 0 {
                    println!("specification {name}: {r} rows, {e} exercised, {v} violations");
                }
                if *required && *e == 0 {
                    println!("specification {name}: no test case exercised");
                    unexercised += 1;
                }
            }
            let required = SPECS.iter().filter(|s| s.2).count();
            println!(
                "relations: {rows} rows, {exercised} exercised, {outside} outside a precondition, {violations} violations; {} of {required} specifications exercised",
                required - unexercised
            );
            if violations != 0 || outside != 0 || unexercised != 0 {
                println!("FAILED");
                exit(1);
            }
            println!("every relation held on every row");
        }
    }
}
