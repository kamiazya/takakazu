// Tests the emitted Rust of experiments/log-domain on the CPU (crate `log_domain`, built from
// the emitted out/log_domain.rs).
//
// Usage: vectors_cpu VECTORS_FILE
//
// 1. Against the vectors of `lake exe generate vectors`: every line `lns_mul A B = R` and
//    `lns_div A B = R` (decimal u32 words) must hold for the compiled function of that name.
//    The other lines (add, prod, sum, encode: the model, for which no code is emitted) are
//    counted and skipped. The vectors and the mismatches are counted for each function
//    (`function NAME: N vectors, K mismatches`), so that check.sh can require that a mutant of
//    one function fails on the vectors of that function and of no other.
// 2. Against a reference written here on i64 exponents, on 2^20 pseudo-random pairs of words
//    from a splitmix64 sequence, both functions on each pair, in three families in turn: two
//    values of the whole range (zero one time in sixteen); two non-zero values whose exponents
//    are within 3 of the ends of the range or of zero; and one operand exceptional, the other
//    any encoding. A test, not a proof.
//
// Exit code 0 if every comparison held, 1 otherwise, 2 on a usage or input error.
use std::process::exit;

use log_domain::*;

const REFERENCE_COUNT: u64 = 1 << 20;

const NAMES: [&str; 2] = ["lns_mul", "lns_div"];
const SKIPPED: [&str; 4] = ["add", "prod", "sum", "encode"];

const E_MAX: i64 = 32767;
const OVERFLOW: u32 = 0x8000_0000;
const UNDERFLOW: u32 = 0x8000_0001;
const DIV_BY_ZERO: u32 = 0x8000_0002;

fn call(k: usize, a: u32, b: u32) -> u32 {
    if k == 0 {
        lns_mul(a, b)
    } else {
        lns_div(a, b)
    }
}

/// The word of the non-zero value of sign `neg` and exponent `e`.
fn word(neg: bool, e: i64) -> u32 {
    (if neg { 65536 } else { 0 }) + (e + 32768) as u32
}

/// The sign and the exponent of the word of a non-zero value.
fn fields(w: u32) -> (bool, i64) {
    (w >> 16 == 1, i64::from(w & 0xFFFF) - 32768)
}

fn fit(neg: bool, e: i64) -> u32 {
    if e > E_MAX {
        OVERFLOW
    } else if e < -E_MAX {
        UNDERFLOW
    } else {
        word(neg, e)
    }
}

/// The reference, on two words that are encodings.
fn reference(k: usize, a: u32, b: u32) -> u32 {
    if a >= OVERFLOW {
        return a;
    }
    if b >= OVERFLOW {
        return b;
    }
    if k == 1 && b == 0 {
        return DIV_BY_ZERO;
    }
    if a == 0 || b == 0 {
        return 0;
    }
    let ((sa, ea), (sb, eb)) = (fields(a), fields(b));
    fit(sa != sb, if k == 0 { ea + eb } else { ea - eb })
}

/// SplitMix64, to spread the inputs.
fn splitmix64(s: &mut u64) -> u64 {
    *s = s.wrapping_add(0x9e37_79b9_7f4a_7c15);
    let mut z = *s;
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}

/// A value of the whole range, zero one time in sixteen.
fn wide(r: u64) -> u32 {
    if r % 16 == 0 {
        0
    } else {
        word((r >> 4) & 1 == 1, ((r >> 8) % 65535) as i64 - E_MAX)
    }
}

/// A non-zero value with an exponent within 3 of an end of the range or of zero.
fn edge(r: u64) -> u32 {
    let centre = [-E_MAX + 3, 0, E_MAX - 3][(r % 3) as usize];
    word((r >> 4) & 1 == 1, centre + ((r >> 8) % 7) as i64 - 3)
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

    // 1. Against the vectors. (vectors, mismatches) for each function of NAMES.
    let mut per_fn = [(0usize, 0usize); 2];
    let (mut count, mut bad, mut skipped) = (0usize, 0usize, 0usize);
    for (i, line) in text.lines().enumerate() {
        let n = i + 1;
        let Some((head, tail)) = line.split_once(" = ") else {
            eprintln!("line {n}: expected 'name words = word'");
            exit(2);
        };
        let (name, rest) = head.split_once(' ').unwrap_or((head, ""));
        if SKIPPED.contains(&name) {
            skipped += 1;
            continue;
        }
        let parse = |s: &str| -> u32 {
            s.parse().unwrap_or_else(|_| {
                eprintln!("line {n}: not a u32: {s}");
                exit(2);
            })
        };
        let x: Vec<u32> = rest.split_whitespace().map(parse).collect();
        let want = parse(tail);
        let (Some(k), 2) = (NAMES.iter().position(|&f| f == name), x.len()) else {
            eprintln!("line {n}: unknown function or arity: {line}");
            exit(2);
        };
        let got = call(k, x[0], x[1]);
        per_fn[k].0 += 1;
        if got != want {
            per_fn[k].1 += 1;
            if bad < 5 {
                println!("line {n}: {name}({}, {}): {got}, vector {want}", x[0], x[1]);
            }
            bad += 1;
        }
        count += 1;
    }
    if count == 0 {
        eprintln!("no vectors of lns_mul or lns_div in {}", args[1]);
        exit(2);
    }
    for (name, (vectors, mismatches)) in NAMES.iter().zip(&per_fn) {
        println!("function {name}: {vectors} vectors, {mismatches} mismatches");
    }
    println!("vectors: {count} lines, {bad} mismatches ({skipped} lines of the model skipped)");

    // 2. Against the reference.
    let mut mismatched = 0u64;
    let mut s = 0x4c4f_4744_4f4d_4149u64;
    for n in 0..REFERENCE_COUNT {
        let (r1, r2) = (splitmix64(&mut s), splitmix64(&mut s));
        let (a, b) = match n % 3 {
            0 => (wide(r1), wide(r2)),
            1 => (edge(r1), edge(r2)),
            _ => {
                let exceptional = OVERFLOW + (r1 % 3) as u32;
                let other = if (r1 >> 8) % 4 == 0 { OVERFLOW + ((r1 >> 16) % 3) as u32 } else { wide(r2) };
                if (r1 >> 32) % 2 == 0 {
                    (exceptional, other)
                } else {
                    (other, exceptional)
                }
            }
        };
        let mut differs = false;
        for (k, name) in NAMES.iter().enumerate() {
            let (got, want) = (call(k, a, b), reference(k, a, b));
            if got != want {
                if mismatched < 5 {
                    println!("{name}({a}, {b}): {got}, reference {want}");
                }
                differs = true;
            }
        }
        if differs {
            mismatched += 1;
        }
    }
    println!(
        "reference comparison: {REFERENCE_COUNT} pairs of words, lns_mul and lns_div on each, {mismatched} mismatched"
    );

    if bad != 0 || mismatched != 0 {
        exit(1);
    }
}
