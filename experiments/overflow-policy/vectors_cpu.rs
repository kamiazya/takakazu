// Checks the generated functions (crate `overflow_policy`, built from the emitted
// out/overflow_policy.rs) against the test vectors of `lake exe generate vectors` (lines
// "name args... = results...", decimal), and against the operations of the Rust standard
// library on 2^24 pseudo-random argument pairs from a splitmix64 sequence (one pair in four with
// the first word shifted right by its own low bits, so that small values occur): u32 and i32
// wrapping_add, saturating_add and checked_add, the sums in u64 and i64, i32::try_from and
// u32::try_from, the saturating casts, and u8::saturating_add. Checked results are decoded from
// [value, ok] to an Option, and fail unless they are [v, 1] or [0, 0]; widening ones from
// [lo, hi] to a u64 or an i64.
//
// Usage: vectors_cpu VECTORS_FILE. Exit code 0 if every check passed, 1 if one failed,
// 2 on a usage or input error.
use std::process::exit;

use overflow_policy::*;

const NATIVE_COUNT: u64 = 1 << 24;

fn call(name: &str, a: &[u32]) -> Option<Vec<u32>> {
    let r = match (name, a) {
        ("u32_wrapping_add", &[x, y]) => vec![u32_wrapping_add(x, y)],
        ("u32_saturating_add", &[x, y]) => vec![u32_saturating_add(x, y)],
        ("i32_saturating_add", &[x, y]) => vec![i32_saturating_add(x, y)],
        ("u32_to_i32_saturating", &[x]) => vec![u32_to_i32_saturating(x)],
        ("i32_to_u32_saturating", &[x]) => vec![i32_to_u32_saturating(x)],
        ("byte_saturating_add", &[x, y]) => vec![byte_saturating_add(x, y)],
        ("byte_saturating_add_full", &[x, y]) => vec![byte_saturating_add_full(x, y)],
        ("u32_checked_add", &[x, y]) => u32_checked_add(x, y).to_vec(),
        ("u32_widening_add", &[x, y]) => u32_widening_add(x, y).to_vec(),
        ("i32_checked_add", &[x, y]) => i32_checked_add(x, y).to_vec(),
        ("i32_widening_add", &[x, y]) => i32_widening_add(x, y).to_vec(),
        ("sign_cast_checked", &[x]) => sign_cast_checked(x).to_vec(),
        ("byte_checked_add", &[x, y]) => byte_checked_add(x, y).to_vec(),
        _ => return None,
    };
    Some(r)
}

/// `[value, ok]` as an Option; `Err` for any other pair of words.
fn decode([v, ok]: [u32; 2]) -> Result<Option<u32>, ()> {
    match ok {
        1 => Ok(Some(v)),
        0 if v == 0 => Ok(None),
        _ => Err(()),
    }
}

fn wide_u([lo, hi]: [u32; 2]) -> u64 {
    (u64::from(hi) << 32) | u64::from(lo)
}

fn wide_i(w: [u32; 2]) -> i64 {
    wide_u(w) as i64
}

/// The names of the functions whose results differ from the standard library on `(a, b)`.
fn std_mismatches(a: u32, b: u32) -> Vec<&'static str> {
    let (sa, sb) = (a as i32, b as i32);
    let (ba, bb) = (a as u8, b as u8);
    let mut bad = Vec::new();
    let mut check = |name: &'static str, ok: bool| {
        if !ok {
            bad.push(name);
        }
    };
    check("u32_wrapping_add", u32_wrapping_add(a, b) == a.wrapping_add(b));
    check("u32_wrapping_add (i32)", u32_wrapping_add(a, b) as i32 == sa.wrapping_add(sb));
    check("u32_saturating_add", u32_saturating_add(a, b) == a.saturating_add(b));
    check("u32_checked_add", decode(u32_checked_add(a, b)) == Ok(a.checked_add(b)));
    check("u32_widening_add", wide_u(u32_widening_add(a, b)) == u64::from(a) + u64::from(b));
    check("i32_saturating_add", i32_saturating_add(a, b) as i32 == sa.saturating_add(sb));
    check(
        "i32_checked_add",
        decode(i32_checked_add(a, b)) == Ok(sa.checked_add(sb).map(|v| v as u32)),
    );
    check("i32_widening_add", wide_i(i32_widening_add(a, b)) == i64::from(sa) + i64::from(sb));
    check(
        "u32_to_i32_saturating",
        u32_to_i32_saturating(a) as i32 == i32::try_from(a).unwrap_or(i32::MAX),
    );
    check("i32_to_u32_saturating", i32_to_u32_saturating(a) == u32::try_from(sa).unwrap_or(0));
    check(
        "sign_cast_checked (u32 to i32)",
        decode(sign_cast_checked(a)) == Ok(i32::try_from(a).ok().map(|v| v as u32)),
    );
    check("sign_cast_checked (i32 to u32)", decode(sign_cast_checked(a)) == Ok(u32::try_from(sa).ok()));
    check(
        "byte_checked_add",
        decode(byte_checked_add(a, b)) == Ok(u32::from(ba).checked_add(u32::from(bb))),
    );
    check("byte_saturating_add", byte_saturating_add(a, b) == u32::from(ba.saturating_add(bb)));
    check("byte_saturating_add_full", byte_saturating_add_full(a, b) == u32::from(ba.saturating_add(bb)));
    bad
}

/// SplitMix64, to spread the inputs.
fn splitmix64(s: &mut u64) -> u64 {
    *s = s.wrapping_add(0x9e37_79b9_7f4a_7c15);
    let mut z = *s;
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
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
    let parse = |n: usize, s: &str| -> Vec<u32> {
        s.split_whitespace()
            .map(|x| x.parse().unwrap_or_else(|_| {
                eprintln!("line {n}: not a u32: {x}");
                exit(2);
            }))
            .collect()
    };
    let mut count = 0usize;
    for (i, line) in text.lines().enumerate() {
        let n = i + 1;
        let Some((head, tail)) = line.split_once(" = ") else {
            eprintln!("line {n}: expected 'name args = results'");
            exit(2);
        };
        let (name, rest) = head.split_once(' ').unwrap_or((head, ""));
        let (a, want) = (parse(n, rest), parse(n, tail));
        let Some(got) = call(name, &a) else {
            eprintln!("line {n}: unknown function or arity: {head}");
            exit(2);
        };
        if got != want {
            println!("line {n}: {name}{a:?}: {got:?}, vector {want:?}");
            exit(1);
        }
        count += 1;
    }
    if count == 0 {
        eprintln!("no vectors in {}", args[1]);
        exit(2);
    }
    println!("reference vectors matched by the generated functions: {count}");

    let mut mismatched = 0u64;
    let mut s = 0x4f56_4552_464c_4f57u64;
    for _ in 0..NATIVE_COUNT {
        let r = splitmix64(&mut s);
        let (mut a, b) = (r as u32, (r >> 32) as u32);
        if b % 4 == 0 {
            a >>= (b >> 2) % 32;
        }
        let bad = std_mismatches(a, b);
        if !bad.is_empty() {
            if mismatched < 5 {
                println!("arguments ({a}, {b}): differ from the standard library: {bad:?}");
            }
            mismatched += 1;
        }
    }
    println!("standard library comparison: {NATIVE_COUNT} argument pairs, {mismatched} mismatched");
    if mismatched != 0 {
        exit(1);
    }
}
