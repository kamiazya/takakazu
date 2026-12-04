// Checks the generated functions (crate `decimal`, built from the emitted out/decimal.rs)
// against the test vectors of `lake exe generate vectors` (lines "name args... = value ok",
// decimal u32 words), and against a reference written here with wider integers on 2^24
// pseudo-random argument pairs from a splitmix64 sequence, in four families in turn: both
// words uniform; a magnitude below 2^la and one below 2^lb, with la from 0 to 31 and
// lb = min(31, t - la) for t from 35 to 39 (la + lb = t, around the overflow bound of the
// product, except where the cap applies, la < t - 31, where lb = 31); an odd magnitude times
// +-50 (a tie of the product); magnitudes below 2^16.
// The reference: i32::checked_add; the i128 product divided by 100 with div_euclid and
// rem_euclid and rounded to nearest, ties to even, then i32::try_from; the same rounding of
// x / 100; i32::checked_mul by 100. Results are decoded from [value, ok] to an Option, and
// fail unless they are [v, 1] or [0, 0].
//
// Usage: vectors_cpu VECTORS_FILE. Exit code 0 if every check passed, 1 if one failed,
// 2 on a usage or input error.
use std::process::exit;

use decimal::*;

const NATIVE_COUNT: u64 = 1 << 24;

fn call(name: &str, a: &[u32]) -> Option<[u32; 2]> {
    Some(match (name, a) {
        ("dec2_add", &[x, y]) => dec2_add(x, y),
        ("dec2_mul", &[x, y]) => dec2_mul(x, y),
        ("dec4_to_dec2", &[x]) => dec4_to_dec2(x),
        ("dec2_to_dec4", &[x]) => dec2_to_dec4(x),
        _ => return None,
    })
}

/// `[value, ok]` as an Option; `Err` for any other pair of words.
fn decode([v, ok]: [u32; 2]) -> Result<Option<i32>, ()> {
    match ok {
        1 => Ok(Some(v as i32)),
        0 if v == 0 => Ok(None),
        _ => Err(()),
    }
}

/// `n / d` rounded to nearest, ties to even, and whether it was a tie.
fn div_half_even(n: i128, d: i128) -> (i128, bool) {
    let (q, r) = (n.div_euclid(d), n.rem_euclid(d));
    let tie = 2 * r == d;
    (if 2 * r > d || (tie && q.rem_euclid(2) == 1) { q + 1 } else { q }, tie)
}

fn ref_mul(a: i32, b: i32) -> (Option<i32>, bool) {
    let (q, tie) = div_half_even(i128::from(a) * i128::from(b), 100);
    (i32::try_from(q).ok(), tie)
}

fn ref_down(x: i32) -> Option<i32> {
    i32::try_from(div_half_even(i128::from(x), 100).0).ok()
}

/// The names of the functions whose results differ from the reference on `(a, b)`.
fn mismatches(a: i32, b: i32) -> Vec<&'static str> {
    let (ua, ub) = (a as u32, b as u32);
    let mut bad = Vec::new();
    let mut check = |name: &'static str, ok: bool| {
        if !ok {
            bad.push(name);
        }
    };
    check("dec2_add", decode(dec2_add(ua, ub)) == Ok(a.checked_add(b)));
    check("dec2_mul", decode(dec2_mul(ua, ub)) == Ok(ref_mul(a, b).0));
    check("dec4_to_dec2", decode(dec4_to_dec2(ua)) == Ok(ref_down(a)));
    check("dec2_to_dec4", decode(dec2_to_dec4(ua)) == Ok(a.checked_mul(100)));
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

/// `+-(bits mod 2^len)`, for `len <= 31`.
fn signed_of(bits: u64, len: u64, neg: bool) -> i32 {
    let m = (bits % (1u64 << len)) as i32;
    if neg { -m } else { m }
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
    let (mut count, mut bad) = (0usize, 0usize);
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
        if got.to_vec() != want {
            if bad < 5 {
                println!("line {n}: {name}{a:?}: {got:?}, vector {want:?}");
            }
            bad += 1;
        }
        count += 1;
    }
    if count == 0 {
        eprintln!("no vectors in {}", args[1]);
        exit(2);
    }
    println!("vectors: {count} lines, {bad} mismatches");

    let (mut mismatched, mut in_range, mut ties) = (0u64, 0u64, 0u64);
    let mut s = 0x4445_4349_4d41_4c32u64;
    for n in 0..NATIVE_COUNT {
        let (r1, r2) = (splitmix64(&mut s), splitmix64(&mut s));
        let sel = r1 >> 40;
        let (na, nb) = (sel & 1 == 1, sel & 2 == 2);
        let sel = sel >> 2;
        let (a, b) = match n % 4 {
            0 => (r1 as u32 as i32, r2 as u32 as i32),
            1 => {
                let la = sel % 32;
                (signed_of(r1, la, na), signed_of(r2, (35 + (sel / 32) % 5 - la).min(31), nb))
            }
            2 => (signed_of(2 * (r1 % (1u64 << (sel % 25))) + 1, 31, na), signed_of(50, 31, nb)),
            _ => (signed_of(r1, sel % 17, na), signed_of(r2, (sel / 32) % 17, nb)),
        };
        let (product, tie) = ref_mul(a, b);
        in_range += u64::from(product.is_some());
        ties += u64::from(tie);
        let names = mismatches(a, b);
        if !names.is_empty() {
            if mismatched < 5 {
                println!("arguments ({a}, {b}): differ from the reference: {names:?}");
            }
            mismatched += 1;
        }
    }
    println!(
        "reference comparison: {NATIVE_COUNT} argument pairs ({in_range} products in range, {ties} ties), {mismatched} mismatched"
    );
    if bad != 0 || mismatched != 0 {
        exit(1);
    }
}
