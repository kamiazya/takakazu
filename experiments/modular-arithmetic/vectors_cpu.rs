// Tests the emitted Rust of experiments/modular-arithmetic on the CPU.
//
// Usage: vectors_cpu VECTORS_FILE
//
// 1. Against the model: every line `NAME ARGS... RESULT` of `generate vectors` must hold for
//    the compiled function NAME. The vectors and the mismatches are counted for each function
//    (`function NAME: N vectors, K mismatches`), so that check.sh can require that a mutant of
//    one function fails on the vectors of that function and of no other.
// 2. Against a reference written here with u64 and u128 arithmetic and the % operator, on
//    pseudo-random inputs in the stated ranges of each function (SplitMix64): residues below
//    the modulus, any word for the second operand of mul_p, for the exponent of pow_m1 and for
//    the operands of crt_mul, and the
//    residues of a number below M1 * M2 for crt_reconstruct. A test, not a proof.
//
// Exit code 0 if every comparison held, 1 otherwise, 2 on a usage error.
use modular_arithmetic::*;
use std::process::exit;

const P: u64 = 4_294_967_291;
const M1: u64 = 65_521;
const M2: u64 = 65_519;

fn splitmix64(s: &mut u64) -> u64 {
    *s = s.wrapping_add(0x9e37_79b9_7f4a_7c15);
    let mut z = *s;
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}

/// a^e modulo m in u128, by the bits of e from the highest.
fn pow_ref(a: u64, e: u64, m: u64) -> u64 {
    let mut r: u128 = 1 % u128::from(m);
    for i in (0..64).rev() {
        r = r * r % u128::from(m);
        if (e >> i) & 1 == 1 {
            r = r * u128::from(a) % u128::from(m);
        }
    }
    r as u64
}

/// The compiled function `name` on `x`, or None for an unknown name or a wrong arity.
fn call(name: &str, x: &[u32]) -> Option<u32> {
    Some(match (name, x) {
        ("add_p", [a, b]) => add_p(*a, *b),
        ("sub_p", [a, b]) => sub_p(*a, *b),
        ("neg_p", [a]) => neg_p(*a),
        ("mul_p", [a, b]) => mul_p(*a, *b),
        ("mul_m1", [a, b]) => mul_m1(*a, *b),
        ("mul_m2", [a, b]) => mul_m2(*a, *b),
        ("pow_m1", [a, b]) => pow_m1(*a, *b),
        ("crt_reconstruct", [a, b]) => crt_reconstruct(*a, *b),
        ("crt_mul", [a, b]) => crt_mul(*a, *b),
        _ => return None,
    })
}

fn check(name: &str, got: u32, want: u64, mismatches: &mut usize) {
    if u64::from(got) != want {
        *mismatches += 1;
        if *mismatches <= 5 {
            println!("  reference mismatch: {name}: got {got}, expected {want}");
        }
    }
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

    // 1. Against the model.
    let (mut n, mut mismatches) = (0usize, 0usize);
    // (name, vectors, mismatches) for each function, in the order of the file.
    let mut per_fn: Vec<(String, usize, usize)> = Vec::new();
    for line in text.lines() {
        let f: Vec<&str> = line.split(' ').collect();
        let nums: Vec<u32> = f[1..]
            .iter()
            .map(|s| {
                s.parse().unwrap_or_else(|_| {
                    eprintln!("bad field {s:?} in line: {line}");
                    exit(2)
                })
            })
            .collect();
        let Some((want, x)) = nums.split_last() else {
            eprintln!("bad line: {line}");
            exit(2)
        };
        let Some(got) = call(f[0], x) else {
            eprintln!("unknown line: {line}");
            exit(2)
        };
        n += 1;
        if per_fn.last().map(|e| e.0.as_str()) != Some(f[0]) {
            per_fn.push((f[0].to_string(), 0, 0));
        }
        let entry = per_fn.last_mut().unwrap();
        entry.1 += 1;
        if got != *want {
            entry.2 += 1;
            mismatches += 1;
            if mismatches <= 5 {
                println!("  mismatch: {line}: got {got}");
            }
        }
    }
    for (name, count, bad) in &per_fn {
        println!("function {name}: {count} vectors, {bad} mismatches");
    }
    println!("vectors: {n} input vectors, {mismatches} mismatches");

    // 2. Against the 64-bit reference.
    let count = 1usize << 20;
    let mut s = 0x4d4f_4455_4c41_5221u64;
    let mut bad = 0usize;
    for _ in 0..count {
        let (a, b) = (splitmix64(&mut s) % P, splitmix64(&mut s) % P);
        let (a32, b32) = (a as u32, b as u32);
        check("add_p", add_p(a32, b32), (a + b) % P, &mut bad);
        check("sub_p", sub_p(a32, b32), (a + P - b) % P, &mut bad);
        check("neg_p", neg_p(a32), (P - a) % P, &mut bad);
        // every word as the second operand, also at or above P
        let w = splitmix64(&mut s) >> 32;
        check("mul_p", mul_p(a32, w as u32), (u128::from(a) * u128::from(w) % u128::from(P)) as u64, &mut bad);
        let (c, d) = (splitmix64(&mut s) % M1, splitmix64(&mut s) % M1);
        check("mul_m1", mul_m1(c as u32, d as u32), c * d % M1, &mut bad);
        let (c, d) = (splitmix64(&mut s) % M2, splitmix64(&mut s) % M2);
        check("mul_m2", mul_m2(c as u32, d as u32), c * d % M2, &mut bad);
        let (c, e) = (splitmix64(&mut s) % M1, splitmix64(&mut s) >> 32);
        check("pow_m1", pow_m1(c as u32, e as u32), pow_ref(c, e, M1), &mut bad);
        let x = splitmix64(&mut s) % (M1 * M2);
        check("crt_reconstruct", crt_reconstruct((x % M1) as u32, (x % M2) as u32), x, &mut bad);
        let (v, w) = (splitmix64(&mut s) >> 32, splitmix64(&mut s) >> 32);
        check("crt_mul", crt_mul(v as u32, w as u32), v * w % (M1 * M2), &mut bad);
    }
    println!("reference: {count} inputs for each of 9 functions, {bad} mismatches");

    if mismatches != 0 || bad != 0 {
        println!("FAILED");
        exit(1);
    }
    println!("all vectors matched, and every result equalled the 64-bit reference");
}
