// Tests the emitted Rust of experiments/exact-rational on the CPU (crate `exact_rational`,
// built from the emitted out/exact_rational.rs).
//
// Usage: vectors_cpu VECTORS_FILE
//
// 1. Against the vectors of `lake exe generate vectors`: every line
//    `add4 a0 a1 a2 a3 b0 b1 b2 b3 = r0 r1 r2 r3 carry` and `mul2 a0 a1 b0 b1 = r0 r1 r2 r3`
//    (decimal u32 words) must hold for the compiled functions add4 and mul2, which return
//    arrays of words. The vectors and the mismatches are counted for each function
//    (`function NAME: N vectors, K mismatches`), so that check.sh can require that a mutant of
//    one function fails on the vectors of that function and of no other.
// 2. Against a reference written here with u128 arithmetic (u128::overflowing_add for add4,
//    the product of two u64 in u128 for mul2), on 2^20 pseudo-random argument lists for add4
//    and for mul2 each, from a splitmix64 sequence, one output for each word, in two families
//    in turn: every word uniform; and every word, by three bits of the output, 0, 2^32 - 1, 1
//    or 2^32 - 2 (one case in eight each) or uniform. A test, not a proof.
//
// Exit code 0 if every comparison held, 1 otherwise, 2 on a usage or input error.
use std::process::exit;

use exact_rational::*;

const REFERENCE_COUNT: u64 = 1 << 20;

const NAMES: [&str; 2] = ["add4", "mul2"];

fn call_add4(x: &[u32]) -> Vec<u32> {
    add4(x[0], x[1], x[2], x[3], x[4], x[5], x[6], x[7]).to_vec()
}

fn call_mul2(x: &[u32]) -> Vec<u32> {
    mul2(x[0], x[1], x[2], x[3]).to_vec()
}

/// The number of limbs, least significant first.
fn number(limbs: &[u32]) -> u128 {
    limbs.iter().rev().fold(0, |n, &limb| (n << 32) | u128::from(limb))
}

/// The four limbs of a number.
fn limbs(n: u128) -> [u32; 4] {
    [n as u32, (n >> 32) as u32, (n >> 64) as u32, (n >> 96) as u32]
}

fn ref_add4(x: &[u32]) -> Vec<u32> {
    let (sum, overflow) = number(&x[..4]).overflowing_add(number(&x[4..]));
    let mut out = limbs(sum).to_vec();
    out.push(u32::from(overflow));
    out
}

fn ref_mul2(x: &[u32]) -> Vec<u32> {
    limbs(number(&x[..2]) * number(&x[2..])).to_vec()
}

/// SplitMix64, to spread the inputs.
fn splitmix64(s: &mut u64) -> u64 {
    *s = s.wrapping_add(0x9e37_79b9_7f4a_7c15);
    let mut z = *s;
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}

/// A word from one output: uniform, or (special) often one of 0, 2^32 - 1, 1 and 2^32 - 2.
fn word(r: u64, special: bool) -> u32 {
    match (special, (r >> 32) % 8) {
        (true, 0) => 0,
        (true, 1) => u32::MAX,
        (true, 2) => 1,
        (true, 3) => u32::MAX - 1,
        _ => r as u32,
    }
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
            .map(|x| {
                x.parse().unwrap_or_else(|_| {
                    eprintln!("line {n}: not a u32: {x}");
                    exit(2);
                })
            })
            .collect()
    };

    // 1. Against the vectors. (vectors, mismatches) for each function of NAMES.
    let mut per_fn = [(0usize, 0usize); 2];
    let (mut count, mut bad) = (0usize, 0usize);
    for (i, line) in text.lines().enumerate() {
        let n = i + 1;
        let Some((head, tail)) = line.split_once(" = ") else {
            eprintln!("line {n}: expected 'name args = results'");
            exit(2);
        };
        let (name, rest) = head.split_once(' ').unwrap_or((head, ""));
        let (x, want) = (parse(n, rest), parse(n, tail));
        let (k, got) = match (name, x.len()) {
            ("add4", 8) => (0, call_add4(&x)),
            ("mul2", 4) => (1, call_mul2(&x)),
            _ => {
                eprintln!("line {n}: unknown function or arity: {head}");
                exit(2);
            }
        };
        if want.len() != got.len() {
            eprintln!("line {n}: expected {} result words", got.len());
            exit(2);
        }
        per_fn[k].0 += 1;
        if got != want {
            per_fn[k].1 += 1;
            if bad < 5 {
                println!("line {n}: {name}{x:?}: {got:?}, vector {want:?}");
            }
            bad += 1;
        }
        count += 1;
    }
    if count == 0 {
        eprintln!("no vectors in {}", args[1]);
        exit(2);
    }
    for (name, (vectors, mismatches)) in NAMES.iter().zip(&per_fn) {
        println!("function {name}: {vectors} vectors, {mismatches} mismatches");
    }
    println!("vectors: {count} lines, {bad} mismatches");

    // 2. Against the u128 reference.
    let mut mismatched = 0u64;
    let mut s = 0x4558_4143_5452_4546u64;
    for n in 0..REFERENCE_COUNT {
        let special = n % 2 == 1;
        let x: Vec<u32> = (0..8).map(|_| word(splitmix64(&mut s), special)).collect();
        let y: Vec<u32> = (0..4).map(|_| word(splitmix64(&mut s), special)).collect();
        for (name, got, want, input) in
            [("add4", call_add4(&x), ref_add4(&x), &x), ("mul2", call_mul2(&y), ref_mul2(&y), &y)]
        {
            if got != want {
                if mismatched < 5 {
                    println!("{name}{input:?}: {got:?}, reference {want:?}");
                }
                mismatched += 1;
            }
        }
    }
    println!(
        "reference comparison: {REFERENCE_COUNT} argument lists for add4 and for mul2 each, {mismatched} mismatched"
    );

    if bad != 0 || mismatched != 0 {
        println!("FAILED");
        exit(1);
    }
    println!("all vectors matched, and every result equalled the u128 reference");
}
