// Tests the emitted Rust of experiments/refined-values on the CPU (crate `refined_values`,
// built from the emitted out/refined_values.rs).
//
// Usage: vectors_cpu VECTORS_FILE
//
// 1. Against the vectors of `lake exe generate vectors`: every line `name a b m = value ok`
//    (decimal u32 words) must hold for the compiled function of that name, index_checked,
//    index_boundary or index_erased. The vectors and the mismatches are counted for each
//    function (`function NAME: N vectors, K mismatches`), so that check.sh can require that a
//    mutant of one function fails on the vectors of that function and of no other.
// 2. Against a reference written here with u64 arithmetic, on 2^20 pseudo-random triples
//    (a, b, m) from a splitmix64 sequence, three outputs for each triple, in three families in
//    turn: inside the contract (a, b < 65536, 1 <= m <= 65536); three uniform words; and near
//    the bounds (a and b each one of 65534, ..., 65537, and m one of 0, 1, 2, 65534, 65535,
//    65536, 65537 and 2^32 - 1). The reference of index_checked and index_boundary is
//    [(a * b + a) mod m, 1] in u64 under the contract and [0, 0] outside it; that of
//    index_erased is [((a * b + a) mod 2^32) mod max(m, 1), 1]. A test, not a proof.
//
// Exit code 0 if every comparison held, 1 otherwise, 2 on a usage or input error.
use std::process::exit;

use refined_values::*;

const REFERENCE_COUNT: u64 = 1 << 20;

const NAMES: [&str; 3] = ["index_checked", "index_boundary", "index_erased"];

const SPECIALS: [u32; 8] = [0, 1, 2, 65534, 65535, 65536, 65537, u32::MAX];

fn call(k: usize, a: u32, b: u32, m: u32) -> [u32; 2] {
    match k {
        0 => index_checked(a, b, m),
        1 => index_boundary(a, b, m),
        _ => index_erased(a, b, m),
    }
}

fn ref_checked(a: u32, b: u32, m: u32) -> [u32; 2] {
    if a < 65536 && b < 65536 && (1..=65536).contains(&m) {
        let exact = u64::from(a) * u64::from(b) + u64::from(a);
        [(exact % u64::from(m)) as u32, 1]
    } else {
        [0, 0]
    }
}

fn ref_erased(a: u32, b: u32, m: u32) -> [u32; 2] {
    let wrapped = (u64::from(a) * u64::from(b) + u64::from(a)) % (1 << 32);
    [(wrapped % u64::from(m.max(1))) as u32, 1]
}

fn reference(k: usize, a: u32, b: u32, m: u32) -> [u32; 2] {
    if k == 2 {
        ref_erased(a, b, m)
    } else {
        ref_checked(a, b, m)
    }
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
            .map(|x| {
                x.parse().unwrap_or_else(|_| {
                    eprintln!("line {n}: not a u32: {x}");
                    exit(2);
                })
            })
            .collect()
    };

    // 1. Against the vectors. (vectors, mismatches) for each function of NAMES.
    let mut per_fn = [(0usize, 0usize); 3];
    let (mut count, mut bad) = (0usize, 0usize);
    for (i, line) in text.lines().enumerate() {
        let n = i + 1;
        let Some((head, tail)) = line.split_once(" = ") else {
            eprintln!("line {n}: expected 'name a b m = value ok'");
            exit(2);
        };
        let (name, rest) = head.split_once(' ').unwrap_or((head, ""));
        let (x, want) = (parse(n, rest), parse(n, tail));
        let (Some(k), 3, 2) = (NAMES.iter().position(|&f| f == name), x.len(), want.len()) else {
            eprintln!("line {n}: unknown function or arity: {line}");
            exit(2);
        };
        let got = call(k, x[0], x[1], x[2]);
        per_fn[k].0 += 1;
        if got[..] != want[..] {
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

    // 2. Against the u64 reference.
    let mut mismatched = 0u64;
    let mut s = 0x5245_4649_4e45_4421u64;
    for n in 0..REFERENCE_COUNT {
        let (r1, r2, r3) = (splitmix64(&mut s), splitmix64(&mut s), splitmix64(&mut s));
        let (a, b, m) = match n % 3 {
            0 => ((r1 % 65536) as u32, (r2 % 65536) as u32, (r3 % 65536) as u32 + 1),
            1 => (r1 as u32, r2 as u32, r3 as u32),
            _ => (65534 + (r1 % 4) as u32, 65534 + (r2 % 4) as u32, SPECIALS[(r3 % 8) as usize]),
        };
        let mut differs = false;
        for (k, name) in NAMES.iter().enumerate() {
            let (got, want) = (call(k, a, b, m), reference(k, a, b, m));
            if got != want {
                if mismatched < 5 {
                    println!("{name}({a}, {b}, {m}): {got:?}, reference {want:?}");
                }
                differs = true;
            }
        }
        mismatched += u64::from(differs);
    }
    println!("reference comparison: {REFERENCE_COUNT} argument triples, {mismatched} mismatched");

    if bad != 0 || mismatched != 0 {
        println!("FAILED");
        exit(1);
    }
    println!("all vectors matched, and every result equalled the u64 reference");
}
