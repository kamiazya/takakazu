// Checks the generated splitmix64_next (crate `splitmix64`, built from the emitted
// out/splitmix64.rs) against the known values, against the test vectors computed from the Lean
// reference (`lake exe generate vectors`: lines "s_hi s_lo x_hi x_lo z_hi z_lo", decimal: the
// halves of a state, of the next state and of the output), and against `native_next`, a native
// u64 implementation written from next() of the reference C code
// (https://prng.di.unimi.it/splitmix.c), on two sets of 2^24 states: the states of a SplitMix64
// sequence from 0, and states whose lower half is within 2^23 of the threshold 0x80b583eb from
// which the lower sum of the increment wraps.
//
// Usage: vectors_cpu VECTORS_FILE. Exit code 0 if every check passed, 1 if one failed,
// 2 on a usage or input error.
use std::process::exit;

use splitmix64::splitmix64_next;

const NATIVE_COUNT: u64 = 1 << 24;

/// next() of the reference C code, on u64: the next state and the output.
fn native_next(x: u64) -> (u64, u64) {
    let x = x.wrapping_add(0x9e37_79b9_7f4a_7c15);
    let mut z = x;
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    (x, z ^ (z >> 31))
}

/// The generated function on a u64 state, with its four words joined into two u64 values.
fn generated_next(s: u64) -> (u64, u64) {
    let w = splitmix64_next((s >> 32) as u32, s as u32);
    (((w[0] as u64) << 32) | w[1] as u64, ((w[2] as u64) << 32) | w[3] as u64)
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() != 2 {
        eprintln!("usage: vectors_cpu VECTORS_FILE");
        exit(2);
    }
    let known: [(u64, &[u64]); 3] = [
        (1234567, &[6457827717110365317, 3203168211198807973, 9817491932198370423, 4593380528125082431, 16408922859458223821]),
        (0, &[0xe220a8397b1dcdaf, 0x6e789e6aa1b965f4, 0x06c45d188009454f]),
        (u64::MAX, &[0xe4d971771b652c20, 0xe99ff867dbf682c9]),
    ];
    for (seed, want) in known {
        let mut s = seed;
        for (k, &w) in want.iter().enumerate() {
            let (next, out) = generated_next(s);
            if out != w {
                println!("known value: call {} from {seed:#x}: {out:#x}, expected {w:#x}", k + 1);
                exit(1);
            }
            s = next;
        }
    }
    println!("known values: five outputs from 1234567, three from 0 and two from 2^64 - 1");

    let text = std::fs::read_to_string(&args[1]).unwrap_or_else(|e| {
        eprintln!("cannot read {}: {e}", args[1]);
        exit(2);
    });
    let mut count = 0usize;
    for (n, line) in text.lines().enumerate() {
        let fields: Vec<u32> = line
            .split(' ')
            .map(|f| f.parse().unwrap_or_else(|_| {
                eprintln!("line {}: not a u32: {f}", n + 1);
                exit(2);
            }))
            .collect();
        if fields.len() != 6 {
            eprintln!("line {}: expected 6 fields", n + 1);
            exit(2);
        }
        let got = splitmix64_next(fields[0], fields[1]);
        if got[..] != fields[2..] {
            println!("line {}: {:?}: {got:?}, reference {:?}", n + 1, &fields[..2], &fields[2..]);
            exit(1);
        }
        count += 1;
    }
    if count == 0 {
        eprintln!("no vectors in {}", args[1]);
        exit(2);
    }
    println!("reference vectors matched by splitmix64_next: {count}");

    let mut mismatched = 0u64;
    let mut sequence = 0u64;
    for k in 0..NATIVE_COUNT {
        let (next, out) = native_next(sequence);
        // A sequence state, and a state whose lower half is near the carry threshold.
        let near = (out & 0xffff_ffff_0000_0000) | (0x80b5_83eb_u64 - (1 << 23) + (k & ((1 << 24) - 1)));
        for s in [sequence, near] {
            if generated_next(s) != native_next(s) {
                if mismatched < 5 {
                    println!("state {s:#018x}: generated {:x?}, native {:x?}", generated_next(s), native_next(s));
                }
                mismatched += 1;
            }
        }
        sequence = next;
    }
    println!("native u64 comparison: {} states, {mismatched} mismatched", 2 * NATIVE_COUNT);
    if mismatched != 0 {
        exit(1);
    }
}
