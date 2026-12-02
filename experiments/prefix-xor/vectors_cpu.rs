// Checks the generated prefix_xor and prefix_xor_u64 (crate `prefix_xor`, built from the
// emitted out/prefix_xor.rs) against the test vectors computed from the Lean reference
// (`lake exe generate vectors`: lines "q_hi q_lo s m_hi m_lo c m32 c32", decimal), against
// `native`, a native implementation that walks the bits one at a time, on 2^24 pseudo-random
// inputs, and, chained over 8 words through the outgoing state, against `native` over the 256
// bits of each of 2^16 pseudo-random blocks.
//
// Usage: vectors_cpu VECTORS_FILE. Exit code 0 if every check passed, 1 if one failed,
// 2 on a usage or input error.
use std::process::exit;

use prefix_xor::{prefix_xor, prefix_xor_u64};

const NATIVE_COUNT: u64 = 1 << 24;
const BLOCK_COUNT: u64 = 1 << 16;
const BLOCK_WORDS: usize = 8;

/// The prefix XOR of the bits of the words `q` (bit 0 of `q[0]` first), from the state
/// `s != 0`: the state flips at each set bit, and bit i of the mask is the state after
/// bit i. Returns the mask and the outgoing state.
fn native(q: &[u32], s: u32) -> (Vec<u32>, u32) {
    let mut state = (s != 0) as u32;
    let mut mask = vec![0u32; q.len()];
    for (k, &w) in q.iter().enumerate() {
        for i in 0..32 {
            state ^= (w >> i) & 1;
            mask[k] |= state << i;
        }
    }
    (mask, state)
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
    let mut count = 0usize;
    for (n, line) in text.lines().enumerate() {
        let f: Vec<u32> = line
            .split(' ')
            .map(|x| x.parse().unwrap_or_else(|_| {
                eprintln!("line {}: not a u32: {x}", n + 1);
                exit(2);
            }))
            .collect();
        if f.len() != 8 {
            eprintln!("line {}: expected 8 fields", n + 1);
            exit(2);
        }
        let got64 = prefix_xor_u64(f[0], f[1], f[2]);
        let got32 = prefix_xor(f[1], f[2]);
        if got64 != [f[3], f[4], f[5]] || got32 != [f[6], f[7]] {
            println!("line {}: {:?}: {got64:?} {got32:?}, reference {:?}", n + 1, &f[..3], &f[3..]);
            exit(1);
        }
        count += 1;
    }
    if count == 0 {
        eprintln!("no vectors in {}", args[1]);
        exit(2);
    }
    println!("reference vectors matched by prefix_xor and prefix_xor_u64: {count}");

    // Half of the masks are random words; the other half have about 1 bit in 8 set (the and of
    // three random words), to give long regions.
    let mut mismatched = 0u64;
    let mut seed = 0x5058_4f52u64;
    for _ in 0..NATIVE_COUNT {
        let a = splitmix64(&mut seed);
        let q = if a & 1 == 0 { a } else { a & splitmix64(&mut seed) & splitmix64(&mut seed) };
        let s = (splitmix64(&mut seed) >> 40) as u32 & 0x8000_0001;
        let (q_hi, q_lo) = ((q >> 32) as u32, q as u32);
        let (m64, c64) = native(&[q_lo, q_hi], s);
        let (m32, c32) = native(&[q_lo], s);
        if prefix_xor_u64(q_hi, q_lo, s) != [m64[1], m64[0], c64] || prefix_xor(q_lo, s) != [m32[0], c32] {
            if mismatched < 5 {
                println!("input {q:#018x} {s:#x}: generated {:?} {:?}", prefix_xor_u64(q_hi, q_lo, s), prefix_xor(q_lo, s));
            }
            mismatched += 1;
        }
    }
    println!("native comparison: {NATIVE_COUNT} inputs, {mismatched} mismatched");

    let mut block_mismatched = 0u64;
    for _ in 0..BLOCK_COUNT {
        let q: Vec<u32> = (0..BLOCK_WORDS).map(|_| (splitmix64(&mut seed) & splitmix64(&mut seed)) as u32).collect();
        let s = (splitmix64(&mut seed) & 1) as u32;
        let (want, want_c) = native(&q, s);
        let mut state = s;
        let mut got = Vec::with_capacity(BLOCK_WORDS);
        for &w in &q {
            let [m, c] = prefix_xor(w, state);
            got.push(m);
            state = c;
        }
        if got != want || state != want_c {
            block_mismatched += 1;
        }
    }
    println!("chained over {BLOCK_WORDS} words: {BLOCK_COUNT} blocks, {block_mismatched} mismatched");
    if mismatched != 0 || block_mismatched != 0 {
        exit(1);
    }
}
