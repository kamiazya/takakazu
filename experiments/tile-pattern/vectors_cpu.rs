// Checks the generated tile_pattern_word (crate `tile_pattern`, built from the emitted
// out/tile_pattern.rs) against the test vectors of `lake exe generate vectors` (lines "g0 g1 w
// channels width scale amp word result", decimal), and against `native_word`, a native
// implementation written from the description of the model (64-bit offsets, `saturating_add`
// and `saturating_sub` on bytes, `max(1)` for the divisors), on 2^24 pseudo-random inputs from
// a splitmix64 sequence: half of them with small image dimensions (channels 0 to 4, width 0 to
// 69, scale 0 to 4) and a word index below 4096, the other half with any words.
//
// Usage: vectors_cpu VECTORS_FILE. Exit code 0 if every check passed, 1 if one failed,
// 2 on a usage or input error.
use std::process::exit;

use tile_pattern::tile_pattern_word;

const NATIVE_COUNT: u64 = 1 << 24;

/// Bit `k` (0 to 63) of the 8x8 pattern: bit 31 - k of g0, or bit 63 - k of g1.
fn pattern_bit(g0: u32, g1: u32, k: u64) -> bool {
    let p = (u64::from(g0) << 32) | u64::from(g1);
    (p >> (63 - k)) & 1 == 1
}

fn native_word(g0: u32, g1: u32, w: u32, channels: u32, width: u32, scale: u32, amp: u32, word: u32) -> u32 {
    let (c, wd, s) = (u64::from(channels.max(1)), u64::from(width.max(1)), u64::from(scale.max(1)));
    let a = amp.to_le_bytes()[0];
    let mut bytes = word.to_le_bytes();
    for (j, v) in bytes.iter_mut().enumerate() {
        let b = (4 * u64::from(w) + j as u64) % (1 << 32);
        let pixel = b / c;
        let (x, y) = (pixel % wd, pixel / wd);
        let k = (x / s) % 8 + 8 * ((y / s) % 8);
        *v = if pattern_bit(g0, g1, k) { v.saturating_add(a) } else { v.saturating_sub(a) };
    }
    u32::from_le_bytes(bytes)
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
        if f.len() != 9 {
            eprintln!("line {}: expected 9 fields", n + 1);
            exit(2);
        }
        let got = tile_pattern_word(f[0], f[1], f[2], f[3], f[4], f[5], f[6], f[7]);
        if got != f[8] {
            println!("line {}: {:?}: {got:#010x}, vector {:#010x}", n + 1, &f[..8], f[8]);
            exit(1);
        }
        count += 1;
    }
    if count == 0 {
        eprintln!("no vectors in {}", args[1]);
        exit(2);
    }
    println!("reference vectors matched by tile_pattern_word: {count}");

    let mut mismatched = 0u64;
    let mut s = 0x5449_4c45_4350_5531u64;
    for i in 0..NATIVE_COUNT {
        let r0 = splitmix64(&mut s);
        let r1 = splitmix64(&mut s);
        let r2 = splitmix64(&mut s);
        let (g0, g1, amp, word) = (r0 as u32, (r0 >> 32) as u32, r1 as u32, (r1 >> 32) as u32);
        let (w, channels, width, scale) = if i % 2 == 0 {
            ((r2 as u32) % 4096, ((r2 >> 16) % 5) as u32, ((r2 >> 24) % 70) as u32, ((r2 >> 40) % 5) as u32)
        } else {
            let r3 = splitmix64(&mut s);
            (r2 as u32, (r2 >> 32) as u32, r3 as u32, (r3 >> 32) as u32)
        };
        let got = tile_pattern_word(g0, g1, w, channels, width, scale, amp, word);
        let want = native_word(g0, g1, w, channels, width, scale, amp, word);
        if got != want {
            if mismatched < 5 {
                println!("input {:?}: generated {got:#010x}, native {want:#010x}", [g0, g1, w, channels, width, scale, amp, word]);
            }
            mismatched += 1;
        }
    }
    println!("native comparison: {NATIVE_COUNT} inputs, {mismatched} mismatched");
    if mismatched != 0 {
        exit(1);
    }
}
