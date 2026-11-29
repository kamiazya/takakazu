// Differential and property tests of a generated Rust API against the Lean oracle.
//
// Usage: oracle_cpu ORACLE_FILE
//
// The API under test is linked as the crate `xorshift32_api` (built from
// `generate rust-api` or from `generate mutant I`). For each `input expected` line of the
// oracle file (written by `generate oracle`, i.e. computed by IntegerPrng.step in Lean):
//   1. differential: xorshift32_step(input) == expected;
//   2. property: a nonzero input gives a nonzero output (the proven contract);
//   3. API: for a nonzero input, xorshift32_next(input) == xorshift32_step(input).
// It also checks that every required boundary input occurs in the file and that the
// line counts match the header. At the end it prints the file name, its SHA-256, the
// number of inputs and the seed, so a log shows which inputs were actually tested.
// Exit code 0 means every check passed; 1 means some check failed.
// No external crates.
use core::num::NonZeroU32;
use xorshift32_api as api;

fn sha256(data: &[u8]) -> [u8; 32] {
    const K: [u32; 64] = [
        0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4,
        0xab1c5ed5, 0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe,
        0x9bdc06a7, 0xc19bf174, 0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f,
        0x4a7484aa, 0x5cb0a9dc, 0x76f988da, 0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7,
        0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967, 0x27b70a85, 0x2e1b2138, 0x4d2c6dfc,
        0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85, 0xa2bfe8a1, 0xa81a664b,
        0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070, 0x19a4c116,
        0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
        0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7,
        0xc67178f2,
    ];
    let mut h: [u32; 8] = [
        0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab,
        0x5be0cd19,
    ];
    let mut msg = data.to_vec();
    let bit_len = (data.len() as u64).wrapping_mul(8);
    msg.push(0x80);
    while msg.len() % 64 != 56 {
        msg.push(0);
    }
    msg.extend_from_slice(&bit_len.to_be_bytes());
    for chunk in msg.chunks(64) {
        let mut w = [0u32; 64];
        for i in 0..16 {
            w[i] = u32::from_be_bytes([chunk[4 * i], chunk[4 * i + 1], chunk[4 * i + 2], chunk[4 * i + 3]]);
        }
        for i in 16..64 {
            let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
            let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16].wrapping_add(s0).wrapping_add(w[i - 7]).wrapping_add(s1);
        }
        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut hh] = h;
        for i in 0..64 {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ (!e & g);
            let t1 = hh.wrapping_add(s1).wrapping_add(ch).wrapping_add(K[i]).wrapping_add(w[i]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let t2 = s0.wrapping_add(maj);
            hh = g;
            g = f;
            f = e;
            e = d.wrapping_add(t1);
            d = c;
            c = b;
            b = a;
            a = t1.wrapping_add(t2);
        }
        for (x, y) in h.iter_mut().zip([a, b, c, d, e, f, g, hh]) {
            *x = x.wrapping_add(y);
        }
    }
    let mut out = [0u8; 32];
    for (i, x) in h.iter().enumerate() {
        out[4 * i..4 * i + 4].copy_from_slice(&x.to_be_bytes());
    }
    out
}

/// The boundary inputs the oracle must contain, computed here independently of Lean.
fn required_boundary() -> Vec<u32> {
    let mut v = vec![0, 1, 2, 0x7fff_ffff, 0x8000_0000, 0xffff_ffff];
    for k in 0..32 {
        v.push(1u32 << k);
        v.push((1u32 << k) - 1);
    }
    v.sort_unstable();
    v.dedup();
    v
}

fn header_value(line: &str, key: &str) -> Option<u64> {
    line.strip_prefix("# ")?.strip_prefix(key)?.strip_prefix(' ')?.trim().parse().ok()
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() != 2 {
        eprintln!("usage: oracle_cpu ORACLE_FILE");
        std::process::exit(2);
    }
    let path = &args[1];
    let bytes = std::fs::read(path).unwrap_or_else(|e| {
        eprintln!("cannot read {path}: {e}");
        std::process::exit(2)
    });
    let text = std::str::from_utf8(&bytes).expect("oracle file is not UTF-8");

    let (mut seed, mut n_boundary, mut n_random) = (None, None, None);
    let mut cases: Vec<(u32, u32)> = Vec::new();
    for (no, line) in text.lines().enumerate() {
        if line.starts_with('#') {
            seed = seed.or(header_value(line, "seed"));
            n_boundary = n_boundary.or(header_value(line, "boundary"));
            n_random = n_random.or(header_value(line, "random"));
            continue;
        }
        if line.trim().is_empty() {
            continue;
        }
        let mut it = line.split_whitespace();
        let parse = |s: Option<&str>| s.and_then(|s| u32::from_str_radix(s, 16).ok());
        match (parse(it.next()), parse(it.next()), it.next()) {
            (Some(x), Some(y), None) => cases.push((x, y)),
            _ => {
                eprintln!("{path}:{}: malformed line: {line}", no + 1);
                std::process::exit(2);
            }
        }
    }

    let mut failures = 0u64;
    let mut fail = |what: &str| {
        failures += 1;
        if failures <= 10 {
            eprintln!("FAIL {what}");
        }
    };

    // Reachability of the input set itself.
    let (Some(seed), Some(n_boundary), Some(n_random)) = (seed, n_boundary, n_random) else {
        eprintln!("oracle header lacks seed, boundary or random count");
        std::process::exit(2);
    };
    if cases.is_empty() || cases.len() as u64 != n_boundary + n_random {
        eprintln!("oracle has {} inputs, header says {} + {}", cases.len(), n_boundary, n_random);
        std::process::exit(2);
    }
    let mut seen: Vec<u32> = cases.iter().map(|c| c.0).collect();
    seen.sort_unstable();
    for b in required_boundary() {
        if seen.binary_search(&b).is_err() {
            eprintln!("required boundary input {b:08x} missing from the oracle");
            std::process::exit(2);
        }
    }

    let (mut diff_bad, mut nonzero_bad, mut next_bad, mut nonzero_inputs) = (0u64, 0u64, 0u64, 0u64);
    for &(x, expected) in &cases {
        let got = api::xorshift32_step(x);
        if got != expected {
            diff_bad += 1;
            fail(&format!("differential: step({x:08x}) = {got:08x}, oracle {expected:08x}"));
        }
        if x != 0 {
            nonzero_inputs += 1;
            if got == 0 {
                // Calling xorshift32_next here would break its unchecked NonZeroU32 promise.
                nonzero_bad += 1;
                fail(&format!("property: step({x:08x}) = 0 for a nonzero input"));
                continue;
            }
            let next = api::xorshift32_next(NonZeroU32::new(x).unwrap()).get();
            if next != got {
                next_bad += 1;
                fail(&format!("api: next({x:08x}) = {next:08x}, step = {got:08x}"));
            }
        }
    }

    let digest: String = sha256(&bytes).iter().map(|b| format!("{b:02x}")).collect();
    println!("oracle file: {path}");
    println!("oracle sha256: {digest}");
    println!("inputs: {} ({} boundary, {} random from seed {}); nonzero inputs: {}",
        cases.len(), n_boundary, n_random, seed, nonzero_inputs);
    println!("differential mismatches: {diff_bad}");
    println!("nonzero inputs mapped to zero: {nonzero_bad}");
    println!("xorshift32_next disagreeing with the raw step: {next_bad}");
    std::process::exit(if failures == 0 { 0 } else { 1 });
}
