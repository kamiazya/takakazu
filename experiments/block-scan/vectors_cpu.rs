// Checks the generated block_step (crate `block_scan`, built from the emitted out/block_scan.rs)
// against the test vectors computed from the Lean reference (`lake exe generate vectors`: lines
// of 15 decimal fields "q_hi q_lo sep_hi sep_lo nl_hi nl_lo s", "sep nl c" on the lower words and
// "sep_hi sep_lo nl_hi nl_lo c" on both), on the lower block and chained over both blocks;
// against native implementations that walk the bytes (`native_bytes`) or the bits of the masks
// (`native_masks`) one at a time, on 2^24 pseudo-random blocks; and, on 2^16 pseudo-random
// texts of 256 bytes, chained over 8 blocks through the outgoing state, and in the parallel form
// (the summary of each block, its outgoing state from the state 0, combined in a binary tree for
// the incoming state of every block, then every block on its own), against `native_bytes` over
// the 256 bytes.
//
// Usage: vectors_cpu VECTORS_FILE. Exit code 0 if every check passed, 1 if one failed,
// 2 on a usage or input error.
use std::process::exit;

use block_scan::block_step;

const NATIVE_COUNT: u64 = 1 << 24;
const TEXT_COUNT: u64 = 1 << 16;
const TEXT_BLOCKS: usize = 8;
const QUOTE: u8 = b'"';
const SEP: u8 = b',';
const NL: u8 = b'\n';

/// The toggle rule over the bytes of `text`, from the state `s != 0`: a quote flips the state,
/// and a separator or line break is structural when the state after it is outside quotes.
/// Returns the masks of the structural separators and line breaks, 32 positions to a word, and
/// the outgoing state.
fn native_bytes(text: &[u8], s: u32) -> (Vec<u32>, Vec<u32>, u32) {
    let mut inside = s != 0;
    let mut sep = vec![0u32; text.len().div_ceil(32)];
    let mut nl = vec![0u32; text.len().div_ceil(32)];
    for (i, &b) in text.iter().enumerate() {
        if b == QUOTE {
            inside = !inside;
        }
        if !inside && b == SEP {
            sep[i / 32] |= 1 << (i % 32);
        }
        if !inside && b == NL {
            nl[i / 32] |= 1 << (i % 32);
        }
    }
    (sep, nl, inside as u32)
}

/// The same rule over the bits of the masks of one block, whose classes may overlap: at each
/// position the quote flips the state first.
fn native_masks(q: u32, sep: u32, nl: u32, s: u32) -> [u32; 3] {
    let mut inside = (s != 0) as u32;
    let (mut out_sep, mut out_nl) = (0u32, 0u32);
    for i in 0..32 {
        inside ^= (q >> i) & 1;
        if inside == 0 {
            out_sep |= sep & (1 << i);
            out_nl |= nl & (1 << i);
        }
    }
    [out_sep, out_nl, inside]
}

/// The class masks of up to 32 bytes.
fn masks_of(block: &[u8]) -> (u32, u32, u32) {
    let (mut q, mut sep, mut nl) = (0u32, 0u32, 0u32);
    for (i, &b) in block.iter().enumerate() {
        q |= ((b == QUOTE) as u32) << i;
        sep |= ((b == SEP) as u32) << i;
        nl |= ((b == NL) as u32) << i;
    }
    (q, sep, nl)
}

/// SplitMix64, to spread the inputs.
fn splitmix64(s: &mut u64) -> u64 {
    *s = s.wrapping_add(0x9e37_79b9_7f4a_7c15);
    let mut z = *s;
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}

/// `n` bytes, each a quote, a separator or a line break with probability 1/8 each (1/32 for the
/// quote when `sparse`), and `a` otherwise.
fn random_text(seed: &mut u64, n: usize, sparse: bool) -> Vec<u8> {
    (0..n)
        .map(|_| {
            let r = splitmix64(seed);
            match r % 32 {
                0 => QUOTE,
                1..=3 if !sparse => QUOTE,
                4..=7 => SEP,
                8..=11 => NL,
                _ => b'a',
            }
        })
        .collect()
}

/// The xor of the summaries, combined as a balanced binary tree.
fn tree(summaries: &[u32]) -> u32 {
    match summaries.len() {
        0 => 0,
        1 => summaries[0],
        n => tree(&summaries[..n / 2]) ^ tree(&summaries[n / 2..]),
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
    let mut count = 0usize;
    for (n, line) in text.lines().enumerate() {
        let f: Vec<u32> = line
            .split(' ')
            .map(|x| x.parse().unwrap_or_else(|_| {
                eprintln!("line {}: not a u32: {x}", n + 1);
                exit(2);
            }))
            .collect();
        if f.len() != 15 {
            eprintln!("line {}: expected 15 fields", n + 1);
            exit(2);
        }
        let lo = block_step(f[1], f[3], f[5], f[6]);
        let hi = block_step(f[0], f[2], f[4], lo[2]);
        if lo != [f[7], f[8], f[9]] || [hi[0], lo[0], hi[1], lo[1], hi[2]] != [f[10], f[11], f[12], f[13], f[14]] {
            println!("line {}: {:?}: {lo:?} {hi:?}, reference {:?}", n + 1, &f[..7], &f[7..]);
            exit(1);
        }
        count += 1;
    }
    if count == 0 {
        eprintln!("no vectors in {}", args[1]);
        exit(2);
    }
    println!("reference vectors matched by block_step, on one block and chained over two: {count}");

    // Half of the blocks are texts of 32 bytes (masks with disjoint classes), half triples of
    // random masks (overlapping classes); the state word is 0, 1, 0x80000000 or 0x80000001.
    let mut mismatched = 0u64;
    let mut seed = 0x424c_4f43_4bu64;
    for k in 0..NATIVE_COUNT {
        let s = (splitmix64(&mut seed) >> 40) as u32 & 0x8000_0001;
        let (q, sep, nl, want) = if k % 2 == 0 {
            let t = random_text(&mut seed, 32, k % 4 == 0);
            let (q, sep, nl) = masks_of(&t);
            let (ws, wn, wc) = native_bytes(&t, s);
            (q, sep, nl, [ws[0], wn[0], wc])
        } else {
            let (q, sep, nl) = (splitmix64(&mut seed) as u32, splitmix64(&mut seed) as u32, splitmix64(&mut seed) as u32);
            (q, sep, nl, native_masks(q, sep, nl, s))
        };
        let got = block_step(q, sep, nl, s);
        if got != want {
            if mismatched < 5 {
                println!("input {q:#x} {sep:#x} {nl:#x} {s:#x}: generated {got:?}, native {want:?}");
            }
            mismatched += 1;
        }
    }
    println!("native comparison: {NATIVE_COUNT} blocks, {mismatched} mismatched");

    let mut text_mismatched = 0u64;
    for k in 0..TEXT_COUNT {
        let t = random_text(&mut seed, 32 * TEXT_BLOCKS, k % 2 == 0);
        let s = (splitmix64(&mut seed) & 1) as u32;
        let (want_sep, want_nl, want_c) = native_bytes(&t, s);
        let blocks: Vec<(u32, u32, u32)> = t.chunks(32).map(masks_of).collect();
        // Sequential: each block from the outgoing state of the one before.
        let mut state = s;
        let (mut seq_sep, mut seq_nl) = (Vec::new(), Vec::new());
        for &(q, sep, nl) in &blocks {
            let [a, b, c] = block_step(q, sep, nl, state);
            seq_sep.push(a);
            seq_nl.push(b);
            state = c;
        }
        // Parallel: the summaries, then every block from the incoming state combined with the
        // tree of the summaries before it.
        let summaries: Vec<u32> = blocks.iter().map(|&(q, sep, nl)| block_step(q, sep, nl, 0)[2]).collect();
        let (mut par_sep, mut par_nl) = (Vec::new(), Vec::new());
        for (j, &(q, sep, nl)) in blocks.iter().enumerate() {
            let [a, b, _] = block_step(q, sep, nl, s ^ tree(&summaries[..j]));
            par_sep.push(a);
            par_nl.push(b);
        }
        let par_c = s ^ tree(&summaries);
        if seq_sep != want_sep || seq_nl != want_nl || state != want_c
            || par_sep != want_sep || par_nl != want_nl || par_c != want_c
        {
            text_mismatched += 1;
        }
    }
    println!("chained and in the parallel form over {TEXT_BLOCKS} blocks: {TEXT_COUNT} texts, {text_mismatched} mismatched");
    if mismatched != 0 || text_mismatched != 0 {
        exit(1);
    }
}
