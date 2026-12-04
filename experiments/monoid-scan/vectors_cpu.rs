//! Compare the emitted Rust (`lake exe generate rust`) and the hand-written generic Rust
//! (generic/monoid_generic.rs with the generated lawful implementations) with the Lean vectors
//! (`lake exe generate vectors`), and with each other on pseudo-random inputs.
//!
//! Each vector line is `name s x0 .. x7 y0 .. y7 out z0 .. z7 zout`: the sequential scan
//! (MonoidScan.scan) and the blocked form on two blocks of four (MonoidScan.scanBlocked).
//!
//! Emitted function of each instance, on every vector of that instance:
//! * chained: two calls, the second from the last word of the first, give y0 .. y7, and out;
//! * blocked: the first block from s, the second from s combined with the last word of the
//!   call on the first block from 0, give z0 .. z7, and zout (the combination is taken from
//!   the emitted function itself, as the first word of a call).
//!
//! Generic functions at each instance, on every vector of that instance:
//! * `scan_seq` gives y0 .. y7 and out, and `scan_array` chained over the two blocks y0 .. y7;
//! * for the lawful instances, `scan_blocked` with blocks of 4 gives z0 .. z7 and zout. The
//!   type without `LawfulMonoid` has no such call: it would not compile.
//!
//! Then, on pseudo-random inputs: `scan_array` against the emitted function on blocks, and,
//! for the lawful instances, `scan_blocked` against `scan_seq` on slices of 0 to 40 words with
//! blocks of 1 to 9.
//!
//! Usage: vectors_cpu VECTORS_FILE. Exit code 0 when nothing differs, 1 otherwise.
use monoid_generic::{scan_array, scan_blocked, scan_seq, LawfulMonoid, Monoid, WrappingAdd, WrappingSub, Xor};
use monoid_scan::{scan4_wrapping_add, scan4_wrapping_sub, scan4_xor};

type Scan4 = fn(u32, u32, u32, u32, u32) -> [u32; 4];

struct Vector {
    s: u32,
    xs: [u32; 8],
    seq: [u32; 8],
    seq_out: u32,
    blk: [u32; 8],
    blk_out: u32,
}

fn block(f: Scan4, s: u32, b: &[u32]) -> [u32; 4] {
    f(s, b[0], b[1], b[2], b[3])
}

/// The emitted function against one vector: chained and in the blocked form.
fn emitted_ok(f: Scan4, v: &Vector) -> bool {
    let (a, b) = (&v.xs[..4], &v.xs[4..]);
    let w0 = block(f, v.s, a);
    let w1 = block(f, w0[3], b);
    let chained = [w0, w1].concat() == v.seq && w1[3] == v.seq_out;
    // The operation, from the emitted function: the first state of a call.
    let op = |x: u32, y: u32| f(x, y, 0, 0, 0)[0];
    let t = op(v.s, block(f, 0, a)[3]);
    let z1 = block(f, t, b);
    let blocked = [w0, z1].concat() == v.blk && op(t, block(f, 0, b)[3]) == v.blk_out;
    chained && blocked
}

/// The generic functions at `M` against one vector: `scan_seq`, and `scan_array` chained over
/// the two blocks.
fn generic_ok<M: Monoid<T = u32>>(v: &Vector) -> bool {
    let (states, out) = scan_seq::<M>(v.s, &v.xs);
    let a: [u32; 4] = v.xs[..4].try_into().unwrap();
    let b: [u32; 4] = v.xs[4..].try_into().unwrap();
    let w0 = scan_array::<M, 4>(v.s, a);
    let w1 = scan_array::<M, 4>(w0[3], b);
    states == v.seq && out == v.seq_out && [w0, w1].concat() == v.seq
}

/// The blocked scan of the crate, which only a lawful instance can call, against one vector.
fn lawful_ok<M: LawfulMonoid<T = u32>>(v: &Vector) -> bool {
    let (states, out) = scan_blocked::<M>(v.s, &v.xs, 4);
    states == v.blk && out == v.blk_out
}

fn next32(x: &mut u32) -> u32 {
    *x ^= *x << 13;
    *x ^= *x >> 17;
    *x ^= *x << 5;
    *x
}

const BLOCKS: u32 = 1 << 20;
const SLICES: u32 = 1 << 16;

/// `scan_array` at `M` against the emitted function on pseudo-random blocks: the mismatches.
fn random_blocks<M: Monoid<T = u32>>(f: Scan4, seed: u32) -> u64 {
    let mut x = seed;
    let mut bad = 0;
    for _ in 0..BLOCKS {
        let s = next32(&mut x);
        let b = [next32(&mut x), next32(&mut x), next32(&mut x), next32(&mut x)];
        bad += (scan_array::<M, 4>(s, b) != block(f, s, &b)) as u64;
    }
    bad
}

/// `scan_blocked` at a lawful `M` against `scan_seq` on pseudo-random slices: the mismatches.
fn random_slices<M: LawfulMonoid<T = u32>>(seed: u32) -> u64 {
    let mut x = seed;
    let mut bad = 0;
    for _ in 0..SLICES {
        let s = next32(&mut x);
        let len = (next32(&mut x) % 41) as usize;
        let size = (next32(&mut x) % 9 + 1) as usize;
        let xs: Vec<u32> = (0..len).map(|_| next32(&mut x)).collect();
        bad += (scan_blocked::<M>(s, &xs, size) != scan_seq::<M>(s, &xs)) as u64;
    }
    bad
}

fn main() {
    let path = std::env::args().nth(1).expect("usage: vectors_cpu VECTORS_FILE");
    let text = std::fs::read_to_string(&path).expect("cannot read the vectors file");
    let names = ["xor", "wrapping_add", "wrapping_sub"];
    let fns: [Scan4; 3] = [scan4_xor, scan4_wrapping_add, scan4_wrapping_sub];
    let mut count = [0u64; 3];
    let mut emitted_bad = [0u64; 3];
    let mut generic_bad = [0u64; 3];
    for line in text.lines() {
        let mut fields = line.split_whitespace();
        let name = fields.next().expect("empty line");
        let i = names.iter().position(|n| *n == name).expect("unknown instance");
        let w: Vec<u32> = fields.map(|t| t.parse().expect("not a u32")).collect();
        assert_eq!(w.len(), 27, "a vector line has 27 words");
        let v = Vector {
            s: w[0],
            xs: w[1..9].try_into().unwrap(),
            seq: w[9..17].try_into().unwrap(),
            seq_out: w[17],
            blk: w[18..26].try_into().unwrap(),
            blk_out: w[26],
        };
        count[i] += 1;
        emitted_bad[i] += !emitted_ok(fns[i], &v) as u64;
        let ok = match i {
            0 => generic_ok::<Xor>(&v) && lawful_ok::<Xor>(&v),
            1 => generic_ok::<WrappingAdd>(&v) && lawful_ok::<WrappingAdd>(&v),
            _ => generic_ok::<WrappingSub>(&v),
        };
        generic_bad[i] += !ok as u64;
    }
    let mut total = 0;
    let mut bad = 0;
    for i in 0..3 {
        println!("emitted scan4_{}: {} vectors, {} mismatches", names[i], count[i], emitted_bad[i]);
        println!("generic {}: {} vectors, {} mismatches", names[i], count[i], generic_bad[i]);
        total += count[i];
        bad += emitted_bad[i] + generic_bad[i];
    }
    println!("vectors: {total} lines, {bad} mismatches");
    let blocks_bad = random_blocks::<Xor>(scan4_xor, 0x2545F491)
        + random_blocks::<WrappingAdd>(scan4_wrapping_add, 0x9E3779B9)
        + random_blocks::<WrappingSub>(scan4_wrapping_sub, 0x85EBCA6B);
    println!("generic against emitted: {BLOCKS} blocks for each of 3 instances, {blocks_bad} mismatched");
    let slices_bad = random_slices::<Xor>(0xC2B2AE35) + random_slices::<WrappingAdd>(0x27D4EB2F);
    println!("generic blocked against generic sequential: {SLICES} slices for each of 2 lawful instances, {slices_bad} mismatched");
    if bad + blocks_bad + slices_bad != 0 || total == 0 || count.contains(&0) {
        std::process::exit(1);
    }
}
