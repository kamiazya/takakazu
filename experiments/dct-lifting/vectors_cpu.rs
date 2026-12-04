// Tests the emitted Rust of experiments/dct-lifting on the CPU, and measures the transforms.
//
// Usage: vectors_cpu VECTORS_FILE
//
// 1. Against the model: every line of `generate vectors` must hold:
//    `f x0 .. x7 c0 .. c7`: lift53_fwd on the i32 bits of eight samples returns the
//    coefficients of the integer model (s0 .. s3, d0 .. d3), and lift53_inv returns the samples;
//    `w w0 .. w7 c0 .. c7`: the same on arbitrary words (wrapping), as u32;
//    `g N x0 .. c0 ..`: the hand-written loop `analysis53` below (every length, symmetric
//    extension) returns the model's coefficients (low-pass, then high-pass), and `synthesis53`
//    returns the samples; for N = 8 it must also agree with lift53_fwd;
//    `q x0 .. x7 y0 .. y7 z0 .. z7`: the hand-written fixed-point DCT below returns the model's
//    coefficients y and its inverse the model's round trip z.
//    Then the binary64 tables that the measurements use are compared with the model: the
//    lifting steps on unit vectors with the matrices of DctLifting.lin53_analysis and
//    haar_analysis, and the DCT matrix, scaled by 2^13 and rounded, with qTable.
// 2. Round trips, measured, not proven: on pseudo-random blocks of eight samples in
//    [-511, 511] (SplitMix64), the largest |z - x| of the fixed-point DCT and of the same DCT in
//    binary32 (f32 matrix products, the result compared without rounding to integers), the
//    number of blocks that each does not reconstruct exactly, and the same for the lifting
//    functions (which must reconstruct every block).
// 3. Sparsification, measured: for six signals of eight samples, keep the k coefficients of
//    largest magnitude (k = 1, 2, 4; ties to the lower index), invert, and print the root mean
//    square error, for the orthonormal DCT-II, three levels of the 5/3 lifting without rounding
//    and three levels of the S-transform (Haar) without rounding, all in binary64.
// 4. Operation counts of the 8-point DCT-II in binary64: the direct matrix product against the
//    even/odd split (sums and differences of mirrored samples, then two 4 × 4 products), counted
//    by instrumented arithmetic, with the largest difference of their results on the blocks of 2.
//
// Exit code 0 if every comparison held, 1 otherwise, 2 on a usage error.
use dct_lifting::*;
use std::cell::Cell;
use std::process::exit;

fn fwd(x: [i32; 8]) -> [i32; 8] {
    let c = lift53_fwd(
        x[0] as u32, x[1] as u32, x[2] as u32, x[3] as u32, x[4] as u32, x[5] as u32, x[6] as u32,
        x[7] as u32,
    );
    c.map(|w| w as i32)
}

fn inv(c: [i32; 8]) -> [i32; 8] {
    let x = lift53_inv(
        c[0] as u32, c[1] as u32, c[2] as u32, c[3] as u32, c[4] as u32, c[5] as u32, c[6] as u32,
        c[7] as u32,
    );
    x.map(|w| w as i32)
}

/// The index `i` moved into `[0, n - 1]`: the end sample repeated.
fn clamp(n: usize, i: i64) -> usize {
    i.max(0).min(n as i64 - 1) as usize
}

/// One level of the reversible 5/3 transform of a signal of every length: the low-pass
/// coefficients, then the high-pass coefficients (DctLifting.analysis53).
fn analysis53(x: &[i64]) -> Vec<i64> {
    let s: Vec<i64> = x.iter().step_by(2).copied().collect();
    let d: Vec<i64> = x.iter().skip(1).step_by(2).copied().collect();
    let at = |l: &[i64], i: i64| if l.is_empty() { 0 } else { l[clamp(l.len(), i)] };
    let d2: Vec<i64> = (0..d.len())
        .map(|i| d[i] - (at(&s, i as i64) + at(&s, i as i64 + 1)).div_euclid(2))
        .collect();
    let mut out: Vec<i64> = (0..s.len())
        .map(|i| s[i] + (at(&d2, i as i64 - 1) + at(&d2, i as i64) + 2).div_euclid(4))
        .collect();
    out.extend(d2);
    out
}

/// The inverse of `analysis53` (DctLifting.synthesis53).
fn synthesis53(c: &[i64]) -> Vec<i64> {
    let ns = c.len().div_ceil(2);
    let (s2, d2) = c.split_at(ns);
    let at = |l: &[i64], i: i64| if l.is_empty() { 0 } else { l[clamp(l.len(), i)] };
    let s: Vec<i64> = (0..ns)
        .map(|i| s2[i] - (at(d2, i as i64 - 1) + at(d2, i as i64) + 2).div_euclid(4))
        .collect();
    let mut x = Vec::with_capacity(c.len());
    for i in 0..ns {
        x.push(s[i]);
        if i < d2.len() {
            x.push(d2[i] + (at(&s, i as i64) + at(&s, i as i64 + 1)).div_euclid(2));
        }
    }
    x
}

/// Q[k][n]: the integers nearest to 2^13 C[k][n] (DctLifting.qTable).
const Q: [[i64; 8]; 8] = [
    [2896, 2896, 2896, 2896, 2896, 2896, 2896, 2896],
    [4017, 3406, 2276, 799, -799, -2276, -3406, -4017],
    [3784, 1567, -1567, -3784, -3784, -1567, 1567, 3784],
    [3406, -799, -4017, -2276, 2276, 4017, 799, -3406],
    [2896, -2896, -2896, 2896, 2896, -2896, -2896, 2896],
    [2276, -4017, 799, 3406, -3406, -799, 4017, -2276],
    [1567, -3784, 3784, -1567, -1567, 3784, -3784, 1567],
    [799, -2276, 3406, -4017, 4017, -3406, 2276, -799],
];

/// 8 A of one level of the 5/3 transform without rounding on eight samples
/// (DctLifting.lin53_analysis).
const LIN53_ANALYSIS: [[f64; 8]; 8] = [
    [6.0, 4.0, -2.0, 0.0, 0.0, 0.0, 0.0, 0.0],
    [-1.0, 2.0, 6.0, 2.0, -1.0, 0.0, 0.0, 0.0],
    [0.0, 0.0, -1.0, 2.0, 6.0, 2.0, -1.0, 0.0],
    [0.0, 0.0, 0.0, 0.0, -1.0, 2.0, 5.0, 2.0],
    [-4.0, 8.0, -4.0, 0.0, 0.0, 0.0, 0.0, 0.0],
    [0.0, 0.0, -4.0, 8.0, -4.0, 0.0, 0.0, 0.0],
    [0.0, 0.0, 0.0, 0.0, -4.0, 8.0, -4.0, 0.0],
    [0.0, 0.0, 0.0, 0.0, 0.0, 0.0, -8.0, 8.0],
];

/// 2 A of one level of the S-transform without rounding (DctLifting.haar_analysis).
const HAAR_ANALYSIS: [[f64; 8]; 8] = [
    [1.0, 1.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0],
    [0.0, 0.0, 1.0, 1.0, 0.0, 0.0, 0.0, 0.0],
    [0.0, 0.0, 0.0, 0.0, 1.0, 1.0, 0.0, 0.0],
    [0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 1.0, 1.0],
    [-2.0, 2.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0],
    [0.0, 0.0, -2.0, 2.0, 0.0, 0.0, 0.0, 0.0],
    [0.0, 0.0, 0.0, 0.0, -2.0, 2.0, 0.0, 0.0],
    [0.0, 0.0, 0.0, 0.0, 0.0, 0.0, -2.0, 2.0],
];

/// a / 2^13 rounded to nearest, ties to even (FixedPoint.divRound .nearestEven a 8192).
fn round13(a: i64) -> i64 {
    let (q, r) = (a.div_euclid(8192), a.rem_euclid(8192));
    q + i64::from(r > 4096 || (r == 4096 && q.rem_euclid(2) == 1))
}

fn fdct_fwd(x: [i64; 8]) -> [i64; 8] {
    std::array::from_fn(|k| round13((0..8).map(|n| Q[k][n] * x[n]).sum()))
}

fn fdct_inv(y: [i64; 8]) -> [i64; 8] {
    std::array::from_fn(|n| round13((0..8).map(|k| Q[k][n] * y[k]).sum()))
}

/// cos(j π / 16) for j = 0, ..., 8, as decimal literals (rustc rounds a literal to the nearest
/// binary64), so that the measurements do not depend on a library cosine.
const COS16: [f64; 9] = [
    1.0,
    0.98078528040323043058,
    0.92387953251128673848,
    0.83146961230254523567,
    0.70710678118654757274,
    0.55557023301960217765,
    0.38268343236508978178,
    0.19509032201612827584,
    0.0,
];

/// cos(m π / 16) for an integer m, from the table and the symmetries of the cosine.
fn cos16(m: usize) -> f64 {
    let m = m % 32;
    let m = if m > 16 { 32 - m } else { m };
    if m > 8 { -COS16[16 - m] } else { COS16[m] }
}

/// The orthonormal DCT-II matrix in binary64: C[k][n] = a(k) cos((2n+1) k π / 16), with
/// a(0) = sqrt(1/8) and a(k) = 1/2.
fn dct_matrix() -> [[f64; 8]; 8] {
    std::array::from_fn(|k| {
        std::array::from_fn(|n| {
            let a = if k == 0 { (0.125f64).sqrt() } else { 0.5 };
            a * cos16((2 * n + 1) * k)
        })
    })
}

fn dct_fwd(c: &[[f64; 8]; 8], x: &[f64; 8]) -> [f64; 8] {
    std::array::from_fn(|k| (0..8).map(|n| c[k][n] * x[n]).sum())
}

fn dct_inv(c: &[[f64; 8]; 8], y: &[f64; 8]) -> [f64; 8] {
    std::array::from_fn(|n| (0..8).map(|k| c[k][n] * y[k]).sum())
}

/// One level of a lifting transform without rounding, in place on the first `n` entries:
/// low-pass coefficients first. `haar` selects the S-transform, otherwise the 5/3 steps.
fn lift_level(v: &mut [f64], n: usize, haar: bool) {
    let s: Vec<f64> = v[..n].iter().step_by(2).copied().collect();
    let d: Vec<f64> = v[..n].iter().skip(1).step_by(2).copied().collect();
    let at = |l: &[f64], i: i64| l[clamp(l.len(), i)];
    let d2: Vec<f64> = (0..d.len())
        .map(|i| {
            let p = if haar { s[i] } else { (at(&s, i as i64) + at(&s, i as i64 + 1)) / 2.0 };
            d[i] - p
        })
        .collect();
    for i in 0..s.len() {
        let u = if haar { d2[i] / 2.0 } else { (at(&d2, i as i64 - 1) + at(&d2, i as i64)) / 4.0 };
        v[i] = s[i] + u;
    }
    v[s.len()..n].copy_from_slice(&d2);
}

fn unlift_level(v: &mut [f64], n: usize, haar: bool) {
    let ns = n.div_ceil(2);
    let d2: Vec<f64> = v[ns..n].to_vec();
    let at = |l: &[f64], i: i64| l[clamp(l.len(), i)];
    let s: Vec<f64> = (0..ns)
        .map(|i| {
            let u = if haar { d2[i] / 2.0 } else { (at(&d2, i as i64 - 1) + at(&d2, i as i64)) / 4.0 };
            v[i] - u
        })
        .collect();
    for i in 0..ns {
        v[2 * i] = s[i];
        if i < d2.len() {
            let p = if haar { s[i] } else { (at(&s, i as i64) + at(&s, i as i64 + 1)) / 2.0 };
            v[2 * i + 1] = d2[i] + p;
        }
    }
}

/// Three levels (8, 4, 2 samples): one low-pass coefficient and seven high-pass coefficients.
fn wavelet_fwd(x: &[f64; 8], haar: bool) -> [f64; 8] {
    let mut v = *x;
    for n in [8, 4, 2] {
        lift_level(&mut v, n, haar);
    }
    v
}

fn wavelet_inv(c: &[f64; 8], haar: bool) -> [f64; 8] {
    let mut v = *c;
    for n in [2, 4, 8] {
        unlift_level(&mut v, n, haar);
    }
    v
}

/// The coefficients with all but the `k` of largest magnitude set to zero (ties to the lower
/// index).
fn keep(c: &[f64; 8], k: usize) -> [f64; 8] {
    let mut order: Vec<usize> = (0..8).collect();
    order.sort_by(|&a, &b| c[b].abs().partial_cmp(&c[a].abs()).unwrap().then(a.cmp(&b)));
    let mut out = [0.0; 8];
    for &i in &order[..k] {
        out[i] = c[i];
    }
    out
}

fn rms(a: &[f64; 8], b: &[f64; 8]) -> f64 {
    ((0..8).map(|i| (a[i] - b[i]) * (a[i] - b[i])).sum::<f64>() / 8.0).sqrt()
}

struct SplitMix64(u64);

impl SplitMix64 {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }
}

thread_local! {
    static MULS: Cell<u64> = const { Cell::new(0) };
    static ADDS: Cell<u64> = const { Cell::new(0) };
}

fn mul(a: f64, b: f64) -> f64 {
    MULS.with(|c| c.set(c.get() + 1));
    a * b
}

fn add(a: f64, b: f64) -> f64 {
    ADDS.with(|c| c.set(c.get() + 1));
    a + b
}

fn sub(a: f64, b: f64) -> f64 {
    ADDS.with(|c| c.set(c.get() + 1));
    a - b
}

fn take_counts() -> (u64, u64) {
    (MULS.with(|c| c.replace(0)), ADDS.with(|c| c.replace(0)))
}

/// The DCT-II as a matrix product, counted.
fn dct_direct(c: &[[f64; 8]; 8], x: &[f64; 8]) -> [f64; 8] {
    std::array::from_fn(|k| {
        let mut acc = mul(c[k][0], x[0]);
        for n in 1..8 {
            acc = add(acc, mul(c[k][n], x[n]));
        }
        acc
    })
}

/// The DCT-II by the even/odd split, counted: with u[n] = x[n] + x[7-n] and
/// v[n] = x[n] - x[7-n] for n < 4, an even row k is the sum of C[k][n] u[n] and an odd row the
/// sum of C[k][n] v[n] (C[k][7-n] = (-1)^k C[k][n], DctLifting.dct_mirror).
fn dct_split(c: &[[f64; 8]; 8], x: &[f64; 8]) -> [f64; 8] {
    let u: [f64; 4] = std::array::from_fn(|n| add(x[n], x[7 - n]));
    let v: [f64; 4] = std::array::from_fn(|n| sub(x[n], x[7 - n]));
    std::array::from_fn(|k| {
        let h = if k % 2 == 0 { &u } else { &v };
        let mut acc = mul(c[k][0], h[0]);
        for n in 1..4 {
            acc = add(acc, mul(c[k][n], h[n]));
        }
        acc
    })
}

fn parse<T: std::str::FromStr>(t: &str, n: usize) -> T {
    t.parse().unwrap_or_else(|_| {
        eprintln!("line {n}: cannot parse {t}");
        exit(2)
    })
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() != 2 {
        eprintln!("usage: vectors_cpu VECTORS_FILE");
        exit(2);
    }
    let text = std::fs::read_to_string(&args[1]).unwrap_or_else(|e| {
        eprintln!("cannot read {}: {e}", args[1]);
        exit(2)
    });
    let (mut blocks, mut words, mut general, mut fixed, mut bad) = (0u64, 0u64, 0u64, 0u64, 0u64);
    for (n, line) in text.lines().enumerate() {
        let t: Vec<&str> = line.split_whitespace().collect();
        match t.first().copied() {
            Some("f") if t.len() == 17 => {
                blocks += 1;
                let x: [i32; 8] = std::array::from_fn(|i| parse(t[1 + i], n));
                let c: [i32; 8] = std::array::from_fn(|i| parse(t[9 + i], n));
                if fwd(x) != c || inv(c) != x {
                    bad += 1;
                }
            }
            Some("w") if t.len() == 17 => {
                words += 1;
                let x: [u32; 8] = std::array::from_fn(|i| parse(t[1 + i], n));
                let c: [u32; 8] = std::array::from_fn(|i| parse(t[9 + i], n));
                if fwd(x.map(|w| w as i32)).map(|w| w as u32) != c
                    || inv(c.map(|w| w as i32)).map(|w| w as u32) != x
                {
                    bad += 1;
                }
            }
            Some("g") if t.len() >= 2 => {
                general += 1;
                let len: usize = parse(t[1], n);
                if t.len() != 2 + 2 * len {
                    eprintln!("line {n}: expected {} fields", 2 + 2 * len);
                    exit(2);
                }
                let x: Vec<i64> = t[2..2 + len].iter().map(|v| parse(v, n)).collect();
                let c: Vec<i64> = t[2 + len..].iter().map(|v| parse(v, n)).collect();
                let mut ok = analysis53(&x) == c && synthesis53(&c) == x;
                if len == 8 {
                    let xb: [i32; 8] = std::array::from_fn(|i| x[i] as i32);
                    ok = ok && fwd(xb).map(i64::from).to_vec() == c;
                }
                if !ok {
                    bad += 1;
                }
            }
            Some("q") if t.len() == 25 => {
                fixed += 1;
                let x: [i64; 8] = std::array::from_fn(|i| parse(t[1 + i], n));
                let y: [i64; 8] = std::array::from_fn(|i| parse(t[9 + i], n));
                let z: [i64; 8] = std::array::from_fn(|i| parse(t[17 + i], n));
                if fdct_fwd(x) != y || fdct_inv(y) != z {
                    bad += 1;
                }
            }
            _ => {
                eprintln!("line {n}: unknown line: {line}");
                exit(2);
            }
        }
    }
    println!(
        "vectors: {blocks} blocks, {words} blocks of arbitrary words, {general} signals of other lengths, {fixed} fixed-point DCT blocks, {bad} mismatches"
    );

    // The binary64 tables of the measurements against the model: one level of the lifting
    // steps on the unit vectors gives the columns of A, compared exactly with 8 A (5/3) and
    // 2 A (S-transform) of DctLifting.lin53_analysis and haar_analysis; the DCT matrix, scaled
    // by 2^13 and rounded, with Q.
    let c = dct_matrix();
    let mut table_bad = 0u64;
    for j in 0..8 {
        for (haar, scale, rows) in [(false, 8.0, &LIN53_ANALYSIS), (true, 2.0, &HAAR_ANALYSIS)] {
            let mut v = [0.0f64; 8];
            v[j] = 1.0;
            lift_level(&mut v, 8, haar);
            table_bad += (0..8).filter(|&i| scale * v[i] != rows[i][j]).count() as u64;
        }
        table_bad += (0..8).filter(|&k| (8192.0 * c[k][j]).round() != Q[k][j] as f64).count() as u64;
    }
    println!("tables: 192 entries of the binary64 lifting steps and DCT matrix compared with the model, {table_bad} differ");
    if table_bad != 0 {
        bad += 1;
    }

    // 2. Round trips on pseudo-random blocks in [-511, 511].
    let c32: [[f32; 8]; 8] = c.map(|r| r.map(|v| v as f32));
    let count = 1u64 << 20;
    let mut rng = SplitMix64(0x0DC7_5EED_2026_1204);
    let (mut fixed_max, mut fixed_inexact, mut lift_inexact) = (0i64, 0u64, 0u64);
    let (mut f32_max, mut f32_inexact) = (0f64, 0u64);
    let (mut split_max, mut direct_ops, mut split_ops) = (0f64, (0u64, 0u64), (0u64, 0u64));
    for _ in 0..count {
        let x: [i64; 8] = std::array::from_fn(|_| (rng.next() % 1023) as i64 - 511);
        let z = fdct_inv(fdct_fwd(x));
        let e = (0..8).map(|i| (z[i] - x[i]).abs()).max().unwrap();
        fixed_max = fixed_max.max(e);
        fixed_inexact += u64::from(e != 0);
        let xi = x.map(|v| v as i32);
        lift_inexact += u64::from(inv(fwd(xi)) != xi);
        let xf = x.map(|v| v as f32);
        let yf: [f32; 8] = std::array::from_fn(|k| {
            let mut acc = c32[k][0] * xf[0];
            for n in 1..8 {
                acc += c32[k][n] * xf[n];
            }
            acc
        });
        let zf: [f32; 8] = std::array::from_fn(|n| {
            let mut acc = c32[0][n] * yf[0];
            for k in 1..8 {
                acc += c32[k][n] * yf[k];
            }
            acc
        });
        let ef = (0..8).map(|i| (f64::from(zf[i]) - x[i] as f64).abs()).fold(0.0, f64::max);
        f32_max = f32_max.max(ef);
        f32_inexact += u64::from(ef != 0.0);
        let xd = x.map(|v| v as f64);
        let a = dct_direct(&c, &xd);
        let (m, s) = take_counts();
        direct_ops = (direct_ops.0 + m, direct_ops.1 + s);
        let b = dct_split(&c, &xd);
        let (m, s) = take_counts();
        split_ops = (split_ops.0 + m, split_ops.1 + s);
        split_max = split_max.max((0..8).map(|i| (a[i] - b[i]).abs()).fold(0.0, f64::max));
    }
    println!("roundtrip: {count} blocks in [-511, 511]");
    println!("roundtrip lifting: {lift_inexact} blocks not reconstructed exactly");
    println!("roundtrip fixed-point DCT: largest error {fixed_max}, {fixed_inexact} blocks not reconstructed exactly");
    println!("roundtrip binary32 DCT: largest error {f32_max:.3e}, {f32_inexact} blocks not reconstructed exactly");
    if lift_inexact != 0 || fixed_max > 1 {
        bad += 1;
    }

    // 3. Sparsification.
    let signals: [(&str, [f64; 8]); 6] = [
        ("ramp", [0.0, 16.0, 32.0, 48.0, 64.0, 80.0, 96.0, 112.0]),
        ("step", [0.0, 0.0, 0.0, 0.0, 100.0, 100.0, 100.0, 100.0]),
        ("parabola", [0.0, 48.0, 80.0, 96.0, 96.0, 80.0, 48.0, 0.0]),
        ("impulse", [0.0, 0.0, 0.0, 100.0, 0.0, 0.0, 0.0, 0.0]),
        ("alternating", [50.0, -50.0, 50.0, -50.0, 50.0, -50.0, 50.0, -50.0]),
        ("irregular", [3.0, -41.0, 27.0, 58.0, -9.0, -62.0, 14.0, 35.0]),
    ];
    for (name, x) in &signals {
        let mut parts = Vec::new();
        for (label, which) in [("dct", 0), ("legall53", 1), ("haar", 2)] {
            let mut errs = Vec::new();
            for k in [1, 2, 4] {
                let back = match which {
                    0 => dct_inv(&c, &keep(&dct_fwd(&c, x), k)),
                    1 => wavelet_inv(&keep(&wavelet_fwd(x, false), k), false),
                    _ => wavelet_inv(&keep(&wavelet_fwd(x, true), k), true),
                };
                errs.push(format!("{:.3}", rms(x, &back)));
            }
            // All eight coefficients kept must reconstruct, up to rounding in binary64.
            let full = match which {
                0 => dct_inv(&c, &dct_fwd(&c, x)),
                1 => wavelet_inv(&wavelet_fwd(x, false), false),
                _ => wavelet_inv(&wavelet_fwd(x, true), true),
            };
            if rms(x, &full) > 1e-9 {
                bad += 1;
            }
            parts.push(format!("{label} {}", errs.join(" ")));
        }
        println!("sparse {name}: {}", parts.join(", "));
    }

    // 4. Operation counts.
    println!(
        "ops direct: {} multiplications and {} additions per block; even/odd split: {} multiplications and {} additions per block; largest difference {split_max:.3e}",
        direct_ops.0 / count,
        direct_ops.1 / count,
        split_ops.0 / count,
        split_ops.1 / count
    );
    if split_max > 1e-9 || direct_ops.0 % count != 0 || split_ops.0 % count != 0 {
        bad += 1;
    }
    if bad != 0 {
        exit(1);
    }
}
