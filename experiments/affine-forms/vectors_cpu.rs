// Tests the emitted Rust of experiments/affine-forms on the CPU.
//
// Usage: vectors_cpu VECTORS_FILE
//
// 1. Against the model: every line of `generate vectors` must hold for the compiled
//    functions. A form is five integers `c0 c1 c2 c3 c4`:
//    `add x y z`, `sub x y z`, `neg x z`, `scale k x z`, `iv x lo hi`, `mul n x y z`.
// 2. A sampled test of the enclosure that the model proves (AffineForms.mul_enclosure): for
//    every `mul` line, at every valuation that gives each of the symbols 0..n a value of
//    {-1, 0, 1}, the product of the values of x and y, computed in i64, must be within
//    to_interval(mul(n, x, y)).
//
// Exit code 0 if every line held and no product was outside, 1 otherwise, 2 on a usage or
// format error.
use affine_forms::*;
use std::process::exit;

fn form(f: &[i32]) -> Affine {
    Affine { c0: f[0], c: [f[1], f[2], f[3], f[4]] }
}

/// The value of x when symbol i is e[i], in i64.
fn value(x: Affine, e: &[i64; N]) -> i64 {
    (0..N).fold(i64::from(x.c0), |v, i| v + i64::from(x.c[i]) * e[i])
}

/// The products outside the interval of mul(n, x, y), and the number of products tried.
fn sample(n: usize, x: Affine, y: Affine) -> (u64, u64) {
    let (lo, hi) = to_interval(mul(n, x, y));
    let (mut outside, mut tried) = (0, 0);
    for code in 0..3u32.pow(n as u32) {
        let mut e = [0i64; N];
        let mut c = code;
        for slot in e.iter_mut().take(n) {
            *slot = i64::from(c % 3) - 1;
            c /= 3;
        }
        let p = value(x, &e) * value(y, &e);
        tried += 1;
        if p < i64::from(lo) || p > i64::from(hi) {
            outside += 1;
        }
    }
    (outside, tried)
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
    let names = ["add", "sub", "neg", "scale", "iv", "mul"];
    let mut counts = [0u64; 6];
    let (mut lines, mut mismatches, mut products, mut outside) = (0u64, 0u64, 0u64, 0u64);
    for line in text.lines() {
        let mut fields = line.split(' ');
        let op = fields.next().unwrap_or("");
        let v: Vec<i32> = fields
            .map(|s| {
                s.parse().unwrap_or_else(|_| {
                    eprintln!("bad field {s:?} in line: {line}");
                    exit(2);
                })
            })
            .collect();
        let want = match op {
            "add" | "sub" => 15,
            "neg" => 10,
            "scale" => 11,
            "iv" => 7,
            "mul" => 16,
            _ => 0,
        };
        if v.len() != want || (op == "mul" && !(0..N as i32).contains(&v[0])) {
            eprintln!("bad line: {line}");
            exit(2);
        }
        let ok = match op {
            "add" => add(form(&v[0..5]), form(&v[5..10])) == form(&v[10..15]),
            "sub" => sub(form(&v[0..5]), form(&v[5..10])) == form(&v[10..15]),
            "neg" => neg(form(&v[0..5])) == form(&v[5..10]),
            "scale" => scale(v[0], form(&v[1..6])) == form(&v[6..11]),
            "iv" => to_interval(form(&v[0..5])) == (v[5], v[6]),
            _ => {
                let (n, x, y) = (v[0] as usize, form(&v[1..6]), form(&v[6..11]));
                let (o, t) = sample(n, x, y);
                outside += o;
                products += t;
                mul(n, x, y) == form(&v[11..16])
            }
        };
        counts[names.iter().position(|n| *n == op).unwrap()] += 1;
        lines += 1;
        if !ok {
            mismatches += 1;
        }
    }
    let per_op: Vec<String> = names.iter().zip(counts).map(|(n, c)| format!("{c} {n}")).collect();
    println!("vectors: {lines} lines ({}), {mismatches} mismatches", per_op.join(", "));
    println!("enclosure: {products} products, {outside} outside");
    if lines == 0 || products == 0 || mismatches != 0 || outside != 0 {
        exit(1);
    }
}
