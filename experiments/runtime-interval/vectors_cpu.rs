// Checks the hand-written Rust prototype (crate `runtime_interval`,
// prototype/runtime_interval.rs) against the test vectors of `lake exe generate vectors` and
// against the host's f64 arithmetic.
//
// 1. Vectors: for each line "op X Y = A S M D", the prototype's add, sub, mul and div of X and
//    Y must give the same bits; for each line "refine F lo hi w budget = tag left n pieces",
//    the prototype's refine must give the same outcome, budget left and pieces (each
//    refinement's outcome is printed).
// 2. Products: on PAIRS pseudo-random pairs of finite values of any exponent, the product
//    rounded toward -inf (down) and toward +inf (up) must bracket the exact product, computed
//    in f64 (exact: at most 48 significant bits), and be equal or adjacent (up is down or the
//    next value after it), and equal to the product when it is a finite f32 value.
// 3. Sums: the same on PAIRS pairs whose biased exponents lie in a window of 25, so that their
//    sum is exact in f64.
//
// Usage: vectors_cpu VECTORS_FILE. Exit code 0 if every check passed, 1 if one failed,
// 2 on a usage or input error.
use std::process::exit;

use runtime_interval::{add, add_down, add_up, div, mul, mul_down, quad, refine, runge, sub};
use runtime_interval::{DivResult, Ival, Piece, Refined};

const PAIRS: u64 = 1 << 22;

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

fn fail_input(msg: &str) -> ! {
    eprintln!("{msg}");
    exit(2)
}

fn hex(t: &str) -> u32 {
    u32::from_str_radix(t, 16).unwrap_or_else(|_| fail_input(&format!("not a hexadecimal word: {t}")))
}

fn ival_of(t: &[&str]) -> Ival {
    match t[0] {
        "0" => Ival::Empty,
        "1" => Ival::Range(f32::from_bits(hex(t[1])), f32::from_bits(hex(t[2]))),
        _ => fail_input("bad interval tag"),
    }
}

fn ival_text(x: Ival) -> String {
    match x {
        Ival::Empty => "0 00000000 00000000".to_string(),
        Ival::Range(a, b) => format!("1 {:08x} {:08x}", a.to_bits(), b.to_bits()),
    }
}

fn div_text(r: DivResult) -> String {
    match r {
        DivResult::Empty => format!("0 {} {}", ival_text(Ival::Empty), ival_text(Ival::Empty)),
        DivResult::One(i) => format!("1 {} {}", ival_text(i), ival_text(Ival::Empty)),
        DivResult::Two(i, j) => format!("2 {} {}", ival_text(i), ival_text(j)),
    }
}

fn piece_text(p: &Piece) -> String {
    format!("{:08x} {:08x} {}", p.lo.to_bits(), p.hi.to_bits(), ival_text(p.enc))
}

/// The expected text after " = " of an op line, computed by the prototype.
fn op_result(x: Ival, y: Ival) -> String {
    format!(
        "{} {} {} {}",
        ival_text(add(x, y)),
        ival_text(sub(x, y)),
        ival_text(mul(x, y)),
        div_text(div(x, y))
    )
}

fn refine_result(t: &[&str]) -> String {
    let f: fn(Ival) -> Ival = match t[0] {
        "0" => quad,
        "1" => runge,
        _ => fail_input("bad function"),
    };
    let lo = f32::from_bits(hex(t[1]));
    let hi = f32::from_bits(hex(t[2]));
    let w = f32::from_bits(hex(t[3]));
    let budget: u64 = t[4].parse().unwrap_or_else(|_| fail_input("bad budget"));
    let (r, left) = refine(f, lo, hi, w, budget);
    let (tag, ps) = match r {
        Refined::Met(d) => (0, d),
        Refined::Unmet(mut d, p) => {
            d.extend(p);
            (1, d)
        }
    };
    println!(
        "refinement {}_{}_{budget}: {} with {} pieces and {left} of {budget} left",
        t[0],
        t[3],
        if tag == 0 { "met" } else { "unmet" },
        ps.len()
    );
    let mut s = format!("{tag} {left} {} ", ps.len());
    s.push_str(&ps.iter().map(piece_text).collect::<Vec<_>>().join(" "));
    s
}

/// The checks of a directed pair (down, up) against the exact value p (an f64).
fn bracket_ok(d: f32, u: f32, p: f64) -> bool {
    let below = (d as f64) <= p;
    let above = p <= (u as f64);
    let adjacent = d.to_bits() == u.to_bits() || d.next_up() == u || (d == 0.0 && u == 0.0);
    let exact = (p as f32) as f64 != p || p.abs() > f32::MAX as f64 || (d as f64 == p && u as f64 == p);
    below && above && adjacent && exact
}

fn finite_of(r: u64, lo: u32, span: u32) -> f32 {
    let sign = (r >> 63) as u32;
    let e = (lo + ((r >> 23) % span as u64) as u32).min(254);
    f32::from_bits((sign << 31) | (e << 23) | (r as u32 & 0x7F_FFFF))
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() != 2 {
        fail_input("usage: vectors_cpu VECTORS_FILE");
    }
    let text = std::fs::read_to_string(&args[1]).unwrap_or_else(|e| fail_input(&e.to_string()));
    let mut failed = false;
    let (mut ops, mut refines, mut mismatched) = (0u64, 0u64, 0u64);
    for line in text.lines() {
        let (lhs, rhs) = line.split_once(" = ").unwrap_or_else(|| fail_input("no ' = '"));
        let t: Vec<&str> = lhs.split(' ').collect();
        let got = match t[0] {
            "op" => {
                if t.len() != 7 {
                    fail_input("bad op line");
                }
                ops += 1;
                op_result(ival_of(&t[1..4]), ival_of(&t[4..7]))
            }
            "refine" => {
                if t.len() != 6 {
                    fail_input("bad refine line");
                }
                refines += 1;
                refine_result(&t[1..6])
            }
            _ => fail_input("unknown line"),
        };
        if got.trim_end() != rhs.trim_end() {
            if mismatched < 5 {
                eprintln!("mismatch: {lhs}\n  expected {rhs}\n  got      {got}");
            }
            mismatched += 1;
        }
    }
    println!("vectors: {ops} pairs of intervals, {refines} refinements, {mismatched} mismatched");
    if mismatched != 0 || ops == 0 || refines == 0 {
        failed = true;
    }

    let mut rng = SplitMix64(0x494E_5456);
    let mut bad = 0u64;
    for _ in 0..PAIRS {
        let a = finite_of(rng.next(), 0, 255);
        let b = finite_of(rng.next(), 0, 255);
        let d = mul_down(a, b);
        let u = -mul_down(-a, b);
        if !bracket_ok(d, u, a as f64 * b as f64) {
            if bad < 5 {
                eprintln!("product mismatch: {a:e} * {b:e}: down {d:e}, up {u:e}");
            }
            bad += 1;
        }
    }
    println!("products bracketed by down and up: {PAIRS} pairs, {bad} mismatched");
    failed |= bad != 0;

    let mut bad = 0u64;
    for _ in 0..PAIRS {
        let r = rng.next();
        let lo = (r % 230) as u32;
        let a = finite_of(rng.next(), lo, 25);
        let b = finite_of(rng.next(), lo, 25);
        let d = add_down(a, b);
        let u = add_up(a, b);
        if !bracket_ok(d, u, a as f64 + b as f64) {
            if bad < 5 {
                eprintln!("sum mismatch: {a:e} + {b:e}: down {d:e}, up {u:e}");
            }
            bad += 1;
        }
    }
    println!("sums bracketed by down and up: {PAIRS} pairs, {bad} mismatched");
    failed |= bad != 0;

    exit(if failed { 1 } else { 0 })
}
