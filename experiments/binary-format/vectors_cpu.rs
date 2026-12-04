// Compares Rust's floating-point arithmetic with the vectors that the Lean model of
// experiments/binary-format prints (`lake exe generate vectors`): every line `NAME A B OUT`
// must give OUT, the bit pattern of the result in hexadecimal, or `nan` for any NaN.
//
// binary64 and binary32 are Rust's f64 and f32. binary16 has no stable type in Rust 1.97.1
// (`f16` is unstable), so it is a reference written here on bits: `half_to_f64` widens a
// pattern to f64 exactly, and `f64_to_half` narrows an f64 with round to nearest, ties to even.
// A binary16 operation is the f64 operation on the widened operands, narrowed (the README says
// why rounding twice is harmless there).
//
// Usage: vectors_cpu VECTORS
// Prints `vectors: N lines, F functions, M mismatched` and the first mismatches, and exits with
// 0 when every line matched, 1 when one did not, and 2 on a usage or input error.
use std::collections::BTreeSet;

/// The value of a binary16 pattern, exactly, as an f64.
fn half_to_f64(h: u16) -> f64 {
    let sign = if h & 0x8000 != 0 { -1.0 } else { 1.0 };
    let e = i32::from((h >> 10) & 0x1F);
    let t = f64::from(h & 0x3FF);
    if e == 0x1F {
        return if t == 0.0 { sign * f64::INFINITY } else { f64::NAN };
    }
    if e == 0 {
        return sign * t * 2f64.powi(-24);
    }
    sign * (1024.0 + t) * 2f64.powi(e - 25)
}

/// The binary16 pattern nearest to an f64, ties to even; a NaN gives the quiet NaN 0x7E00.
fn f64_to_half(x: f64) -> u16 {
    let b = x.to_bits();
    let sign = ((b >> 48) & 0x8000) as u16;
    let e = ((b >> 52) & 0x7FF) as i32;
    let frac = b & ((1u64 << 52) - 1);
    if e == 0x7FF {
        return if frac != 0 { 0x7E00 } else { sign | 0x7C00 };
    }
    if e == 0 {
        // Zero or an f64 subnormal: below a quarter of the smallest binary16 subnormal.
        return sign;
    }
    let he = e - 1023;
    if he > 15 {
        return sign | 0x7C00;
    }
    // x = sig * 2^(he - 52) with 2^52 <= sig < 2^53. A normal result keeps 11 bits of sig; a
    // subnormal one is a multiple of 2^-24.
    let sig = frac | (1u64 << 52);
    let shift = if he >= -14 { 42 } else { 42 + (-14 - he) };
    if shift > 62 {
        return sign;
    }
    let q = sig >> shift;
    let rem = sig & ((1u64 << shift) - 1);
    let half = 1u64 << (shift - 1);
    let up = rem > half || (rem == half && q & 1 == 1);
    let q = q + u64::from(up);
    // For a normal result q is in [2^10, 2^11] and the pattern is (he + 14) * 2^10 + q: the
    // biased exponent he + 15 with the leading bit of q carried into it. For a subnormal
    // result the pattern is q. A carry to 0x7C00 is the overflow to infinity.
    let mag = if he >= -14 { ((he + 14) as u64) * 1024 + q } else { q };
    sign | mag as u16
}

fn show_half(x: f64) -> String {
    if x.is_nan() { "nan".to_string() } else { format!("{:04x}", f64_to_half(x)) }
}

fn show32(x: f32) -> String {
    if x.is_nan() { "nan".to_string() } else { format!("{:08x}", x.to_bits()) }
}

fn show64(x: f64) -> String {
    if x.is_nan() { "nan".to_string() } else { format!("{:016x}", x.to_bits()) }
}

fn f64_div(a: f64, b: f64) -> f64 {
    a / b
}

fn u64_to_f64(w: u64) -> f64 {
    w as f64
}

/// The expected output of the function `name` on the patterns `a` and `b`, or `None` for an
/// unknown function.
fn eval(name: &str, a: u64, b: u64) -> Option<String> {
    let (h1, h2) = (half_to_f64(a as u16), half_to_f64(b as u16));
    let (s1, s2) = (f32::from_bits(a as u32), f32::from_bits(b as u32));
    let (d1, d2) = (f64::from_bits(a), f64::from_bits(b));
    Some(match name {
        "f16_add" => show_half(h1 + h2),
        "f16_sub" => show_half(h1 - h2),
        "f16_mul" => show_half(h1 * h2),
        "f16_div" => show_half(h1 / h2),
        "f32_add" => show32(s1 + s2),
        "f32_sub" => show32(s1 - s2),
        "f32_mul" => show32(s1 * s2),
        "f32_div" => show32(s1 / s2),
        "f64_add" => show64(d1 + d2),
        "f64_sub" => show64(d1 - d2),
        "f64_mul" => show64(d1 * d2),
        "f64_div" => show64(f64_div(d1, d2)),
        "f16_to_f32" => show32(h1 as f32),
        "f16_to_f64" => show64(h1),
        "f32_to_f64" => show64(f64::from(s1)),
        "f32_to_f16" => show_half(f64::from(s1)),
        "f64_to_f16" => show_half(d1),
        "f64_to_f32" => show32(d1 as f32),
        "u64_to_f64" => show64(u64_to_f64(a)),
        "u64_to_f32" => show32(a as f32),
        _ => return None,
    })
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() != 2 {
        eprintln!("usage: vectors_cpu VECTORS");
        std::process::exit(2);
    }
    let text = std::fs::read_to_string(&args[1]).unwrap_or_else(|e| {
        eprintln!("cannot read {}: {e}", args[1]);
        std::process::exit(2);
    });
    let mut lines = 0u64;
    let mut mismatched = 0u64;
    let mut functions = BTreeSet::new();
    for line in text.lines() {
        let parts: Vec<&str> = line.split(' ').collect();
        if parts.len() != 4 {
            eprintln!("bad line: {line}");
            std::process::exit(2);
        }
        let a = u64::from_str_radix(parts[1], 16);
        let b = if parts[2] == "-" { Ok(0) } else { u64::from_str_radix(parts[2], 16) };
        let (Ok(a), Ok(b)) = (a, b) else {
            eprintln!("bad line: {line}");
            std::process::exit(2);
        };
        let Some(got) = eval(parts[0], a, b) else {
            eprintln!("unknown function: {line}");
            std::process::exit(2);
        };
        lines += 1;
        functions.insert(parts[0].to_string());
        if got != parts[3] {
            mismatched += 1;
            if mismatched <= 10 {
                eprintln!("mismatch: {line}: Rust gives {got}");
            }
        }
    }
    println!("vectors: {lines} lines, {} functions, {mismatched} mismatched", functions.len());
    if lines == 0 {
        eprintln!("no vector lines");
        std::process::exit(2);
    }
    std::process::exit(if mismatched == 0 { 0 } else { 1 });
}
