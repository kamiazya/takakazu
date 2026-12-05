// Compares Rust's floating-point arithmetic with the vectors that the Lean model of
// experiments/binary-format prints (`lake exe generate vectors`): every line `NAME A B OUT`
// must give OUT, the bit pattern of the result in hexadecimal, or `nan` for the model's NaN.
//
// binary64 and binary32 are Rust's f64 and f32. binary16 has no stable type in Rust 1.97.1
// (`f16` is unstable), so it is a reference written here on bits: `half_to_f64` widens a
// pattern to f64 exactly, and `f64_to_half` narrows an f64 with round to nearest, ties to even.
// A binary16 operation is the f64 operation on the widened operands, narrowed (the README says
// why rounding twice is harmless there).
//
// A result matches under bit equality up to NaN, the equality of scripts/f32_results.rs applied at
// each width: the same bits when neither is a NaN, and both NaNs otherwise, whatever their bits.
// The vectors write the model's one NaN (the positive quiet NaN of the format) as `nan`; a vector
// may also give a NaN as a bit pattern, which the equality treats the same way. Per width, the
// program counts the results compared, those NaN in both, and of those the ones whose bits differ
// from the model's NaN.
//
// Usage: vectors_cpu VECTORS
// Prints `vectors: N lines, F functions, M mismatched`, one line per width in the format of
// scripts/f32_results.rs (`binaryW results: C results compared, N both NaN (D of them with
// different bits), M mismatched`), the total `NaN results: N both NaN (D of them with different
// bits)`, and the first mismatches. Exits with 0 when every line matched, 1 when one did not, and
// 2 on a usage or input error (a failing self-test of the equality included).
use std::collections::BTreeSet;

#[path = "../../scripts/f32_results.rs"]
mod f32_results;
use f32_results::Agreement;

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

/// The bit pattern of a binary16 result: its narrowing, which gives a NaN as 0x7E00.
fn half_bits(x: f64) -> u64 {
    u64::from(f64_to_half(x))
}

fn bits32(x: f32) -> u64 {
    u64::from(x.to_bits())
}

fn bits64(x: f64) -> u64 {
    x.to_bits()
}

/// The pattern is a NaN at the width (16, 32 or 64 bits): exponent all ones, significand nonzero.
fn is_nan(width: u32, w: u64) -> bool {
    let sign = 1u64 << (width - 1);
    let inf = match width {
        16 => 0x7C00,
        32 => 0x7F80_0000,
        _ => 0x7FF0_0000_0000_0000,
    };
    w & !sign & (if width == 64 { u64::MAX } else { (1u64 << width) - 1 }) > inf
}

/// The model's NaN at the width: the positive quiet NaN that `encode` gives for `Val.nan`.
fn model_nan(width: u32) -> u64 {
    match width {
        16 => 0x7E00,
        32 => 0x7FC0_0000,
        _ => 0x7FF8_0000_0000_0000,
    }
}

/// The counts at one width, under the equality of scripts/f32_results.rs at that width; at 32 bits
/// it is `f32_results::Agreement` itself.
#[derive(Default)]
struct Counts {
    compared: u64,
    nan: u64,
    nan_bits_differ: u64,
    mismatched: u64,
}

impl Counts {
    fn compare(&mut self, width: u32, got: u64, want: u64) -> bool {
        self.compared += 1;
        let (gn, wn) = (is_nan(width, got), is_nan(width, want));
        if gn && wn {
            self.nan += 1;
            self.nan_bits_differ += u64::from(got != want);
        }
        let ok = if gn || wn { gn && wn } else { got == want };
        self.mismatched += u64::from(!ok);
        ok
    }

    fn line(&self, label: &str) -> String {
        format!(
            "{label}: {} results compared, {} both NaN ({} of them with different bits), {} mismatched",
            self.compared, self.nan, self.nan_bits_differ, self.mismatched
        )
    }
}

fn f64_div(a: f64, b: f64) -> f64 {
    a / b
}

fn u64_to_f64(w: u64) -> f64 {
    w as f64
}

/// The width and the bit pattern of the result of the function `name` on the patterns `a` and
/// `b`, or `None` for an unknown function.
fn eval(name: &str, a: u64, b: u64) -> Option<(u32, u64)> {
    let (h1, h2) = (half_to_f64(a as u16), half_to_f64(b as u16));
    let (s1, s2) = (f32::from_bits(a as u32), f32::from_bits(b as u32));
    let (d1, d2) = (f64::from_bits(a), f64::from_bits(b));
    Some(match name {
        "f16_add" => (16, half_bits(h1 + h2)),
        "f16_sub" => (16, half_bits(h1 - h2)),
        "f16_mul" => (16, half_bits(h1 * h2)),
        "f16_div" => (16, half_bits(h1 / h2)),
        "f32_add" => (32, bits32(s1 + s2)),
        "f32_sub" => (32, bits32(s1 - s2)),
        "f32_mul" => (32, bits32(s1 * s2)),
        "f32_div" => (32, bits32(s1 / s2)),
        "f64_add" => (64, bits64(d1 + d2)),
        "f64_sub" => (64, bits64(d1 - d2)),
        "f64_mul" => (64, bits64(d1 * d2)),
        "f64_div" => (64, bits64(f64_div(d1, d2))),
        "f16_to_f32" => (32, bits32(h1 as f32)),
        "f16_to_f64" => (64, bits64(h1)),
        "f32_to_f64" => (64, bits64(f64::from(s1))),
        "f32_to_f16" => (16, half_bits(f64::from(s1))),
        "f64_to_f16" => (16, half_bits(d1)),
        "f64_to_f32" => (32, bits32(d1 as f32)),
        "u64_to_f64" => (64, bits64(u64_to_f64(a))),
        "u64_to_f32" => (32, bits32(a as f32)),
        _ => return None,
    })
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() != 2 {
        eprintln!("usage: vectors_cpu VECTORS");
        std::process::exit(2);
    }
    if let Err(e) = f32_results::self_test() {
        eprintln!("scripts/f32_results.rs: {e}");
        std::process::exit(2);
    }
    let text = std::fs::read_to_string(&args[1]).unwrap_or_else(|e| {
        eprintln!("cannot read {}: {e}", args[1]);
        std::process::exit(2);
    });
    let mut lines = 0u64;
    let mut mismatched = 0u64;
    let mut functions = BTreeSet::new();
    let (mut c16, mut c32, mut c64) = (Counts::default(), Agreement::default(), Counts::default());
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
        let Some((width, got)) = eval(parts[0], a, b) else {
            eprintln!("unknown function: {line}");
            std::process::exit(2);
        };
        // OUT is `nan` or exactly width/4 lowercase hex digits, so that no high bits are dropped.
        let digits = (width / 4) as usize;
        let canonical = parts[3].len() == digits && parts[3].bytes().all(|c| matches!(c, b'0'..=b'9' | b'a'..=b'f'));
        let want = if parts[3] == "nan" {
            Ok(model_nan(width))
        } else if canonical {
            u64::from_str_radix(parts[3], 16)
        } else {
            u64::from_str_radix("", 16)
        };
        let Ok(want) = want else {
            eprintln!("bad line: {line}");
            std::process::exit(2);
        };
        lines += 1;
        functions.insert(parts[0].to_string());
        let ok = match width {
            16 => c16.compare(16, got, want),
            32 => c32.compare(got as u32, want as u32),
            _ => c64.compare(64, got, want),
        };
        if !ok {
            mismatched += 1;
            if mismatched <= 10 {
                eprintln!("mismatch: {line}: Rust gives {got:0digits$x}");
            }
        }
    }
    println!("vectors: {lines} lines, {} functions, {mismatched} mismatched", functions.len());
    println!("{}", c16.line("binary16 results"));
    println!("{}", c32.line("binary32 results"));
    println!("{}", c64.line("binary64 results"));
    println!(
        "NaN results: {} both NaN ({} of them with different bits)",
        c16.nan + c32.nan + c64.nan,
        c16.nan_bits_differ + c32.nan_bits_differ + c64.nan_bits_differ
    );
    if lines == 0 {
        eprintln!("no vector lines");
        std::process::exit(2);
    }
    std::process::exit(if mismatched == 0 { 0 } else { 1 });
}
