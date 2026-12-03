// Compares the hand-written Rust prototype (prototype/conversions.rs) with the vectors that the
// Lean model of experiments/conversions prints (`lake exe generate vectors`): every line
// `NAME IN OUT` must give OUT, an eight-digit hexadecimal word or `none`.
//
// Usage: vectors_cpu VECTORS
// Prints `vectors: N lines, F functions, M mismatched` and the first mismatches, and exits with
// 0 when every line matched, 1 when one did not, and 2 on a usage or input error.
use conversions::*;
use std::collections::BTreeSet;

fn eval(name: &str, w: u32) -> Option<Option<u32>> {
    let some = |v: u32| Some(Some(v));
    match name {
        "u8_to_u32" => some(u8_to_u32(w)),
        "u16_to_u32" => some(u16_to_u32(w)),
        "i8_to_i32" => some(i8_to_i32(w)),
        "i16_to_i32" => some(i16_to_i32(w)),
        "u32_to_u16_wrapping" => some(u32_to_u16_wrapping(w)),
        "u32_to_u16_saturating" => some(u32_to_u16_saturating(w)),
        "u32_to_u16_checked" => Some(u32_to_u16_checked(w)),
        "u32_to_u8_wrapping" => some(u32_to_u8_wrapping(w)),
        "u32_to_u8_saturating" => some(u32_to_u8_saturating(w)),
        "u32_to_u8_checked" => Some(u32_to_u8_checked(w)),
        "i32_to_i16_wrapping" => some(i32_to_i16_wrapping(w)),
        "i32_to_i16_saturating" => some(i32_to_i16_saturating(w)),
        "i32_to_i16_checked" => Some(i32_to_i16_checked(w)),
        "u32_to_f32" => some(u32_to_f32(w)),
        "i32_to_f32" => some(i32_to_f32(w)),
        "f32_to_i32_as" => some(f32_to_i32_as(w)),
        "f32_to_u32_as" => some(f32_to_u32_as(w)),
        "f32_to_i32_checked" => Some(f32_to_i32_checked(w)),
        "f32_to_u32_checked" => Some(f32_to_u32_checked(w)),
        "f32_to_i32_wgsl" => Some(f32_to_i32_wgsl(w)),
        "f32_to_u32_wgsl" => Some(f32_to_u32_wgsl(w)),
        "f32_bits_roundtrip" => some(f32_bits_roundtrip(w)),
        "i16_to_fix" => some(i16_to_fix(w)),
        "q8_8_to_fix" => some(q8_8_to_fix(w)),
        "fix_floor" => some(fix_floor(w)),
        "fix_to_f32" => some(fix_to_f32(w)),
        "f32_to_fix_checked" => Some(f32_to_fix_checked(w)),
        "f32_to_fix_saturating" => some(f32_to_fix_saturating(w)),
        _ => None,
    }
}

fn show(v: Option<u32>) -> String {
    match v {
        Some(x) => format!("{x:08x}"),
        None => "none".to_string(),
    }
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
    let (mut lines, mut mismatched) = (0u64, 0u64);
    let mut names = BTreeSet::new();
    for line in text.lines() {
        let parts: Vec<&str> = line.split(' ').collect();
        let parsed = match parts.as_slice() {
            [name, input, out] => u32::from_str_radix(input, 16).ok().map(|w| (*name, w, *out)),
            _ => None,
        };
        let Some((name, w, out)) = parsed else {
            eprintln!("malformed line: {line}");
            std::process::exit(2);
        };
        let Some(got) = eval(name, w) else {
            eprintln!("unknown function: {name}");
            std::process::exit(2);
        };
        names.insert(name.to_string());
        lines += 1;
        if show(got) != out {
            mismatched += 1;
            if mismatched <= 5 {
                println!("mismatch: {name} {w:08x}: expected {out}, prototype {}", show(got));
            }
        }
    }
    println!("vectors: {lines} lines, {} functions, {mismatched} mismatched", names.len());
    std::process::exit(if mismatched == 0 && lines > 0 { 0 } else { 1 });
}
