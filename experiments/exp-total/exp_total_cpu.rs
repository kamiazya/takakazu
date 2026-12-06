// Checks the generated exp_total (crate `exp_total`, built from the emitted out/exp_total.rs)
// against the test vectors computed from the IR's semantics (`lake exe generate vectors`: lines
// "x z", decimal bit patterns, z the IR program's value), compared under the equality of
// scripts/f32_results.rs with, in addition, no NaN of other bits (a NaN input is returned
// unchanged); then runs exp_total on every one of the 2^32 bit patterns (H11 of
// PREREGISTRATION.md) and checks each against the claims of its range, with f64::exp as the
// reference:
//   NaN                       the input's bits
//   0x42B17218..=0x7F800000   +inf (from H = 88.72283935546875 up)
//   0xC2CFF1B5..=0xFF800000   +0 (below L = -103.972076416015625)
//   |x| <= 87                 finite, |z - e^x| <= 6u e^x            (ExpTotal.Bound.error_normal)
//   87 < x < H                finite, |z - e^x| <= 13.0001u e^x      (ExpTotal.Bound.error_upper)
//   L <= x < -87              finite, z >= 0, |z - e^x| <= 13.0001u e^x + 2^-150
//                                                                    (ExpTotal.Bound.error_lower)
// u = 2^-24, each bound plus 2^-40 e^x for the reference f64::exp, whose precision the standard
// library does not specify.
//
// Usage: exp_total_cpu VECTORS_FILE     the vectors, then the exhaustive run
//        exp_total_cpu --exhaustive-only the exhaustive run only (for the negative controls,
//                                        mutated copies of the emitted function)
// Exit code 0 if every check passed, 1 if one failed, 2 on a usage or input error.
use std::process::exit;
use std::thread;

use exp_total::exp_total;

#[path = "../../scripts/f32_results.rs"]
mod f32_results;
use f32_results::Agreement;

const H: u32 = 0x42B1_7218;
const NEG_L: u32 = 0xC2CF_F1B4;
const MAG_87: u32 = 0x42AE_0000;

fn read(path: &str) -> Vec<(u32, u32)> {
    let text = std::fs::read_to_string(path).unwrap_or_else(|e| {
        eprintln!("cannot read {path}: {e}");
        exit(2);
    });
    let rows: Vec<(u32, u32)> = text
        .lines()
        .map(|line| {
            let w: Vec<u32> = line
                .split_whitespace()
                .map(|w| {
                    w.parse().unwrap_or_else(|_| {
                        eprintln!("{path}: not a u32: {w}");
                        exit(2);
                    })
                })
                .collect();
            if w.len() != 2 {
                eprintln!("{path}: expected 2 fields: {line}");
                exit(2);
            }
            (w[0], w[1])
        })
        .collect();
    if rows.is_empty() {
        eprintln!("{path}: no vectors");
        exit(2);
    }
    rows
}

/// The ranges of H11, in the order of the report.
const NAMES: [&str; 6] = ["nan", "inf", "zero", "normal", "upper", "lower"];

fn range_of(b: u32) -> usize {
    let mag = b & 0x7FFF_FFFF;
    let neg = b >> 31 == 1;
    if mag > 0x7F80_0000 {
        0
    } else if !neg && b >= H {
        1
    } else if neg && b > NEG_L {
        2
    } else if mag <= MAG_87 {
        3
    } else if !neg {
        4
    } else {
        5
    }
}

#[derive(Clone, Copy, Default)]
struct Tally {
    count: u64,
    outside: u64,
    worst: f64,
    at: u32,
    first: Option<u32>,
}

/// Each range's tally on the bit patterns `lo..=hi`.
fn run(lo: u32, hi: u32) -> [Tally; 6] {
    let u = (-24f64).exp2();
    let margin = (-40f64).exp2();
    let tiny = (-150f64).exp2();
    let mut t = [Tally::default(); 6];
    let mut b = lo;
    loop {
        let x = f32::from_bits(b);
        let z = exp_total(x);
        let k = range_of(b);
        let ok = match k {
            0 => z.to_bits() == b,
            1 => z.to_bits() == 0x7F80_0000,
            2 => z.to_bits() == 0,
            _ => {
                let r = f64::from(x).exp();
                let d = (f64::from(z) - r).abs();
                let rel = d / r;
                if z.is_finite() && rel > t[k].worst {
                    t[k].worst = rel;
                    t[k].at = b;
                }
                let c = if k == 3 { 6.0 } else { 13.0001 };
                let extra = if k == 5 { tiny } else { 0.0 };
                z.is_finite() && (k != 5 || z >= 0.0) && d <= (c * u + margin) * r + extra
            }
        };
        t[k].count += 1;
        if !ok {
            t[k].outside += 1;
            if t[k].first.is_none() {
                t[k].first = Some(b);
            }
        }
        if b == hi {
            break;
        }
        b += 1;
    }
    for x in t.iter_mut() {
        x.worst /= u;
    }
    t
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let vectors = match args.as_slice() {
        [_, flag] if flag == "--exhaustive-only" => None,
        [_, path] => Some(path.clone()),
        _ => {
            eprintln!("usage: exp_total_cpu (VECTORS_FILE | --exhaustive-only)");
            exit(2);
        }
    };
    if let Err(e) = f32_results::self_test() {
        eprintln!("scripts/f32_results.rs: {e}");
        exit(2);
    }

    if let Some(path) = vectors {
        let mut agree = Agreement::default();
        let mut nan_other = 0u64;
        for (x, want) in read(&path) {
            let z = exp_total(f32::from_bits(x)).to_bits();
            if !agree.compare(z, want) && agree.mismatched <= 5 {
                println!("mismatch: x={x:#010x}: Rust {z:#010x}, Lean {want:#010x}");
            }
            if z != want && f32::from_bits(z).is_nan() {
                nan_other += 1;
            }
        }
        println!("{}", agree.line("vectors"));
        if agree.mismatched > 0 || nan_other > 0 {
            println!("vectors: {nan_other} NaN results with other bits");
            exit(1);
        }
        println!("vectors matched by the compiled Rust exp_total: {}", agree.compared);
    }

    // Every bit pattern, split among threads.
    let threads = thread::available_parallelism().map_or(4, |n| n.get()) as u64;
    let span = (1u64 << 32) / threads;
    let handles: Vec<_> = (0..threads)
        .map(|i| {
            let lo = (i * span) as u32;
            let hi = if i + 1 == threads { u32::MAX } else { ((i + 1) * span - 1) as u32 };
            thread::spawn(move || run(lo, hi))
        })
        .collect();
    let mut total = [Tally::default(); 6];
    for h in handles {
        let t = h.join().unwrap_or_else(|_| {
            eprintln!("a thread of the exhaustive run panicked");
            exit(2);
        });
        for k in 0..6 {
            total[k].count += t[k].count;
            total[k].outside += t[k].outside;
            if t[k].worst > total[k].worst {
                total[k].worst = t[k].worst;
                total[k].at = t[k].at;
            }
            if total[k].first.is_none() {
                total[k].first = t[k].first;
            }
        }
    }
    let mut outside = 0u64;
    let mut count = 0u64;
    for k in 0..6 {
        let t = total[k];
        count += t.count;
        outside += t.outside;
        if let Some(b) = t.first {
            let x = f32::from_bits(b);
            println!("{}: first outside: x={b:#010x}: {:e} against {:e}", NAMES[k], exp_total(x), f64::from(x).exp());
        }
        if k < 3 {
            println!("{}: {} inputs, {} outside", NAMES[k], t.count, t.outside);
        } else {
            println!(
                "{}: {} inputs, {} outside, largest relative error {:.4} u at x={:#010x}",
                NAMES[k], t.count, t.outside, t.worst, t.at
            );
        }
    }
    println!("exhaustive: {count} inputs, {outside} outside");
    if outside > 0 {
        exit(1);
    }
}
