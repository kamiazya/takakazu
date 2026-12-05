// Compares two builds of sin_f32 and cos_f32 bit for bit on every f32 value x with |x| <= pi:
// the emitted functions (crate `sincos_f32`) and a mutant of them (crate `sincos_mutant`, built
// from `lake exe generate rust-sincos-mutant NAME`), under the equality of scripts/f32_results.rs.
// check.sh runs it on the mutant without the third part of the Cody-Waite split, which is
// predicted to give the same bits on the whole domain (an equivalent mutant there).
//
// It first runs the self-test of scripts/f32_results.rs and a positive control (a result with
// its last bit changed must be reported as a mismatch).
//
// Usage: sincos_same. Exit code 0 if every result agrees, 1 otherwise, 2 if a control fails.
use std::process::exit;

#[path = "../../scripts/f32_results.rs"]
mod f32_results;
use f32_results::Agreement;

const MAX_BITS: u32 = 0x4049_0FDA;

fn main() {
    if let Err(e) = f32_results::self_test() {
        eprintln!("scripts/f32_results.rs: {e}");
        exit(2);
    }
    // Positive control: the comparison reports a difference of one unit in the last place.
    let mut control = Agreement::default();
    let one = sincos_f32::sin_f32(1.0).to_bits();
    if control.compare(sincos_mutant::sin_f32(1.0).to_bits() ^ 1, one) || control.mismatched != 1 {
        eprintln!("control: a result changed in its last bit was not reported as a mismatch");
        exit(2);
    }
    println!("control: a result changed in its last bit is reported as a mismatch");
    // The patterns 0..=MAX_BITS with either sign, split among threads; the counts are merged.
    let n = (u64::from(MAX_BITS) + 1) * 2;
    let threads = std::thread::available_parallelism().map_or(1, |p| p.get()) as u64;
    let parts: Vec<(Agreement, Agreement)> = std::thread::scope(|scope| {
        let handles: Vec<_> = (0..threads)
            .map(|t| {
                scope.spawn(move || {
                    let (mut s, mut c) = (Agreement::default(), Agreement::default());
                    for i in (n * t / threads)..(n * (t + 1) / threads) {
                        let sign = if i % 2 == 0 { 0 } else { 0x8000_0000u32 };
                        let x = f32::from_bits(sign | (i / 2) as u32);
                        if !s.compare(sincos_mutant::sin_f32(x).to_bits(), sincos_f32::sin_f32(x).to_bits())
                            && s.mismatched <= 3
                        {
                            println!("sin differs: x={:#010x}", x.to_bits());
                        }
                        if !c.compare(sincos_mutant::cos_f32(x).to_bits(), sincos_f32::cos_f32(x).to_bits())
                            && c.mismatched <= 3
                        {
                            println!("cos differs: x={:#010x}", x.to_bits());
                        }
                    }
                    (s, c)
                })
            })
            .collect();
        handles.into_iter().map(|h| h.join().expect("a thread of the comparison panicked")).collect()
    });
    let (mut s, mut c) = (Agreement::default(), Agreement::default());
    for (ps, pc) in parts {
        for (total, part) in [(&mut s, ps), (&mut c, pc)] {
            total.compared += part.compared;
            total.nan += part.nan;
            total.nan_bits_differ += part.nan_bits_differ;
            total.mismatched += part.mismatched;
        }
    }
    println!("{}", s.line("same sin"));
    println!("{}", c.line("same cos"));
    if s.mismatched > 0 || c.mismatched > 0 {
        exit(1);
    }
}
