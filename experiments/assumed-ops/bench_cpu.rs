// H8 of PREREGISTRATION.md (information only): the time of the native exp (Rust's f32::exp,
// emitted exp_native and beer_lambert) against the proven polynomial (exp_poly and
// beer_lambert_poly, the library's Evidentc.Ir.Exp.program inlined), on the CPU.
//
// Usage: bench_cpu (built by run-timing.sh with -C opt-level=3 against both libraries)
//
// Each measurement is RUNS runs over N elements in one process; prints, per measurement,
// "NAME: median M ms, least L ms, greatest G ms". exp: N arguments in [-16, 0]. channel: N
// elements of three channels each (one paper and one k per channel, a common wash and v), each
// channel one call. The results are summed and passed through black_box so that no call is
// removed. Times depend on the machine and what else runs on it; nothing compares them with a
// threshold.
use std::hint::black_box;
use std::time::Instant;

const N: usize = 1 << 22;
const RUNS: usize = 31;

fn measure(name: &str, mut f: impl FnMut() -> f32) {
    let mut ms: Vec<f64> = (0..RUNS)
        .map(|_| {
            let t = Instant::now();
            black_box(f());
            t.elapsed().as_secs_f64() * 1000.0
        })
        .collect();
    ms.sort_by(|a, b| a.partial_cmp(b).unwrap());
    println!("{name}: median {:.3} ms, least {:.3} ms, greatest {:.3} ms", ms[RUNS / 2], ms[0], ms[RUNS - 1]);
}

fn main() {
    // A fixed linear congruential sequence in [0, 1).
    let mut s = 12345u32;
    let mut next = move || {
        s = s.wrapping_mul(1_664_525).wrapping_add(1_013_904_223);
        (s >> 8) as f32 / 16_777_216.0
    };
    let xs: Vec<f32> = (0..N).map(|_| -16.0 * next()).collect();
    // paper (3 channels), wash, v, k (3 channels) per element.
    let ch: Vec<[f32; 8]> = (0..N)
        .map(|_| {
            // paper and wash in [0.25, 1), v and k in [0, 4), so v·k < 16.
            let mut e = [0.0f32; 8];
            for (i, v) in e.iter_mut().enumerate() {
                *v = if i <= 3 { 0.25 + 0.75 * next() } else { 4.0 * next() };
            }
            e
        })
        .collect();
    let xs = black_box(xs);
    let ch = black_box(ch);
    measure("exp native", || xs.iter().map(|&x| assumed_ops::exp_native(x)).sum());
    measure("exp poly", || xs.iter().map(|&x| assumed_ops_poly::exp_poly(x)).sum());
    measure("channel native", || {
        ch.iter()
            .map(|e| (0..3).map(|c| assumed_ops::beer_lambert(e[c], e[3], e[4], e[5 + c])).sum::<f32>())
            .sum()
    });
    measure("channel poly", || {
        ch.iter()
            .map(|e| (0..3).map(|c| assumed_ops_poly::beer_lambert_poly(e[c], e[3], e[4], e[5 + c])).sum::<f32>())
            .sum()
    });
}
