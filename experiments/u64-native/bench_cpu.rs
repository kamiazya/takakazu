// Times the generated Rust functions of the three kernels against the same functions written
// by hand with u64, as pre-registered in README.md (phase 1) and PREREGISTRATION.md (phase 2).
// The generated files are modules of this crate (#[path]), so the generated and the
// hand-written functions are compiled under the same inlining conditions. Run by bench.sh, by
// hand.
//
// For each kernel and each implementation, one run calls the function on 2^22 inputs, cycling
// through 4096 states of a SplitMix64 sequence, each input read through black_box and each
// result passed to it, and divides the time of std::time::Instant by 2^22. Each implementation
// has one untimed run, then 31 timed runs, interleaved across the implementations of the
// kernel. It prints, for each, the median, the least and the greatest time per call (ns), and
// for each kernel the ratios of the medians.
//
// Usage: bench_cpu. Exit code 0 when the hand-written functions equal the generated ones on
// the inputs, 1 otherwise.
use std::hint::black_box;
use std::process::exit;
use std::time::Instant;

#[allow(dead_code)]
#[path = "out/u64_native.rs"]
mod native;
#[allow(dead_code)]
#[path = "out/u64_pairs.rs"]
mod pairs;

const CALLS: usize = 1 << 22;
const RUNS: usize = 31;
const GAMMA: u64 = 0x9e37_79b9_7f4a_7c15;

/// SplitMix64's mix, written by hand from the reference C code.
fn mix64(mut z: u64) -> u64 {
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}

/// The first two SplitMix64 outputs from the state s, written by hand.
fn seed(s: u64) -> [u64; 2] {
    let x = s.wrapping_add(GAMMA);
    let y = x.wrapping_add(GAMMA);
    [mix64(x), mix64(y)]
}

/// The xorshift64 step, written by hand in the form of PREREGISTRATION.md, section 6.
fn xorshift64_step(mut x: u64) -> u64 { x ^= x << 13; x ^= x >> 7; x ^= x << 17; x }

fn run<R, F: Fn(u64) -> R>(f: &F, inputs: &[u64]) -> f64 {
    let t = Instant::now();
    for i in 0..CALLS {
        black_box(f(black_box(inputs[i & (inputs.len() - 1)])));
    }
    t.elapsed().as_nanos() as f64 / CALLS as f64
}

fn stats(mut v: Vec<f64>) -> (f64, f64, f64) {
    v.sort_by(|a, b| a.partial_cmp(b).unwrap());
    (v[v.len() / 2], v[0], v[v.len() - 1])
}

/// Times the three implementations of one kernel (native, pairs, hand), interleaved, and
/// prints one line per implementation and the ratios of the medians to the hand-written one.
/// Each implementation is a type parameter, so every call is static and may be inlined.
fn kernel<R1, R2, R3, F1, F2, F3>(name: &str, native: F1, pairs: F2, hand: F3, inputs: &[u64])
where
    F1: Fn(u64) -> R1,
    F2: Fn(u64) -> R2,
    F3: Fn(u64) -> R3,
{
    let mut times: [Vec<f64>; 3] = [Vec::new(), Vec::new(), Vec::new()];
    run(&native, inputs);
    run(&pairs, inputs);
    run(&hand, inputs);
    for _ in 0..RUNS {
        times[0].push(run(&native, inputs));
        times[1].push(run(&pairs, inputs));
        times[2].push(run(&hand, inputs));
    }
    let mut medians = [0.0; 3];
    for (k, label) in ["native", "pairs", "hand"].iter().enumerate() {
        let (med, lo, hi) = stats(times[k].clone());
        medians[k] = med;
        println!("time {name} {label}: median {med:.3} ns, least {lo:.3} ns, greatest {hi:.3} ns");
    }
    println!("ratio {name} native/hand: {:.2}", medians[0] / medians[2]);
    println!("ratio {name} pairs/hand: {:.2}", medians[1] / medians[2]);
}

fn main() {
    let mut s = 0u64;
    let inputs: Vec<u64> = (0..4096).map(|_| {
        s = s.wrapping_add(GAMMA);
        mix64(s)
    }).collect();
    for &x in &inputs {
        let (h, l) = ((x >> 32) as u32, x as u32);
        let p = pairs::splitmix64_mix(h, l);
        let q = pairs::splitmix64_seed(h, l);
        let r = pairs::xorshift64_step(h, l);
        let ok = native::splitmix64_mix(x) == [mix64(x)]
            && native::splitmix64_seed(x) == seed(x)
            && ((p[0] as u64) << 32 | p[1] as u64) == mix64(x)
            && [(q[0] as u64) << 32 | q[1] as u64, (q[2] as u64) << 32 | q[3] as u64] == seed(x)
            && native::xorshift64_step(x) == [xorshift64_step(x)]
            && ((r[0] as u64) << 32 | r[1] as u64) == xorshift64_step(x);
        if !ok {
            println!("the generated and the hand-written functions differ on {x:#x}");
            exit(1);
        }
    }
    println!("inputs: {} states, generated equal to hand-written on each", inputs.len());
    println!("calls per run: {CALLS}, timed runs: {RUNS}");

    let mut identity = Vec::new();
    run(&|x: u64| x, &inputs);
    for _ in 0..RUNS {
        identity.push(run(&|x: u64| x, &inputs));
    }
    let (med, lo, hi) = stats(identity);
    println!("time identity: median {med:.3} ns, least {lo:.3} ns, greatest {hi:.3} ns");
    kernel(
        "mix",
        |x: u64| native::splitmix64_mix(x)[0],
        |x: u64| {
            let w = pairs::splitmix64_mix((x >> 32) as u32, x as u32);
            (w[0] as u64) << 32 | w[1] as u64
        },
        mix64,
        &inputs,
    );
    kernel(
        "seed",
        native::splitmix64_seed,
        |x: u64| {
            let w = pairs::splitmix64_seed((x >> 32) as u32, x as u32);
            [(w[0] as u64) << 32 | w[1] as u64, (w[2] as u64) << 32 | w[3] as u64]
        },
        seed,
        &inputs,
    );
    kernel(
        "xorshift",
        |x: u64| native::xorshift64_step(x)[0],
        |x: u64| {
            let w = pairs::xorshift64_step((x >> 32) as u32, x as u32);
            (w[0] as u64) << 32 | w[1] as u64
        },
        xorshift64_step,
        &inputs,
    );
}
