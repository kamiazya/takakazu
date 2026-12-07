// The timing run of the experiment f32-array-program (H6, H7; section 7.3 of
// PREREGISTRATION.md). Hand-written, no crates. Linked with the generated library crate
// (`--extern f32_array_program=...`); every variant is called through
// `std::hint::black_box(f as fn(..) -> ..)`, so that the call is indirect and not inlined.
//
// Inputs: 4096 colours, linear sRGB in [0, 1), from xorshift32 (13, 17, 5) with the seed
// 0x2545F491, each component `(x >> 8) as f32 * 2^-24`; for the roots alone, `l`, `m`, `s` of
// the same colours, computed once before timing. Each run calls one variant on every colour,
// with the inputs through `black_box`, into an array that is read after the run. Three warm-up
// runs per variant, then 31 timed runs per variant, interleaved, in one process. Time per colour
// is the run time / 4096. The quartiles are the 8th and 24th of the 31 sorted times.
//
// Prints, per variant, the summary and the 31 times (ns per colour), then the ratios of section
// 5 with the evaluation of each prediction, and the "done when" item 3 as evidence (restated)
// and for information (original). Usage: bench_oklab
use f32_array_program as g;
use std::hint::black_box;
use std::time::Instant;

type F3 = fn(f32, f32, f32) -> [f32; 3];
type F1 = fn(f32, f32, f32) -> f32;
const N: usize = 4096;
const WARMUP: usize = 3;
const RUNS: usize = 31;

fn xorshift(s: &mut u32) -> u32 {
    *s ^= *s << 13;
    *s ^= *s >> 17;
    *s ^= *s << 5;
    *s
}

fn lms(r: f32, g: f32, b: f32) -> [f32; 3] {
    [
        0.4122214708 * r + 0.5363325363 * g + 0.0514459929 * b,
        0.2119034982 * r + 0.6806995451 * g + 0.1073969566 * b,
        0.0883024619 * r + 0.2817188376 * g + 0.6299787005 * b,
    ]
}

/// The reference of the issue: the same matrices, `powf(1.0 / 3.0)` for the cube roots, written
/// once. It computes another function than the stand-in and is not bit-compared.
fn reference(r: f32, g: f32, b: f32) -> [f32; 3] {
    let [l, m, s] = lms(r, g, b);
    let (l, m, s) = (l.powf(1.0 / 3.0), m.powf(1.0 / 3.0), s.powf(1.0 / 3.0));
    [
        0.2104542553 * l + 0.7936177850 * m - 0.0040720468 * s,
        1.9779984951 * l - 2.4285922050 * m + 0.4505937099 * s,
        0.0259040371 * l + 0.7827717662 * m - 0.8086757660 * s,
    ]
}

fn run3(f: F3, ins: &[[f32; 3]], out: &mut [[f32; 3]]) {
    let f = black_box(f);
    for (o, i) in out.iter_mut().zip(ins) {
        *o = f(black_box(i[0]), black_box(i[1]), black_box(i[2]));
    }
}

/// S: the three single-result functions called in turn.
fn run_s(ins: &[[f32; 3]], out: &mut [[f32; 3]]) {
    let (fl, fa, fb) =
        (black_box(g::oklab_l as F1), black_box(g::oklab_a as F1), black_box(g::oklab_b as F1));
    for (o, i) in out.iter_mut().zip(ins) {
        let (r, gr, b) = (black_box(i[0]), black_box(i[1]), black_box(i[2]));
        *o = [fl(r, gr, b), fa(r, gr, b), fb(r, gr, b)];
    }
}

fn stats(t: &[f64]) -> (f64, f64, f64, f64, f64) {
    let mut s = t.to_vec();
    s.sort_by(|a, b| a.partial_cmp(b).unwrap());
    (s[15], s[0], s[7], s[23], s[30])
}

fn main() {
    let mut seed = 0x2545F491u32;
    let mut unit = || (xorshift(&mut seed) >> 8) as f32 * (1.0 / 16777216.0);
    let colours: Vec<[f32; 3]> = (0..N).map(|_| [unit(), unit(), unit()]).collect();
    let lms_in: Vec<[f32; 3]> = colours.iter().map(|c| lms(c[0], c[1], c[2])).collect();
    let names = ["S", "reference", "roots alone", "R", "D", "R rewritten", "D rewritten", "D0"];
    let arrays: [F3; 6] = [reference, g::roots, g::oklab_r, g::oklab_d, g::oklab_r_rw, g::oklab_d_rw];
    let mut times = vec![Vec::new(); names.len()];
    let mut out = vec![[0f32; 3]; N];
    let mut check = 0u32;
    for rep in 0..WARMUP + RUNS {
        for (k, t) in times.iter_mut().enumerate() {
            let start = Instant::now();
            match k {
                0 => run_s(&colours, &mut out),
                2 => run3(arrays[1], &lms_in, &mut out),
                7 => run3(g::oklab_d0, &colours, &mut out),
                _ => run3(arrays[if k == 1 { 0 } else { k - 1 }], &colours, &mut out),
            }
            let ns = start.elapsed().as_nanos() as f64 / N as f64;
            check = out.iter().fold(check, |c, o| c ^ o[0].to_bits() ^ o[1].to_bits() ^ o[2].to_bits());
            if rep >= WARMUP {
                t.push(ns);
            }
        }
    }
    black_box(check);
    let mut med = Vec::new();
    for (name, t) in names.iter().zip(&times) {
        let (m, lo, q1, q3, hi) = stats(t);
        med.push(m);
        println!("{name}: median {m:.3} ns, least {lo:.3} ns, first quartile {q1:.3} ns, third quartile {q3:.3} ns, greatest {hi:.3} ns");
        let all: Vec<String> = t.iter().map(|x| format!("{x:.3}")).collect();
        println!("{name} times: {}", all.join(" "));
    }
    let (s, refr, roots, r, d, rw, dw, d0) = (med[0], med[1], med[2], med[3], med[4], med[5], med[6], med[7]);
    let verdict = |x: f64, lo: f64, hi: f64, miss_lo: f64, miss_hi: f64| {
        if x < miss_lo || x > miss_hi {
            "missed"
        } else if x >= lo && x <= hi {
            "within the predicted range"
        } else {
            "outside the predicted range, not missed"
        }
    };
    let ratios = [
        ("(a) R rewritten / D0", rw / d0, verdict(rw / d0, 0.95, 1.05, 0.90, 1.10)),
        ("(a) D rewritten / D0", dw / d0, verdict(dw / d0, 0.95, 1.05, 0.90, 1.10)),
        ("(b) S / R rewritten", s / rw, verdict(s / rw, 2.3, 3.2, 2.0, f64::INFINITY)),
        ("(c) R rewritten / roots alone", rw / roots, verdict(rw / roots, 1.0, 1.5, 0.95, 1.7)),
        ("(H7) R / R rewritten", r / rw, verdict(r / rw, 0.90, 1.10, 0.0, 1.10)),
        ("(H7) D / D rewritten", d / dw, verdict(d / dw, 0.90, 1.10, 0.0, 1.10)),
    ];
    for (what, x, v) in ratios {
        println!("ratio {what}: {x:.3}, {v}");
    }
    println!("done item 3 restated (evidence, not judged): R rewritten / (1.2 x roots alone) {:.3}, D rewritten / (1.2 x roots alone) {:.3}",
        rw / (1.2 * roots), dw / (1.2 * roots));
    println!("done item 3 original (information only, not judged): R rewritten / reference {:.3}", rw / refr);
}
