//! The Rust check of f32-mix-smoothstep (PREREGISTRATION.md section 7), written by hand, no crates.
//!
//! H4: the printed `mix_of` and `smoothstep_of` (crate `mix_smoothstep`, from `lake exe generate
//! rust`) against a hand-written Rust of the same formulas in f32, by bits; a NaN on both sides
//! is accepted whatever its bits, and counted. H5: the printed functions against two common
//! alternatives, `a + t * (b - a)` and `u * (u * (3 - 2u))`, counting the inputs where they
//! differ (by bits, two NaNs counted equal).
//!
//! Usage: check_mix_smoothstep [--mutant]. With `--mutant`, the hand-written formulas are
//! replaced by the alternatives, and the H4 comparison must then fail (a negative control).
//! Exit code 0 when no H4 input differs, 1 otherwise.

use mix_smoothstep::{mix_of, smoothstep_of};

fn clamp01(v: f32) -> f32 {
    // As Evidentc.Ir.FExpr.clamp: hi if hi < v, otherwise lo if v < lo, otherwise v.
    if 1.0 < v {
        1.0
    } else if v < 0.0 {
        0.0
    } else {
        v
    }
}

fn mix_ref(a: f32, b: f32, t: f32) -> f32 {
    a * (1.0 - t) + b * t
}

fn mix_alt(a: f32, b: f32, t: f32) -> f32 {
    a + t * (b - a)
}

fn smooth_ref(lo: f32, hi: f32, x: f32) -> f32 {
    let u = clamp01((x - lo) / (hi - lo));
    u * u * (3.0 - 2.0 * u)
}

fn smooth_alt(lo: f32, hi: f32, x: f32) -> f32 {
    let u = clamp01((x - lo) / (hi - lo));
    u * (u * (3.0 - 2.0 * u))
}

/// Equal bits, or both NaN.
fn same(x: f32, y: f32) -> bool {
    x.to_bits() == y.to_bits() || (x.is_nan() && y.is_nan())
}

#[derive(Default)]
struct Count {
    inputs: u32,
    differ: u32,
    nan: u32,
    nan_differ: u32,
    alt_differ: u32,
}

impl Count {
    fn add(&mut self, got: f32, want: f32, alt: f32, what: &str, args: [f32; 3]) {
        self.inputs += 1;
        if !same(got, want) {
            self.differ += 1;
            if self.differ <= 5 {
                println!("{what} differs on {args:?}: printed {:#010x}, hand-written {:#010x}",
                    got.to_bits(), want.to_bits());
            }
        } else if got.is_nan() {
            self.nan += 1;
            if got.to_bits() != want.to_bits() {
                self.nan_differ += 1;
            }
        }
        if !same(got, alt) {
            self.alt_differ += 1;
            if self.alt_differ == 1 {
                println!("{what}: first input where the alternative differs: {args:?}, printed {:#010x}, alternative {:#010x}",
                    got.to_bits(), alt.to_bits());
            }
        }
    }

    fn report(&self, what: &str, alt: &str) {
        println!("{what}: {} inputs, {} differ from the hand-written formula, {} both NaN ({} of them with different bits)",
            self.inputs, self.differ, self.nan, self.nan_differ);
        println!("{what} differs from {alt} on {} of {} inputs", self.alt_differ, self.inputs);
    }
}

fn main() {
    let mutant = match std::env::args().nth(1).as_deref() {
        None => false,
        Some("--mutant") => true,
        Some(_) => {
            eprintln!("usage: check_mix_smoothstep [--mutant]");
            std::process::exit(2);
        }
    };
    let mix_set = [0.0, -0.0, 1.0, -1.0, 0.5, 0.1, 2.0, f32::MAX, f32::INFINITY, f32::NEG_INFINITY, f32::NAN];
    let bound_set = [0.0, -0.0, 1.0, -1.0, 0.5, 2.0, f32::NAN];
    let mut x_set = bound_set.to_vec();
    x_set.extend([0.25, 0.75, 1.5, -0.5, f32::INFINITY, f32::NEG_INFINITY]);
    assert!(f32::NAN.to_bits() == 0x7FC0_0000, "the NaN of the inputs is the quiet NaN 0x7FC00000");

    let mut m = Count::default();
    for &a in &mix_set {
        for &b in &mix_set {
            for &t in &mix_set {
                let want = if mutant { mix_alt(a, b, t) } else { mix_ref(a, b, t) };
                m.add(mix_of(a, b, t), want, mix_alt(a, b, t), "mix", [a, b, t]);
            }
        }
    }
    let mut s = Count::default();
    for &lo in &bound_set {
        for &hi in &bound_set {
            for &x in &x_set {
                let want = if mutant { smooth_alt(lo, hi, x) } else { smooth_ref(lo, hi, x) };
                s.add(smoothstep_of(lo, hi, x), want, smooth_alt(lo, hi, x), "smoothstep", [lo, hi, x]);
            }
        }
    }
    m.report("mix", "a + t * (b - a)");
    s.report("smoothstep", "u * (u * (3 - 2u))");
    std::process::exit(if m.differ + s.differ == 0 { 0 } else { 1 });
}
