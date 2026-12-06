// The check of a realization of exp against a stated bound, shared by sweep_cpu.rs (Rust's
// f32::exp, through the emitted exp_native) and gpu/src/main.rs (WGSL's exp on a Vulkan driver).
//
// The reference is e^x computed in f64 by Rust's f64::exp, whose precision Rust does not
// specify; check_reference.py compares it with e^x computed by Python's decimal module at 60
// significant digits on a stratified sample and requires agreement within 2^-50 relative. A
// result is classified against its bound only when the reference is farther than MARGIN_ULP from
// the boundary; closer results are counted as undecided (and written out for a check with the
// decimal reference).
//
// A bound in ULP uses WGSL's ULP (§ 15.7.4): the distance between the two finite f32 values
// around the exact result, and for a result that is an f32 value the smaller distance to its
// neighbours. The Lean contracts read a ULP as at most 2^-23·e^x (AssumedOps.Bound), so the
// relative form is checked too.

// Each user (the CPU sweep, the GPU host) uses a part of this module.
#![allow(dead_code)]

/// The domain of the contracts: finite x with |x| <= 87.
pub fn in_domain(x: u32) -> bool {
    x & 0x7fff_ffff <= 0x42ae_0000
}

/// The magnitude of the uncertainty of the classification, in ULP.
pub const MARGIN_ULP: f64 = 1.0 / 1_048_576.0;

/// WGSL's ULP of a positive real t in the normal range of f32.
pub fn ulp(t: f64) -> f64 {
    let f = t as f32;
    let fd = f as f64;
    let up = |v: f32| f32::from_bits(v.to_bits() + 1) as f64;
    let down = |v: f32| f32::from_bits(v.to_bits() - 1) as f64;
    if fd == t {
        (up(f) - fd).min(fd - down(f))
    } else if fd < t {
        up(f) - fd
    } else {
        fd - down(f)
    }
}

/// A stated bound: `base + slope·|x|` ULP of e^x, and its relative form `2·(base + slope·|x|)·u`.
#[derive(Clone, Copy)]
pub struct Bound {
    pub base: f64,
    pub slope: f64,
}

pub const RUST: Bound = Bound { base: 1.0, slope: 0.0 };
pub const WGSL: Bound = Bound { base: 3.0, slope: 2.0 };

impl Bound {
    pub fn ulps(&self, x: f32) -> f64 {
        self.base + self.slope * (x as f64).abs()
    }
}

/// What a set of results gave.
#[derive(Default, Clone)]
pub struct Tally {
    pub items: u64,
    pub violations: u64,
    pub undecided: u64,
    pub relative_violations: u64,
    pub not_nearest: u64,
    pub max_ulp: f64,
    pub max_ulp_x: u32,
    pub max_ratio: f64,
    pub max_ratio_x: u32,
    pub first_violations: Vec<(u32, u32)>,
    pub undecided_inputs: Vec<(u32, u32)>,
}

impl Tally {
    /// Classifies the result `z` (bits) of exp at `x` (bits, in the domain) against `bound`.
    pub fn add(&mut self, x: u32, z: u32, bound: Bound) {
        let xf = f32::from_bits(x);
        let zf = f32::from_bits(z);
        let t = (xf as f64).exp();
        let u = 2f64.powi(-24);
        self.items += 1;
        if (t as f32).to_bits() != z {
            self.not_nearest += 1;
        }
        let b = bound.ulps(xf);
        if !zf.is_finite() {
            self.violations += 1;
            if self.first_violations.len() < 5 {
                self.first_violations.push((x, z));
            }
            return;
        }
        let err = ((zf as f64) - t).abs();
        let e_ulp = err / ulp(t);
        if (e_ulp - b).abs() <= MARGIN_ULP {
            self.undecided += 1;
            if self.undecided_inputs.len() < 1000 {
                self.undecided_inputs.push((x, z));
            }
        } else if e_ulp > b {
            self.violations += 1;
            if self.first_violations.len() < 5 {
                self.first_violations.push((x, z));
            }
        }
        if err > 2.0 * b * u * t {
            self.relative_violations += 1;
        }
        if e_ulp > self.max_ulp {
            self.max_ulp = e_ulp;
            self.max_ulp_x = x;
        }
        if e_ulp / b > self.max_ratio {
            self.max_ratio = e_ulp / b;
            self.max_ratio_x = x;
        }
    }

    pub fn merge(&mut self, o: &Tally) {
        self.items += o.items;
        self.violations += o.violations;
        self.undecided += o.undecided;
        self.relative_violations += o.relative_violations;
        self.not_nearest += o.not_nearest;
        if o.max_ulp > self.max_ulp {
            self.max_ulp = o.max_ulp;
            self.max_ulp_x = o.max_ulp_x;
        }
        if o.max_ratio > self.max_ratio {
            self.max_ratio = o.max_ratio;
            self.max_ratio_x = o.max_ratio_x;
        }
        for v in &o.first_violations {
            if self.first_violations.len() < 5 {
                self.first_violations.push(*v);
            }
        }
        for v in &o.undecided_inputs {
            if self.undecided_inputs.len() < 1000 {
                self.undecided_inputs.push(*v);
            }
        }
    }

    /// One line: `LABEL: N inputs, V outside the bound, U undecided, R outside the relative
    /// form, C not the nearest f32, largest error E ULP at x X, largest error/bound Q at x Y`.
    pub fn line(&self, label: &str) -> String {
        format!(
            "{label}: {} inputs, {} outside the bound, {} undecided, {} outside the relative form, {} not the nearest f32, largest error {:.4} ULP at x {:08x}, largest error/bound {:.4} at x {:08x}",
            self.items,
            self.violations,
            self.undecided,
            self.relative_violations,
            self.not_nearest,
            self.max_ulp,
            self.max_ulp_x,
            self.max_ratio,
            self.max_ratio_x
        )
    }
}

/// The bit patterns of the domain with a stride: every `stride`-th magnitude from 0 to
/// 0x42ae0000, with both signs (so -0 too).
pub fn strided(stride: u32) -> impl Iterator<Item = u32> {
    (0..=0x42ae_0000u32 / stride).flat_map(move |i| [i * stride, (i * stride) | 0x8000_0000])
}

/// SplitMix64, to spread pseudo-random inputs.
pub fn splitmix64(s: &mut u64) -> u64 {
    *s = s.wrapping_add(0x9e37_79b9_7f4a_7c15);
    let mut z = *s;
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}

/// A random sign and a magnitude of at most 0x42ae0000 (87.0), as a bit pattern.
pub fn domain_value(r: u64) -> u32 {
    (((r >> 63) as u32) << 31) | ((r as u32) % 0x42ae_0001)
}
