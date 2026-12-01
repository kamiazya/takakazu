// Compares the generated rayleigh with a hand-written reference that computes λ^4 with
// f32::powi, whose precision the Rust standard library leaves unspecified, and checks the
// reference against the proven error bound (claims powi_reference_bits_<profile> and
// powi_reference_within_bound_<profile>). check.sh builds this file once per build profile,
// release and debug, and each build has its own claims.
//
// Two kinds of inputs: the wavelengths 1, 2, ..., 1000 nm written as constants
// (out/reference_constants.rs, written by check.sh), which an optimising build may evaluate at
// compile time, and every f32 input from 1 to 10^6 read through std::hint::black_box, which
// both functions compute at run time.
#[path = "out/rayleigh.rs"]
mod rayleigh;

use std::hint::black_box;

#[inline(always)]
fn reference(wavelength_nm: f32) -> f32 {
    0.00124062 / (wavelength_nm / 1000.0).powi(4)
}

struct Tally {
    count: u64,
    differ: u64,
    over_bound: u64,
    bound: f64,
}

impl Tally {
    fn new() -> Tally {
        // The bound of bounded_numeric_error, (1 + u)^2 / (1 - u)^7 - 1, plus 2^-49 for the
        // f64 formula's own error, as in edge_cpu.rs.
        let u = 2f64.powi(-24);
        let bound = (1.0 + u).powi(2) / (1.0 - u).powi(7) - 1.0 + 2f64.powi(-49);
        Tally { count: 0, differ: 0, over_bound: 0, bound }
    }

    #[inline(never)]
    fn add(&mut self, x: f32, reference: f32, generated: f32) {
        self.count += 1;
        if reference.to_bits() != generated.to_bits() {
            self.differ += 1;
        }
        let lam = f64::from(x) / 1000.0;
        let exact = 0.00124062f64 / (lam * lam * (lam * lam));
        let rel = ((f64::from(reference) - exact) / exact).abs();
        if !reference.is_finite() || !(rel <= self.bound) {
            self.over_bound += 1;
        }
    }

    fn print(&self, name: &str) {
        println!(
            "{name},count={},differ={},reference_over_bound={}",
            self.count, self.differ, self.over_bound
        );
    }
}

fn main() {
    let mut constants = Tally::new();
    include!("out/reference_constants.rs");
    constants.print("constants");

    let mut runtime = Tally::new();
    let (lo, hi) = (1.0f32.to_bits(), 1.0e6f32.to_bits());
    for bits in lo..=hi {
        let x = black_box(f32::from_bits(bits));
        runtime.add(x, reference(x), rayleigh::rayleigh(x));
    }
    runtime.print("runtime");
}
