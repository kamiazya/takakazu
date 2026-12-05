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
//
// The two results are compared under the equality of scripts/f32_results.rs (equal bits on
// results that are not NaN, the sign of zero included; a NaN for a NaN, whatever its bits). Each
// line "NAME,count=C,differ=M,nan=N,nan_differ=D,reference_over_bound=B" gives the inputs, those
// whose results differ under that equality, those where both results are NaN and, of those, the
// ones with different bits, and the inputs where the reference is not finite or not within the
// bound.
//
// Usage: reference_cpu [generated-to-nan]. With the argument (a negative control of the
// equality), the generated result of the first constant wavelength is replaced by a NaN, and the
// run-time inputs are not run.
#[path = "out/rayleigh.rs"]
mod rayleigh;

#[path = "../../scripts/f32_results.rs"]
mod f32_results;
use f32_results::Agreement;

use std::hint::black_box;
use std::process::exit;

#[inline(always)]
fn reference(wavelength_nm: f32) -> f32 {
    0.00124062 / (wavelength_nm / 1000.0).powi(4)
}

struct Tally {
    agree: Agreement,
    over_bound: u64,
    bound: f64,
    /// The negative control: replace the first generated result by a NaN.
    nan_first: bool,
}

impl Tally {
    fn new() -> Tally {
        // The bound of bounded_numeric_error, (1 + u)^2 / (1 - u)^7 - 1, plus 2^-49 for the
        // f64 formula's own error, as in edge_cpu.rs.
        let u = 2f64.powi(-24);
        let bound = (1.0 + u).powi(2) / (1.0 - u).powi(7) - 1.0 + 2f64.powi(-49);
        Tally { agree: Agreement::default(), over_bound: 0, bound, nan_first: false }
    }

    #[inline(never)]
    fn add(&mut self, x: f32, reference: f32, generated: f32) {
        let generated = if self.nan_first && self.agree.compared == 0 { f32::NAN } else { generated };
        self.agree.compare_f32(generated, reference);
        let lam = f64::from(x) / 1000.0;
        let exact = 0.00124062f64 / (lam * lam * (lam * lam));
        let rel = ((f64::from(reference) - exact) / exact).abs();
        if !reference.is_finite() || !(rel <= self.bound) {
            self.over_bound += 1;
        }
    }

    fn print(&self, name: &str) {
        println!(
            "{name},count={},differ={},nan={},nan_differ={},reference_over_bound={}",
            self.agree.compared, self.agree.mismatched, self.agree.nan, self.agree.nan_bits_differ, self.over_bound
        );
    }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let control = match args.get(1).map(String::as_str) {
        None => false,
        Some("generated-to-nan") if args.len() == 2 => true,
        _ => {
            eprintln!("usage: reference_cpu [generated-to-nan]");
            exit(2);
        }
    };
    if let Err(e) = f32_results::self_test() {
        eprintln!("scripts/f32_results.rs: {e}");
        exit(2);
    }
    let mut constants = Tally::new();
    constants.nan_first = control;
    include!("out/reference_constants.rs");
    constants.print("constants");
    if control {
        return;
    }

    let mut runtime = Tally::new();
    let (lo, hi) = (1.0f32.to_bits(), 1.0e6f32.to_bits());
    for bits in lo..=hi {
        let x = black_box(f32::from_bits(bits));
        runtime.add(x, reference(x), rayleigh::rayleigh(x));
    }
    runtime.print("runtime");
}
