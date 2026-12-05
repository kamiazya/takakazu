// The Rust adapter of the requests of integer-prng: runs the cases of the specification that
// `lake exe report spec integer-prng.rust` prints on the Rust text that `compile` returned
// (crate `integer_prng_e2e`, built from `lake exe report source integer-prng.rust`), with the
// shared runner of conformance-harness, included unchanged.
//
// Encoding: the input is the word `state` of a line of the vectors ("state step"); xorshift32_step
// is called with it and returns one word.
//
// Usage: see ../../conformance-harness/runner/harness.rs.
use integer_prng_e2e::xorshift32_step;

#[path = "../../conformance-harness/runner/harness.rs"]
mod harness;
use harness::{Obs, Options, Target};

struct RustIntegerPrng;

impl Target for RustIntegerPrng {
    fn available(&self) -> Result<(), String> {
        Ok(())
    }

    fn supports(&self, op: &str) -> bool {
        op == "xorshift32_step"
    }

    fn call(&mut self, op: &str, inputs: &[u32]) -> Obs {
        match op {
            "xorshift32_step" => Obs::Value(vec![xorshift32_step(inputs[0])]),
            _ => Obs::Failure,
        }
    }
}

fn main() {
    harness::main_with(|opt: &Options| match opt.control.as_deref() {
        None => RustIntegerPrng,
        Some(c) => {
            eprintln!("unknown control: {c}");
            std::process::exit(2)
        }
    })
}
