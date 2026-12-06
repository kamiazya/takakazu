// The Rust adapter of the requests of xoshiro128-output: runs the cases of the specification
// that `lake exe report spec xoshiro128-output.rust` prints on the Rust text that `compile`
// returned (crate `xoshiro128_output_e2e`, built from `lake exe report source`), with the shared
// runner of conformance-harness, included unchanged.
//
// Encoding: the inputs are the two words a and b of a line of the vectors of xoshiro128-output
// ("a b plusplus(a, b) starstar(a)"); xoshiro128pp_output is called with (a, b), and
// xoshiro128ss_output with a. Each returns one word.
//
// Usage: see ../../conformance-harness/runner/harness.rs.
use xoshiro128_output_e2e::{xoshiro128pp_output, xoshiro128ss_output};

#[path = "../../conformance-harness/runner/harness.rs"]
mod harness;
use harness::{Obs, Options, Target};

struct RustXoshiro128Output;

impl Target for RustXoshiro128Output {
    fn available(&self) -> Result<(), String> {
        Ok(())
    }

    fn supports(&self, op: &str) -> bool {
        matches!(op, "xoshiro128pp_output" | "xoshiro128ss_output")
    }

    fn call(&mut self, op: &str, inputs: &[u32]) -> Obs {
        match op {
            "xoshiro128pp_output" => Obs::Value(vec![xoshiro128pp_output(inputs[0], inputs[1])]),
            "xoshiro128ss_output" => Obs::Value(vec![xoshiro128ss_output(inputs[0])]),
            _ => Obs::Failure,
        }
    }
}

fn main() {
    harness::main_with(|opt: &Options| match opt.control.as_deref() {
        None => RustXoshiro128Output,
        Some(c) => {
            eprintln!("unknown control: {c}");
            std::process::exit(2)
        }
    })
}
