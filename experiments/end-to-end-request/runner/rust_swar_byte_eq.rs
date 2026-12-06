// The Rust adapter of the requests of swar-byte-eq: runs the cases of the specification that
// `lake exe report spec swar-byte-eq.rust` prints on the Rust text that `compile` returned
// (crate `swar_byte_eq_e2e`, built from `lake exe report source swar-byte-eq.rust`), with the
// shared runner of conformance-harness, included unchanged.
//
// Encoding: the inputs are the words w and c of a line of the vectors of swar-byte-eq
// ("w c mask"); byte_eq_mask is called with (w, c) and returns one word.
//
// Usage: see ../../conformance-harness/runner/harness.rs.
use swar_byte_eq_e2e::byte_eq_mask;

#[path = "../../conformance-harness/runner/harness.rs"]
mod harness;
use harness::{Obs, Options, Target};

struct RustSwarByteEq;

impl Target for RustSwarByteEq {
    fn available(&self) -> Result<(), String> {
        Ok(())
    }

    fn supports(&self, op: &str) -> bool {
        op == "byte_eq_mask"
    }

    fn call(&mut self, op: &str, inputs: &[u32]) -> Obs {
        match op {
            "byte_eq_mask" => Obs::Value(vec![byte_eq_mask(inputs[0], inputs[1])]),
            _ => Obs::Failure,
        }
    }
}

fn main() {
    harness::main_with(|opt: &Options| match opt.control.as_deref() {
        None => RustSwarByteEq,
        Some(c) => {
            eprintln!("unknown control: {c}");
            std::process::exit(2)
        }
    })
}
