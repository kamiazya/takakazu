// The Rust adapter of the requests of crc16: runs the cases of the specification that
// `lake exe report spec crc16.rust` prints on the Rust text that `compile` returned (crate
// `crc16_e2e`, built from `lake exe report source crc16.rust`), with the shared runner of
// conformance-harness, included unchanged.
//
// Encoding: the inputs are the words magic and id of a line of the vectors of crc16
// ("magic id crc"); crc16_ccitt_false_magic_id is called with (magic, id) and returns one word.
//
// Usage: see ../../conformance-harness/runner/harness.rs.
use crc16_e2e::crc16_ccitt_false_magic_id;

#[path = "../../conformance-harness/runner/harness.rs"]
mod harness;
use harness::{Obs, Options, Target};

struct RustCrc16;

impl Target for RustCrc16 {
    fn available(&self) -> Result<(), String> {
        Ok(())
    }

    fn supports(&self, op: &str) -> bool {
        op == "crc16_ccitt_false_magic_id"
    }

    fn call(&mut self, op: &str, inputs: &[u32]) -> Obs {
        match op {
            "crc16_ccitt_false_magic_id" => {
                Obs::Value(vec![crc16_ccitt_false_magic_id(inputs[0], inputs[1])])
            }
            _ => Obs::Failure,
        }
    }
}

fn main() {
    harness::main_with(|opt: &Options| match opt.control.as_deref() {
        None => RustCrc16,
        Some(c) => {
            eprintln!("unknown control: {c}");
            std::process::exit(2)
        }
    })
}
