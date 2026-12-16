// The Rust adapter of experiments/splitmix64: runs the cases of specs/splitmix64.spec on the
// emitted Rust function (crate `splitmix64`, built from the generator's out/splitmix64.rs).
//
// Encoding: the input is a 64-bit state as two u32 words, the upper half first, passed as the two
// arguments of splitmix64_next in that order; its four result words are the halves of the next
// state and of the output, upper half first. The control `wrong-encoding` passes the halves in
// the other order.
//
// Usage: see runner/harness.rs.
use splitmix64::splitmix64_next;

mod harness;
use harness::{Obs, Options, Target};

struct RustSplitmix64 {
    swap: bool,
}

impl Target for RustSplitmix64 {
    fn available(&self) -> Result<(), String> {
        Ok(())
    }

    fn supports(&self, op: &str) -> bool {
        matches!(op, "next_state" | "output")
    }

    fn call(&mut self, op: &str, inputs: &[u32]) -> Obs {
        let (hi, lo) = if self.swap { (inputs[1], inputs[0]) } else { (inputs[0], inputs[1]) };
        let w = splitmix64_next(hi, lo);
        match op {
            "next_state" => Obs::Value(vec![w[0], w[1]]),
            "output" => Obs::Value(vec![w[2], w[3]]),
            _ => Obs::Failure,
        }
    }
}

fn main() {
    harness::main_with(|opt: &Options| match opt.control.as_deref() {
        None => RustSplitmix64 { swap: false },
        Some("wrong-encoding") => RustSplitmix64 { swap: true },
        Some(c) => {
            eprintln!("unknown control: {c}");
            std::process::exit(2)
        }
    })
}
