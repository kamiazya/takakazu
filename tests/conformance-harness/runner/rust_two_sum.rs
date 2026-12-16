// The Rust adapter of experiments/two-sum: runs the cases of specs/two-sum.spec on the emitted
// Rust functions (crate `two_sum`, built from the generator's out/two_sum.rs) and on rustc's own
// f32 arithmetic for the operations that the model computes without a generated function (a + b,
// a * b, and fma(a, b, -p) with f32::mul_add), as experiments/two-sum/vectors_cpu.rs does.
//
// Encoding: the two input words are binary32 bit patterns, passed with f32::from_bits; each
// result is read back with f32::to_bits. The control `wrong-encoding` passes the operands in the
// other order, which the error terms of FastTwoSum and TwoSum are not symmetric in.
//
// Usage: see runner/harness.rs.
use two_sum::{dekker_two_prod_err, fast_two_sum_err, two_sum_err};

mod harness;
use harness::{Obs, Options, Target};

struct RustTwoSum {
    swap: bool,
}

impl Target for RustTwoSum {
    fn available(&self) -> Result<(), String> {
        Ok(())
    }

    fn supports(&self, op: &str) -> bool {
        matches!(op, "sum" | "fast_two_sum_err" | "two_sum_err" | "product" | "fma_err" | "dekker_two_prod_err")
    }

    fn call(&mut self, op: &str, inputs: &[u32]) -> Obs {
        let (x, y) = (f32::from_bits(inputs[0]), f32::from_bits(inputs[1]));
        let (a, b) = if self.swap { (y, x) } else { (x, y) };
        let r = match op {
            "sum" => a + b,
            "fast_two_sum_err" => fast_two_sum_err(a, b),
            "two_sum_err" => two_sum_err(a, b),
            "product" => a * b,
            "fma_err" => a.mul_add(b, -(a * b)),
            "dekker_two_prod_err" => dekker_two_prod_err(a, b),
            _ => return Obs::Failure,
        };
        Obs::Value(vec![r.to_bits()])
    }
}

fn main() {
    harness::main_with(|opt: &Options| match opt.control.as_deref() {
        None => RustTwoSum { swap: false },
        Some("wrong-encoding") => RustTwoSum { swap: true },
        Some(c) => {
            eprintln!("unknown control: {c}");
            std::process::exit(2)
        }
    })
}
