// Test harness, not part of the product: runs the Rust function that the check returned
// (scale.rs, written by check.sh next to a copy of this file) on every input 0..=65536, one
// line per input: `x scale(x)`, the format that oracle/SPEC.md fixes.
mod under_test {
    include!("scale.rs");
}

use std::io::Write;

fn main() {
    let stdout = std::io::stdout();
    let mut out = std::io::BufWriter::new(stdout.lock());
    for x in 0u32..=65536 {
        writeln!(out, "{} {}", x, under_test::scale(x)).unwrap();
    }
}
