// Test harness, not part of the product: runs the two Rust functions that the product path
// returned (direct.rs and split.rs, written by check.sh next to a copy of this file) on every
// input 0..=65535 and on 65536, one line per input: `x direct(x) split(x)`.
mod direct {
    include!("direct.rs");
}
mod split {
    include!("split.rs");
}

use std::io::Write;

fn main() {
    let stdout = std::io::stdout();
    let mut out = std::io::BufWriter::new(stdout.lock());
    for x in 0u32..=65536 {
        writeln!(out, "{} {} {}", x, direct::scale(x), split::scale(x)).unwrap();
    }
}
