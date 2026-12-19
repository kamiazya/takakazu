// SPDX-License-Identifier: MIT OR Apache-2.0
// The driver of the runs. check.sh puts the printed function `scale` before this text and
// compiles the result. The program prints one line `x y` with y = scale(x) for every x below
// the first argument, then for each further argument. It computes nothing else: the
// comparison with the model is oracle.py's.
use std::io::Write;

fn main() {
    let args: Vec<u32> = std::env::args()
        .skip(1)
        .map(|a| a.parse().expect("arguments are u32 numbers"))
        .collect();
    let (below, points) = args.split_first().expect("usage: BELOW [POINT...]");
    let stdout = std::io::stdout();
    let mut out = std::io::BufWriter::new(stdout.lock());
    for x in (0..*below).chain(points.iter().copied()) {
        writeln!(out, "{} {}", x, scale(x)).expect("write");
    }
}
