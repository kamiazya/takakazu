// The Rust runner of the suites of `checked_div`: calls the status function and the value
// function that `lake exe report source SUITE` prints (the crate `typed_div`, built by
// scripts/check-generated.sh), wraps them into a `Result`, and prints one line per line of the
// vectors: `N ok VALUE` or `N err NAME PAYLOAD`. The wrapping is outside the proven part: the
// theorems are about the two functions' ASTs. `lake exe report judge` compares the lines with
// the oracle's expected outcomes.
//
// Usage: runner VECTORS > DUMP
use typed_div::{checked_div, checked_div_status};

fn call(x: &[u32]) -> Result<u32, (&'static str, u32)> {
    let s = checked_div_status(x[0], x[1]);
    let v = checked_div(x[0], x[1]);
    if s == 0 {
        Ok(v)
    } else {
        Err(("zeroDivisor", v))
    }
}

fn main() {
    let path = std::env::args().nth(1).expect("usage: runner VECTORS");
    let text = std::fs::read_to_string(&path).expect("cannot read the vectors");
    for (n, line) in text.lines().filter(|l| !l.is_empty()).enumerate() {
        let x: Vec<u32> = line
            .split(' ')
            .take(2)
            .map(|t| t.parse().expect("not a u32"))
            .collect();
        match call(&x) {
            Ok(v) => println!("{} ok {}", n + 1, v),
            Err((name, p)) => println!("{} err {} {}", n + 1, name, p),
        }
    }
}
