// Shared driver loop, appended after a kernel and its `call`. Reads one input per line on stdin
// (a function name, then decimal u32 words), calls the kernel under catch_unwind, and prints
// either the result words or `PANIC <message>`, one line per input.
use std::io::{BufRead, Write};

fn main() {
    std::panic::set_hook(Box::new(|_| {}));
    let stdin = std::io::stdin();
    let mut out = std::io::BufWriter::new(std::io::stdout());
    for line in stdin.lock().lines() {
        let line = line.expect("stdin");
        let mut it = line.split_whitespace();
        let name = it.next().expect("name").to_string();
        let args: Vec<u32> = it.map(|w| w.parse().expect("u32 word")).collect();
        match std::panic::catch_unwind(|| call(&name, &args)) {
            Ok(words) => {
                let w: Vec<String> = words.iter().map(|x| x.to_string()).collect();
                writeln!(out, "{}", w.join(" ")).unwrap();
            }
            Err(e) => {
                let msg = e.downcast_ref::<String>().cloned()
                    .or_else(|| e.downcast_ref::<&str>().map(|s| s.to_string()))
                    .unwrap_or_else(|| "unknown".to_string());
                writeln!(out, "PANIC {msg}").unwrap();
            }
        }
    }
}
