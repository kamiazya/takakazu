// Calls each probe function on an overflowing input, (0xFFFFFFFF, 1) for `+` and (1, 32) for
// `>>`, and prints `<name> PANIC` or `<name> <value>`.
use probe::*;
use std::hint::black_box;

fn report(name: &str, f: impl Fn() -> u32 + std::panic::UnwindSafe) {
    match std::panic::catch_unwind(f) {
        Ok(v) => println!("{name} {v}"),
        Err(_) => println!("{name} PANIC"),
    }
}

fn main() {
    std::panic::set_hook(Box::new(|_| {}));
    let (a, b, x, s) = (black_box(0xFFFF_FFFFu32), black_box(1u32), black_box(1u32), black_box(32u32));
    report("add_plain", move || add_plain(a, b));
    report("shr_plain", move || shr_plain(x, s));
    report("add_inline", move || add_inline(a, b));
    report("shr_inline", move || shr_inline(x, s));
    report("add_generic", move || add_generic(a, b));
    report("shr_generic", move || shr_generic(x, s));
}
