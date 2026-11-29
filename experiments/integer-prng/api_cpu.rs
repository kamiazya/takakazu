// Checks the generated safe API: (1) the emitted step maps every nonzero u32 to a
// nonzero u32, which is what the Lean contract proves; (2) xorshift32_next agrees with
// the raw step from seed 1 for 1024 steps.
#[path = "out/xorshift32_api.rs"]
mod api;
use core::num::NonZeroU32;

fn main() {
    let mut zeros = 0u64;
    for x in 1..=u32::MAX {
        if api::xorshift32_step(x) == 0 {
            zeros += 1;
        }
    }
    println!("nonzero inputs mapped to zero: {}", zeros);

    let mut safe = NonZeroU32::new(1).unwrap();
    let mut raw = 1u32;
    for _ in 0..1024 {
        safe = api::xorshift32_next(safe);
        raw = api::xorshift32_step(raw);
        assert_eq!(safe.get(), raw);
    }
    println!("xorshift32_next matches the raw step for 1024 steps");
    std::process::exit(if zeros == 0 { 0 } else { 1 });
}
