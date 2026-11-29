// Counts the steps from seed 1 until the state returns to 1, and checks it is 2^32 - 1.
#[path = "out/xorshift32.rs"]
mod xorshift32;

fn main() {
    let mut x: u32 = 1;
    let mut steps: u64 = 0;
    loop {
        x = xorshift32::xorshift32_step(x);
        steps += 1;
        if x == 1 {
            break;
        }
        assert!(x != 0, "reached zero after {} steps", steps);
    }
    let expected = (1u64 << 32) - 1;
    println!("period from seed 1: {} (expected {})", steps, expected);
    std::process::exit(if steps == expected { 0 } else { 1 });
}
