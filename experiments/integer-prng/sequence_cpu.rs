// Prints the first COUNT outputs of the generated xorshift32 from SEED, one hex word per line.
#[path = "out/xorshift32.rs"]
mod xorshift32;

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let seed: u32 = args[1].parse().expect("seed must be a u32");
    let count: usize = args[2].parse().expect("count must be a number");
    let mut x = seed;
    for _ in 0..count {
        x = xorshift32::xorshift32_step(x);
        println!("{:08x}", x);
    }
}
