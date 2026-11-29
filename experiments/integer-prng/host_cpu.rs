// Uses the generated host helper (`generate rust-host`, linked as the crate
// `xorshift32_host`): builds a GPU seed buffer from NonZeroU32 seeds and checks that the
// words are the seeds, unchanged. Exit code 0 means the check passed. No external crates.
use core::num::NonZeroU32;
use xorshift32_host::gpu_seed_buffer;

fn main() {
    let raw = [1u32, 42, 0xdeadbeef];
    let seeds: Vec<NonZeroU32> = raw.iter().map(|&s| NonZeroU32::new(s).unwrap()).collect();
    let buf = gpu_seed_buffer(&seeds);
    assert_eq!(buf, raw);
    assert!(NonZeroU32::new(0).is_none());
    println!("gpu_seed_buffer: {} seeds passed through unchanged", buf.len());
}
