// Must NOT compile: gpu_seed_buffer takes &[NonZeroU32], so a plain &[u32] (which may
// contain 0) is rejected by the type checker. check.sh expects rustc to fail with E0308.
use xorshift32_host::gpu_seed_buffer;

fn main() {
    let raw = [0u32, 1];
    let _ = gpu_seed_buffer(&raw);
}
