// lean-link-keeps: 2
import evident_kernels::random::chip_word::xorshift32_chip_word;
import evident_kernels::random::chip_word::xorshift32_state32;

@group(0) @binding(0) var<storage, read_write> io: array<u32>;

@compute @workgroup_size(1)
fn main() {
    io[0] = xorshift32_chip_word(io[0]);
    io[1] = xorshift32_state32(io[0]);
}
