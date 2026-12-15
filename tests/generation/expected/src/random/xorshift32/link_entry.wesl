// lean-link-keeps: 1
import generation_reference::random::xorshift32::xorshift32_step;

@group(0) @binding(0) var<storage, read_write> io: array<u32>;

@compute @workgroup_size(1)
fn main() {
    io[0] = xorshift32_step(io[0]);
}
