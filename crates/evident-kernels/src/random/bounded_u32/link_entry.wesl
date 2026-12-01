// lean-link-keeps: 1
import evident_kernels::random::bounded_u32::bounded_u32_try;

@group(0) @binding(0) var<storage, read_write> io: array<u32>;

@compute @workgroup_size(1)
fn main() {
    let r0 = bounded_u32_try(io[0], io[1]);
    io[0] = r0[0];
}
