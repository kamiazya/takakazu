// lean-link-keeps: 2
import evident_kernels::random::xoshiro128_state::xoshiro128_next;
import evident_kernels::random::xoshiro128_state::xoshiro128_advance;

@group(0) @binding(0) var<storage, read_write> io: array<u32>;

@compute @workgroup_size(1)
fn main() {
    let r0 = xoshiro128_next(io[0], io[1], io[2], io[3]);
    io[0] = r0[0];
    var s1 = array<u32, 4>(io[0], io[1], io[2], io[3]);
    xoshiro128_advance(&s1);
    io[1] = s1[0];
}
