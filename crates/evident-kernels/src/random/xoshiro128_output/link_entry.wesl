// lean-link-keeps: 2
import evident_kernels::random::xoshiro128_output::xoshiro128pp_output;
import evident_kernels::random::xoshiro128_output::xoshiro128ss_output;

@group(0) @binding(0) var<storage, read_write> io: array<u32>;

@compute @workgroup_size(1)
fn main() {
    io[0] = xoshiro128pp_output(io[0], io[1]);
    io[1] = xoshiro128ss_output(io[0]);
}
