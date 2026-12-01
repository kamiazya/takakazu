// Applies xoshiro128pp_output of the evident_kernels package to each pair of input words.
import evident_kernels::random::xoshiro128_output::xoshiro128pp_output;

@group(0) @binding(0) var<storage, read> input: array<u32>;
@group(0) @binding(1) var<storage, read_write> output: array<u32>;

@compute @workgroup_size(64)
fn main(@builtin(global_invocation_id) gid: vec3<u32>, @builtin(num_workgroups) groups: vec3<u32>) {
    let i = gid.y * groups.x * 64u + gid.x;
    if i < arrayLength(&output) {
        output[i] = xoshiro128pp_output(input[2u * i], input[2u * i + 1u]);
    }
}
