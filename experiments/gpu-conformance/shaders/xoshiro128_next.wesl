// Applies xoshiro128_next of the evident_kernels package to each state of four input words,
// and writes the four words of the next state.
import evident_kernels::random::xoshiro128_state::xoshiro128_next;

@group(0) @binding(0) var<storage, read> input: array<u32>;
@group(0) @binding(1) var<storage, read_write> output: array<u32>;

@compute @workgroup_size(64)
fn main(@builtin(global_invocation_id) gid: vec3<u32>, @builtin(num_workgroups) groups: vec3<u32>) {
    let i = gid.y * groups.x * 64u + gid.x;
    if i < arrayLength(&output) / 4u {
        let next = xoshiro128_next(input[4u * i], input[4u * i + 1u], input[4u * i + 2u], input[4u * i + 3u]);
        output[4u * i] = next[0];
        output[4u * i + 1u] = next[1];
        output[4u * i + 2u] = next[2];
        output[4u * i + 3u] = next[3];
    }
}
