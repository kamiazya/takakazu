// Copies each state of four input words into a function-scope variable, updates it in place
// with xoshiro128_advance of the evident_kernels package, and writes the four words it holds.
import evident_kernels::random::xoshiro128_state::xoshiro128_advance;

@group(0) @binding(0) var<storage, read> input: array<u32>;
@group(0) @binding(1) var<storage, read_write> output: array<u32>;

@compute @workgroup_size(64)
fn main(@builtin(global_invocation_id) gid: vec3<u32>, @builtin(num_workgroups) groups: vec3<u32>) {
    let i = gid.y * groups.x * 64u + gid.x;
    if i < arrayLength(&output) / 4u {
        var state = array<u32, 4>(input[4u * i], input[4u * i + 1u], input[4u * i + 2u], input[4u * i + 3u]);
        xoshiro128_advance(&state);
        output[4u * i] = state[0];
        output[4u * i + 1u] = state[1];
        output[4u * i + 2u] = state[2];
        output[4u * i + 3u] = state[3];
    }
}
