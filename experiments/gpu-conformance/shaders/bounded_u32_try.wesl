// Applies bounded_u32_try of the evident_kernels package to each pair of a candidate and a
// bound, and writes the two words of the try: the value and whether the candidate is accepted.
import evident_kernels::random::bounded_u32::bounded_u32_try;

@group(0) @binding(0) var<storage, read> input: array<u32>;
@group(0) @binding(1) var<storage, read_write> output: array<u32>;

@compute @workgroup_size(64)
fn main(@builtin(global_invocation_id) gid: vec3<u32>, @builtin(num_workgroups) groups: vec3<u32>) {
    let i = gid.y * groups.x * 64u + gid.x;
    if i < arrayLength(&output) / 2u {
        let r = bounded_u32_try(input[2u * i], input[2u * i + 1u]);
        output[2u * i] = r[0];
        output[2u * i + 1u] = r[1];
    }
}
