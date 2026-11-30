// Applies xorshift32_chip_word of the evident_kernels package to each input word.
import evident_kernels::random::chip_word::xorshift32_chip_word;

@group(0) @binding(0) var<storage, read> input: array<u32>;
@group(0) @binding(1) var<storage, read_write> output: array<u32>;

@compute @workgroup_size(64)
fn main(@builtin(global_invocation_id) gid: vec3<u32>, @builtin(num_workgroups) groups: vec3<u32>) {
    let i = gid.y * groups.x * 64u + gid.x;
    if i < arrayLength(&output) {
        output[i] = xorshift32_chip_word(input[i]);
    }
}
