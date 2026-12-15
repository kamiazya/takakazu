// Applies tile_pattern_masked_word of the evident_kernels package to each input of nine words
// (g0, g1, w, channels, mask, width, scale, amp, word).
import evident_kernels::image::tile_pattern::tile_pattern_masked_word;

@group(0) @binding(0) var<storage, read> input: array<u32>;
@group(0) @binding(1) var<storage, read_write> output: array<u32>;

@compute @workgroup_size(64)
fn main(@builtin(global_invocation_id) gid: vec3<u32>, @builtin(num_workgroups) groups: vec3<u32>) {
    let i = gid.y * groups.x * 64u + gid.x;
    if i < arrayLength(&output) {
        output[i] = tile_pattern_masked_word(input[9u * i], input[9u * i + 1u], input[9u * i + 2u],
            input[9u * i + 3u], input[9u * i + 4u], input[9u * i + 5u], input[9u * i + 6u], input[9u * i + 7u],
            input[9u * i + 8u]);
    }
}
