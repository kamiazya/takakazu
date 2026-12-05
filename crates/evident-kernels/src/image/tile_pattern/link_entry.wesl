// lean-link-keeps: 2
import evident_kernels::image::tile_pattern::tile_pattern_word;
import evident_kernels::image::tile_pattern::tile_pattern_masked_word;

@group(0) @binding(0) var<storage, read_write> io: array<u32>;

@compute @workgroup_size(1)
fn main() {
    io[0] = tile_pattern_word(io[0], io[1], io[2], io[3], io[4], io[5], io[6], io[7]);
    io[1] = tile_pattern_masked_word(io[0], io[1], io[2], io[3], io[4], io[5], io[6], io[7], io[8]);
}
