// lean-link-keeps: 1
import generation_reference::fixture::guarded_div::guarded_div_rem;

@group(0) @binding(0) var<storage, read_write> io: array<u32>;

@compute @workgroup_size(1)
fn main() {
    let r0 = guarded_div_rem(io[0], io[1], io[2], io[3], io[4], io[5], io[6], io[7], io[8]);
    io[0] = r0[0];
}
