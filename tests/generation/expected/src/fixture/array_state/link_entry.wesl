// lean-link-keeps: 2
import generation_reference::fixture::array_state::array_state_next;
import generation_reference::fixture::array_state::array_state_advance;

@group(0) @binding(0) var<storage, read_write> io: array<u32>;

@compute @workgroup_size(1)
fn main() {
    let r0 = array_state_next(io[0], io[1], io[2], io[3]);
    io[0] = r0[0];
    var s1 = array<u32, 4>(io[0], io[1], io[2], io[3]);
    array_state_advance(&s1);
    io[1] = s1[0];
}
