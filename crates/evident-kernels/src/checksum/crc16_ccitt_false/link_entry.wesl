// lean-link-keeps: 1
import evident_kernels::checksum::crc16_ccitt_false::crc16_ccitt_false_magic_id;

@group(0) @binding(0) var<storage, read_write> io: array<u32>;

@compute @workgroup_size(1)
fn main() {
    io[0] = crc16_ccitt_false_magic_id(io[0], io[1]);
}
