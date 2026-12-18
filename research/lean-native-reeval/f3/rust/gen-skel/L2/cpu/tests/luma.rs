// Hand-written test (F3 case D, layout L2).
use cpu::{luma, Px};
#[test]
fn luma_values() {
    for (r, g, b) in [(0u32, 0u32, 0u32), (255, 255, 255), (0x1ff, 0x100, 0xffff_ffff), (17, 200, 3)] {
        let e = (2 * (r & 255) + 5 * (g & 255) + (b & 255)) / 8;
        assert_eq!(luma(Px { r, g, b }), e);
    }
}
