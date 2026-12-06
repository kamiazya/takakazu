#!/usr/bin/env bash
# Write the files of the tile-pattern model from the generator into DIR, for
# experiments/evident-kernels/generate-crate.sh, which moves them into crates/evident-kernels.
#
#   src/lib.rs          `generate rust-crate` (tile_pattern_word), then `generate rust-masked`
#                       (tile_pattern_masked_word), then `generate rust-pixel`
#                       (tile_pattern_masked_pixel), then unit tests
#   tile_pattern.wgsl   `generate wesl-crate`, then `generate wesl-masked`, then `generate
#                       wesl-pixel` (plain WGSL, no WESL-only syntax)
#   manifest.json       `generate manifest` (claims of the three functions; no layer
#                       fingerprints)
#
# `rust-crate` and `wesl-crate` are `rust` and `wesl` with the end of the doc comment naming the
# theorem TilePattern.program_eval (the program returns the model on every input) in place of the
# earlier text, which says that this is tested on the vectors; `rust` and `wesl` keep that text
# so that the files that the runs of this experiment name do not change.
#
# The three functions are one model, so they share one module. A Rust file may have inner doc
# comments (`//!`) only before its first item, so the leading `//!` lines of `generate
# rust-masked` and `generate rust-pixel` become plain comments (`//`); nothing else of the
# generator's output is changed. The unit test module at the end of src/lib.rs is the only text this script adds.
# Its expected values are the known values of check_vectors.py, which checks them against a
# Python implementation of the model; the last test checks an instance of the theorem
# TilePattern.maskedRust_allOnes (with the mask 0xFFFFFFFF and at most 32 channels, the
# masked function is tile_pattern_word) on inputs from xorshift32. The tests of the pixel
# function are its known values of check_vectors.py and an instance of the theorem
# TilePattern.maskedByte_eq_pixelLane (lane j of the pixel function at (x, y) is the byte of
# the masked word function at the offset of channel j of that pixel), on inputs from
# xorshift32.
#
# Usage: bash experiments/tile-pattern/generate-crate.sh DIR
set -euo pipefail

here="$(cd "$(dirname "$0")" && pwd)"
case "$#" in
  1) dest="$1" ;;
  *) echo "usage: generate-crate.sh DIR" >&2; exit 2 ;;
esac
if [ -d "$HOME/.elan/bin" ]; then
  export PATH="$HOME/.elan/bin:$PATH"
fi

mkdir -p "$dest/src"
dest="$(cd "$dest" && pwd)"
cd "$here"
# Write to temporary files first, so that a failing generator leaves DIR unchanged.
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
lake exe generate rust-crate > "$tmp/lib.rs"
lake exe generate rust-masked > "$tmp/masked.rs"
lake exe generate rust-pixel > "$tmp/pixel.rs"
for f in masked pixel; do
  grep -q '^//!' "$tmp/$f.rs" || { echo "generate-crate.sh: no inner doc comment in rust-$f" >&2; exit 1; }
  {
    echo
    sed 's#^//!#//#' "$tmp/$f.rs"
  } >> "$tmp/lib.rs"
done
cat >> "$tmp/lib.rs" <<'RS'

#[cfg(test)]
mod tests {
    use super::{tile_pattern_masked_pixel, tile_pattern_masked_word, tile_pattern_word};

    /// The known values: a checkerboard on an RGBA image 16 pixels wide, raised by 16 at
    /// scale 1, and at scale 2 with saturation at 255; every byte lowered to 0.
    #[test]
    fn known_values() {
        assert_eq!(tile_pattern_word(0xAA55AA55, 0xAA55AA55, 0, 4, 16, 1, 16, 0x80808080), 0x90909090);
        assert_eq!(tile_pattern_word(0xAA55AA55, 0xAA55AA55, 1, 4, 16, 2, 0x20, 0xFF01F00E), 0xFF21FF2E);
        assert_eq!(tile_pattern_word(0xFFFFFFFF, 0, 10, 1, 8, 1, 255, 0x01020304), 0);
    }

    /// The known values of the masked function: channels 0 and 2 of an RGBA pixel selected;
    /// channel 32 of an image of 33 channels never selected; the mask 0 changes nothing.
    #[test]
    fn masked_known_values() {
        assert_eq!(tile_pattern_masked_word(0xAA55AA55, 0xAA55AA55, 0, 4, 0b0101, 16, 1, 16, 0x80808080), 0x80908090);
        assert_eq!(tile_pattern_masked_word(0xFFFFFFFF, 0xFFFFFFFF, 8, 33, 1, 8, 1, 9, 0x10101010), 0x10101910);
        assert_eq!(tile_pattern_masked_word(0x12345678, 0x9ABCDEF0, 7, 4, 0, 8, 1, 7, 0xDEADBEEF), 0xDEADBEEF);
    }

    /// With the mask 0xFFFFFFFF and at most 32 channels, the masked function returns what
    /// tile_pattern_word returns (TilePattern.maskedRust_allOnes), here on 10000 inputs.
    #[test]
    fn all_ones_mask() {
        let mut x: u32 = 1;
        let mut next = || {
            x ^= x << 13;
            x ^= x >> 17;
            x ^= x << 5;
            x
        };
        for _ in 0..10000 {
            let (g0, g1, w, word) = (next(), next(), next() % 4096, next());
            let (channels, width, scale, amp) = (next() % 33, next() % 70, next() % 5, next() % 512);
            assert_eq!(
                tile_pattern_masked_word(g0, g1, w, channels, 0xFFFFFFFF, width, scale, amp, word),
                tile_pattern_word(g0, g1, w, channels, width, scale, amp, word)
            );
        }
    }

    /// The known values of the pixel function: lane 2 of a pixel raised in cell 0 at scale 3
    /// (x = 2) and lowered to 0 in cell 1 (x = 3); lanes 0 and 2 of an RGBA pixel selected;
    /// the mask 0 changes nothing.
    #[test]
    fn pixel_known_values() {
        assert_eq!(tile_pattern_masked_pixel(0x80000000, 0, 2, 0, 0b100, 3, 0x20, 0xFF01F00E), 0xFF21F00E);
        assert_eq!(tile_pattern_masked_pixel(0x80000000, 0, 3, 0, 0b100, 3, 0x20, 0xFF01F00E), 0xFF00F00E);
        assert_eq!(tile_pattern_masked_pixel(0xAA55AA55, 0xAA55AA55, 0, 0, 0b0101, 1, 16, 0x80808080), 0x80908090);
        assert_eq!(tile_pattern_masked_pixel(0x12345678, 0x9ABCDEF0, 7, 4, 0, 1, 7, 0xDEADBEEF), 0xDEADBEEF);
    }

    /// For x < width, j < channels, j < 4 and an offset b = (y * width + x) * channels + j
    /// below 2^32, lane j of the pixel function at (x, y) equals byte b % 4 of the masked
    /// function on word b / 4, where that byte of the image word is lane j of the pixel word
    /// (TilePattern.maskedByte_eq_pixelLane), here on 10000 inputs.
    #[test]
    fn pixel_lane_is_masked_word_byte() {
        let mut x: u32 = 1;
        let mut next = || {
            x ^= x << 13;
            x ^= x >> 17;
            x ^= x << 5;
            x
        };
        for _ in 0..10000 {
            let (g0, g1, mask, word, pixel) = (next(), next(), next(), next(), next());
            let (channels, width, scale, amp) = (1 + next() % 6, 1 + next() % 70, next() % 5, next() % 512);
            let (px, py, j) = (next() % width, next() % 70, next() % channels.min(4));
            let b = (py * width + px) * channels + j;
            let (i, lane) = (8 * (b % 4), 8 * j);
            let word = (word & !(255 << i)) | (((pixel >> lane) & 255) << i);
            assert_eq!(
                (tile_pattern_masked_word(g0, g1, b / 4, channels, mask, width, scale, amp, word) >> i) & 255,
                (tile_pattern_masked_pixel(g0, g1, px, py, mask, scale, amp, pixel) >> lane) & 255
            );
        }
    }
}
RS
lake exe generate wesl-crate > "$tmp/tile_pattern.wgsl"
echo >> "$tmp/tile_pattern.wgsl"
lake exe generate wesl-masked >> "$tmp/tile_pattern.wgsl"
echo >> "$tmp/tile_pattern.wgsl"
lake exe generate wesl-pixel >> "$tmp/tile_pattern.wgsl"
lake exe generate manifest > "$tmp/manifest.json"
mv "$tmp/lib.rs" "$dest/src/"
mv "$tmp/tile_pattern.wgsl" "$tmp/manifest.json" "$dest/"
