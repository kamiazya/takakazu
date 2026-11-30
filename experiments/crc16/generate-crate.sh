#!/usr/bin/env bash
# Regenerate the crc16-ccitt-false crate from the model: every file of the crate except
# Cargo.toml, which is written by hand (package metadata and the release version).
#
#   src/lib.rs                 `generate rust` (the CRC function), then a unit test
#   crc16_ccitt_false.wgsl     `generate wesl` (plain WGSL, no WESL-only syntax)
#   manifest.json              `generate manifest` (claims; no layer fingerprints)
#
# The unit test module at the end of src/lib.rs is the only text this script adds. Its
# expected value 0x1872 (bytes 52 4B 00 00 00 01) was computed with Python's
# binascii.crc_hqx(data, 0xFFFF), not with the Lean model.
#
# Usage: bash experiments/crc16/generate-crate.sh [DIR]
# DIR defaults to crates/crc16-ccitt-false at the repository root. Commit the result.
set -euo pipefail

here="$(cd "$(dirname "$0")" && pwd)"
dest="${1:-$here/../../crates/crc16-ccitt-false}"
if [ -d "$HOME/.elan/bin" ]; then
  export PATH="$HOME/.elan/bin:$PATH"
fi

mkdir -p "$dest/src"
dest="$(cd "$dest" && pwd)"
cd "$here"
# Write to temporary files first, so that a failing generator leaves the crate unchanged.
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
lake exe generate rust > "$tmp/lib.rs"
cat >> "$tmp/lib.rs" <<'RS'

#[cfg(test)]
mod tests {
    use super::crc16_ccitt_false_magic_id;

    /// Bytes 52 4B 00 00 00 01. The expected CRC was computed with Python's
    /// binascii.crc_hqx(data, 0xFFFF), an implementation independent of takakazu.
    #[test]
    fn magic_524b_id_1() {
        assert_eq!(crc16_ccitt_false_magic_id(0x524B, 1), 0x1872);
    }
}
RS
lake exe generate wesl > "$tmp/crc16_ccitt_false.wgsl"
lake exe generate manifest > "$tmp/manifest.json"
mv "$tmp/lib.rs" "$dest/src/"
mv "$tmp/crc16_ccitt_false.wgsl" "$tmp/manifest.json" "$dest/"
