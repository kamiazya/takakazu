#!/usr/bin/env bash
# Write the files of the CRC-16 model from the generator into DIR, for
# experiments/evident-kernels/generate-crate.sh, which moves them into crates/evident-kernels.
#
#   src/lib.rs                 `generate rust` (the CRC function), then a unit test
#   crc16_ccitt_false.wgsl     `generate wesl` (plain WGSL, no WESL-only syntax)
#   manifest.json              `generate manifest` (claims and static cost; no layer fingerprints)
#
# The unit test module at the end of src/lib.rs is the only text this script adds. Its
# expected value 0x1872 (bytes 52 4B 00 00 00 01) was computed with Python's
# binascii.crc_hqx(data, 0xFFFF), not with the Lean model.
#
# Usage: bash experiments/crc16/generate-crate.sh DIR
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
