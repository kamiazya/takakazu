#!/usr/bin/env bash
# Regenerate the xorshift32-chip-word crate from the model: every file of the crate except
# Cargo.toml, which is written by hand (package metadata and the release version).
#
#   src/lib.rs                   `generate rust` (the two functions), then unit tests
#   xorshift32_chip_word.wgsl    `generate wesl` (plain WGSL, no WESL-only syntax)
#   manifest.json                `generate manifest` (claims; no layer fingerprints)
#
# The unit test module at the end of src/lib.rs is the only text this script adds. Its
# expected values are the known vectors: seed 0xd5976a94 gives chip word 0x5b8ee2c9 and
# state 0xb66351fb, and the chip word of 0xb66351fb is 0x41648457. They are checked against
# the Lean reference (ChipWord.chips_vectors) and against a Python implementation
# (check_vectors.py).
#
# Usage: bash experiments/chip-word/generate-crate.sh [DIR]
# DIR defaults to crates/xorshift32-chip-word at the repository root. Commit the result.
set -euo pipefail

here="$(cd "$(dirname "$0")" && pwd)"
dest="${1:-$here/../../crates/xorshift32-chip-word}"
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
    use super::{xorshift32_chip_word, xorshift32_state32};

    /// The known vectors: two consecutive chip words from seed 0xd5976a94.
    #[test]
    fn known_vectors() {
        assert_eq!(xorshift32_chip_word(0xd597_6a94), 0x5b8e_e2c9);
        assert_eq!(xorshift32_state32(0xd597_6a94), 0xb663_51fb);
        assert_eq!(xorshift32_chip_word(0xb663_51fb), 0x4164_8457);
    }
}
RS
lake exe generate wesl > "$tmp/xorshift32_chip_word.wgsl"
lake exe generate manifest > "$tmp/manifest.json"
mv "$tmp/lib.rs" "$dest/src/"
mv "$tmp/xorshift32_chip_word.wgsl" "$tmp/manifest.json" "$dest/"
