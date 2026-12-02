#!/usr/bin/env bash
# Write the files of the xoshiro128 state update model from the generator into DIR, for
# experiments/evident-kernels/generate-crate.sh, which moves them into crates/evident-kernels.
#
#   src/lib.rs                 `generate rust` (the two functions), then unit tests
#   xoshiro128_state.wgsl      `generate wesl` (plain WGSL, no WESL-only syntax)
#   manifest.json              `generate manifest` (claims and static cost; no layer fingerprints)
#
# The unit test module at the end of src/lib.rs is the only text this script adds. Its
# expected values are the known values: the state {1, 2, 3, 4} is followed by
# {7, 0, 0x402, 0x3000}, and {0x9e3779b9, 0x7f4a7c15, 0xf39cc060, 0x5ced2a14} by
# {0xbd902fb8, 0x12e1c5cc, 0xf95393d9, 0x3ab0091d}. They are checked against the Lean
# reference (Xoshiro128State.reference_vectors) and against a Python implementation
# (check_vectors.py).
#
# Usage: bash experiments/xoshiro128-state/generate-crate.sh DIR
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
    use super::{xoshiro128_advance, xoshiro128_next};

    /// The known values: the state {1, 2, 3, 4}, and a state where every line changes bits.
    #[test]
    fn known_values() {
        assert_eq!(xoshiro128_next(1, 2, 3, 4), [7, 0, 0x402, 0x3000]);
        assert_eq!(
            xoshiro128_next(0x9e37_79b9, 0x7f4a_7c15, 0xf39c_c060, 0x5ced_2a14),
            [0xbd90_2fb8, 0x12e1_c5cc, 0xf953_93d9, 0x3ab0_091d]
        );
        let mut state = [1, 2, 3, 4];
        xoshiro128_advance(&mut state);
        assert_eq!(state, [7, 0, 0x402, 0x3000]);
        xoshiro128_advance(&mut state);
        assert_eq!(state, xoshiro128_next(7, 0, 0x402, 0x3000));
    }
}
RS
lake exe generate wesl > "$tmp/xoshiro128_state.wgsl"
lake exe generate manifest > "$tmp/manifest.json"
mv "$tmp/lib.rs" "$dest/src/"
mv "$tmp/xoshiro128_state.wgsl" "$tmp/manifest.json" "$dest/"
