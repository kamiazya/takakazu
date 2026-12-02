#!/usr/bin/env bash
# Write the files of the xoshiro128 output model from the generator into DIR, for
# experiments/evident-kernels/generate-crate.sh, which moves them into crates/evident-kernels.
#
#   src/lib.rs                 `generate rust` (the two functions), then unit tests
#   xoshiro128_output.wgsl     `generate wesl` (plain WGSL, no WESL-only syntax)
#   manifest.json              `generate manifest` (claims and static cost; no layer fingerprints)
#
# The unit test module at the end of src/lib.rs is the only text this script adds. Its
# expected values are the known values: 0x281 and 0x2d00 on the state {1, 2, 3, 4}, and
# 0x5f3260c7 and 0xe032c2e3 on the words 0x9e3779b9 and 0x7f4a7c15. They are checked against
# the Lean reference (Xoshiro128Output.reference_vectors) and against a Python implementation
# (check_vectors.py).
#
# Usage: bash experiments/xoshiro128-output/generate-crate.sh DIR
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
    use super::{xoshiro128pp_output, xoshiro128ss_output};

    /// The known values: the state {1, 2, 3, 4}, and words where the sum and the product
    /// wrap.
    #[test]
    fn known_values() {
        assert_eq!(xoshiro128pp_output(1, 4), 0x281);
        assert_eq!(xoshiro128ss_output(2), 0x2d00);
        assert_eq!(xoshiro128pp_output(0x9e37_79b9, 0x7f4a_7c15), 0x5f32_60c7);
        assert_eq!(xoshiro128ss_output(0x9e37_79b9), 0xe032_c2e3);
    }
}
RS
lake exe generate wesl > "$tmp/xoshiro128_output.wgsl"
lake exe generate manifest > "$tmp/manifest.json"
mv "$tmp/lib.rs" "$dest/src/"
mv "$tmp/xoshiro128_output.wgsl" "$tmp/manifest.json" "$dest/"
