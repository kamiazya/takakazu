#!/usr/bin/env bash
# Write the files of the bounded-u32 model from the generator into DIR, for
# experiments/evident-kernels/generate-crate.sh, which moves them into crates/evident-kernels.
#
#   src/lib.rs          `generate rust` (the function), then unit tests
#   bounded_u32.wgsl    `generate wesl` (plain WGSL, no WESL-only syntax)
#   manifest.json       `generate manifest` (claims and static cost; no layer fingerprints)
#
# The unit test module at the end of src/lib.rs is the only text this script adds. Its
# expected values are the known values: with the bound 3, the candidate 0 is rejected and 1
# is accepted with the value 1; a bound of 0 gives the value 0, accepted. They are checked
# against the Lean reference (BoundedU32.reference_vectors) and against a Python
# implementation (check_vectors.py). The test also draws values below 10 with the caller's
# loop, from candidates of xorshift32.
#
# Usage: bash experiments/bounded-u32/generate-crate.sh DIR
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
    use super::bounded_u32_try;

    /// The known values: the bound 3, whose threshold 2^32 mod 3 is 1, and the bound 0.
    #[test]
    fn known_values() {
        assert_eq!(bounded_u32_try(0, 3), [0, 0]);
        assert_eq!(bounded_u32_try(1, 3), [1, 1]);
        assert_eq!(bounded_u32_try(0xffff_ffff, 3), [0, 1]);
        assert_eq!(bounded_u32_try(12345, 0), [0, 1]);
    }

    /// The caller's loop: draw candidates until one is accepted. Every value is below the
    /// bound. A try with the bound 10 rejects only the 6 candidates below 2^32 mod 10, so
    /// the test fails, rather than loop for ever, if 64 tries in a row are rejected.
    #[test]
    fn caller_loop() {
        let mut x: u32 = 1;
        for _ in 0..1000 {
            let mut value = None;
            for _ in 0..64 {
                x ^= x << 13;
                x ^= x >> 17;
                x ^= x << 5;
                let [v, accepted] = bounded_u32_try(x, 10);
                if accepted == 1 {
                    value = Some(v);
                    break;
                }
            }
            assert!(value.expect("64 tries rejected") < 10);
        }
    }
}
RS
lake exe generate wesl > "$tmp/bounded_u32.wgsl"
lake exe generate manifest > "$tmp/manifest.json"
mv "$tmp/lib.rs" "$dest/src/"
mv "$tmp/bounded_u32.wgsl" "$tmp/manifest.json" "$dest/"
