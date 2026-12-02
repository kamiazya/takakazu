#!/usr/bin/env bash
# Write the files of the xorshift32 model from the generator into DIR, for
# experiments/evident-kernels/generate-crate.sh, which moves them into crates/evident-kernels.
#
#   src/lib.rs        `generate rust-api` (the step and the safe API), then `pub mod host;`
#   src/host.rs       `generate rust-host` (the GPU seed buffer helper)
#   xorshift32.wgsl   `generate wesl` (plain WGSL, no WESL-only syntax)
#   manifest.json     `generate manifest` (claims, layer fingerprints and static cost)
#
# The `pub mod host;` line is the only text this script adds. It is not part of the mapping
# layer fingerprint.
#
# Usage: bash experiments/integer-prng/generate-crate.sh DIR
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
lake exe generate rust-api > "$tmp/lib.rs"
printf '\npub mod host;\n' >> "$tmp/lib.rs"
lake exe generate rust-host > "$tmp/host.rs"
lake exe generate wesl > "$tmp/xorshift32.wgsl"
lake exe generate manifest > "$tmp/manifest.json"
mv "$tmp/lib.rs" "$tmp/host.rs" "$dest/src/"
mv "$tmp/xorshift32.wgsl" "$tmp/manifest.json" "$dest/"
