#!/usr/bin/env bash
# Regenerate the xorshift32 crate from the model: every file of the crate except Cargo.toml,
# which is written by hand (package metadata and the release version).
#
#   src/lib.rs        `generate rust-api` (the step and the safe API), then `pub mod host;`
#   src/host.rs       `generate rust-host` (the GPU seed buffer helper)
#   xorshift32.wgsl   `generate wesl` (plain WGSL, no WESL-only syntax)
#   manifest.json     `generate manifest` (claims and layer fingerprints)
#
# The `pub mod host;` line is the only text this script adds. It is not part of the mapping
# layer fingerprint.
#
# Usage: bash experiments/integer-prng/generate-crate.sh [DIR]
# DIR defaults to crates/xorshift32 at the repository root. Commit the result.
set -euo pipefail

here="$(cd "$(dirname "$0")" && pwd)"
dest="${1:-$here/../../crates/xorshift32}"
if [ -d "$HOME/.elan/bin" ]; then
  export PATH="$HOME/.elan/bin:$PATH"
fi

mkdir -p "$dest/src"
dest="$(cd "$dest" && pwd)"
cd "$here"
# Write to temporary files first, so that a failing generator leaves the crate unchanged.
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
lake exe generate rust-api > "$tmp/lib.rs"
printf '\npub mod host;\n' >> "$tmp/lib.rs"
lake exe generate rust-host > "$tmp/host.rs"
lake exe generate wesl > "$tmp/xorshift32.wgsl"
lake exe generate manifest > "$tmp/manifest.json"
mv "$tmp/lib.rs" "$tmp/host.rs" "$dest/src/"
mv "$tmp/xorshift32.wgsl" "$tmp/manifest.json" "$dest/"
