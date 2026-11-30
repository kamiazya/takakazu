#!/usr/bin/env bash
# Explain every difference between the evident-kernels crate and the per-model crates
# crates/xorshift32, crates/xorshift32-chip-word and crates/crc16-ccitt-false.
#
# For each file of a per-model crate other than Cargo.toml, prints where it is in
# evident-kernels and how the two relate:
#   same     the file is copied unchanged (Rust modules);
#   public   the WESL module equals the WGSL file with `fn ` at the start of a line
#            replaced by `public fn ` (and nothing else);
#   claims   the manifest equals the per-model manifest except for the lines of the claims
#            wesl_output_validates (replaced) and wesl_package_links (added), and has one
#            line for each of them.
# Then lists the files of evident-kernels that no per-model crate has: Cargo.toml and
# Cargo.lock (kept by hand and by cargo) and the files that generate-crate.sh writes itself
# (module declarations and the WESL packaging). Exit code 0 if every file is explained this way, 1 otherwise.
#
# Usage: bash experiments/evident-kernels/compare-legacy.sh [NEW_CRATE]
# NEW_CRATE defaults to crates/evident-kernels; the per-model crates are read from crates/.
set -euo pipefail

here="$(cd "$(dirname "$0")" && pwd)"
crates="$here/../../crates"
new="${1:-$crates/evident-kernels}"

# per-model file, file in evident-kernels, relation
mapping="\
xorshift32/src/lib.rs                         src/random/xorshift32.rs                    same
xorshift32/src/host.rs                        src/random/xorshift32/host.rs               same
xorshift32/xorshift32.wgsl                    src/shaders/random/xorshift32.wesl          public
xorshift32/manifest.json                      manifests/random/xorshift32.json            claims
xorshift32-chip-word/src/lib.rs               src/random/chip_word.rs                     same
xorshift32-chip-word/xorshift32_chip_word.wgsl src/shaders/random/chip_word.wesl          public
xorshift32-chip-word/manifest.json            manifests/random/chip_word.json             claims
crc16-ccitt-false/src/lib.rs                  src/checksum/crc16_ccitt_false.rs           same
crc16-ccitt-false/crc16_ccitt_false.wgsl      src/shaders/checksum/crc16_ccitt_false.wesl public
crc16-ccitt-false/manifest.json               manifests/checksum/crc16_ccitt_false.json   claims"

# Files of evident-kernels that no per-model crate has.
added="Cargo.toml Cargo.lock build.rs src/lib.rs src/random.rs src/checksum.rs"

status=0
explained=" $added "
while read -r old rel how; do
  explained+="$rel "
  case "$how" in
    same) if cmp -s "$crates/$old" "$new/$rel"; then ok=1; else ok=0; fi ;;
    public) if sed 's/^fn /public fn /' "$crates/$old" | cmp -s - "$new/$rel"; then ok=1; else ok=0; fi ;;
    claims)
      wesl_claims='^    {"claim": "wesl_\(output_validates\|package_links\)"'
      if cmp -s <(grep -v "$wesl_claims" "$crates/$old") <(grep -v "$wesl_claims" "$new/$rel") \
        && [ "$(grep -c '^    {"claim": "wesl_output_validates"' "$new/$rel")" -eq 1 ] \
        && [ "$(grep -c '^    {"claim": "wesl_package_links"' "$new/$rel")" -eq 1 ]; then
        ok=1
      else
        ok=0
      fi ;;
  esac
  if [ "$ok" -eq 1 ]; then
    echo "$how: crates/$old -> $rel"
  else
    echo "UNEXPLAINED: crates/$old -> $rel is not '$how'" >&2
    diff "$crates/$old" "$new/$rel" >&2 || true
    status=1
  fi
done <<< "$mapping"

# Every file of the per-model crates is mapped, except their hand-written Cargo.toml.
for c in xorshift32 xorshift32-chip-word crc16-ccitt-false; do
  while read -r f; do
    rel="${f#"$crates/"}"
    case "$rel" in */Cargo.toml|*/Cargo.lock|*/target/*) continue ;; esac
    grep -q "^$rel " <<< "$mapping" || { echo "UNEXPLAINED: crates/$rel has no counterpart" >&2; status=1; }
  done < <(find "$crates/$c" -type f)
done

# Every file of evident-kernels is mapped or added.
while read -r f; do
  rel="${f#"$new/"}"
  case "$rel" in target/*) continue ;; esac
  case "$explained" in
    *" $rel "*) ;;
    *) echo "UNEXPLAINED: $rel is in evident-kernels only" >&2; status=1 ;;
  esac
done < <(find "$new" -type f)
for f in $added; do
  [ -f "$new/$f" ] || { echo "missing: $f" >&2; status=1; }
  echo "added: $f"
done

exit "$status"
