#!/usr/bin/env bash
# Runs the WGSL function tile_pattern_word of experiments/tile-pattern (an 8x8 bit pattern,
# scaled and tiled over the pixels of an image of bytes packed in u32 words, raising or lowering
# each byte with saturation; / and % by a guarded divisor and shifts by an expression) on Mesa
# lavapipe (the llvmpipe Vulkan driver, which runs on the CPU), and compares every output word
# with the generated Rust function (bitwise: the function is u32 integer arithmetic) and the
# Rust function with a native implementation written from the description of the model.
#
# Usage: bash run-tile-pattern.sh [RANDOM_COUNT]
#
# Requires what run.sh requires, and out/ of experiments/tile-pattern (run its check.sh first).
# Steps: build the binary tile_pattern (cargo feature tile-pattern), run it on the vectors and
# random sets (exit code 0), then two negative controls: a copy of the WGSL whose byte is read at
# the amount `(j << 3u) & 16u` in place of `(j << 3u) & 24u`, and a copy whose pattern bit is
# taken at the amount `k & 31u` in place of `(k ^ 4294967295u) & 31u`, must each make it exit
# with 1 with mismatched words in both sets. Last, the record of the run (record.sh):
# out/tile-pattern-record.json must equal records/tile-pattern.json, the date apart; it names
# the sha256 of the WGSL that was run (wgsl.sha256).
set -euo pipefail
cd "$(dirname "$0")"
. ./record.sh

gen=../../experiments/tile-pattern/out
for f in "$gen/tile_pattern.rs" "$gen/tile_pattern.wesl" "$gen/vectors.txt"; do
  [ -s "$f" ] || { echo "missing $f: run experiments/tile-pattern/check.sh first" >&2; exit 2; }
done

icd="${LVP_ICD:-/usr/share/vulkan/icd.d/lvp_icd.json}"
if [ ! -f "$icd" ]; then
  echo "lavapipe ICD not found: $icd (install mesa-vulkan-drivers, or set LVP_ICD)" >&2
  exit 2
fi
export VK_DRIVER_FILES="$icd" VK_ICD_FILENAMES="$icd"
echo "ICD: $icd"
if command -v dpkg-query > /dev/null; then
  dpkg-query -W -f='package: ${Package} ${Version}\n' mesa-vulkan-drivers libvulkan1 || true
fi
rustc --version

cargo build --release --locked --features tile-pattern --bin tile_pattern
bin=target/release/tile_pattern

mkdir -p out
echo "== tile_pattern_word: GPU against CPU"
"$bin" "$gen/tile_pattern.wesl" "$gen/vectors.txt" ${1:+"$1"} | tee out/tile-pattern.txt

# expect_mismatch NAME FILE: the program on FILE must exit with 1, with mismatched GPU words in
# both sets and none of the CPU words differing from the native implementation.
expect_mismatch() {
  local code
  set +e
  "$bin" "$2" "$gen/vectors.txt" 4096 > "out/$1.txt"
  code=$?
  set -e
  grep -E '^tile_pattern ' "out/$1.txt"
  if [ "$code" != 1 ] || grep -qE '^tile_pattern [a-z]+: [0-9]+ inputs, 0 mismatched words' "out/$1.txt" \
    || grep -qE ' [1-9][0-9]* native mismatched words' "out/$1.txt"; then
    echo "negative control $1: exit code $code, expected 1 with mismatched GPU words in both sets" >&2
    exit 1
  fi
  echo "negative control $1: found"
}

echo "== negative control: the byte read at a wrong position"
sed 's/(word >> ((j << 3u) \& 24u))/(word >> ((j << 3u) \& 16u))/' "$gen/tile_pattern.wesl" \
  > out/tile_pattern_byte.wesl
grep -q '(word >> ((j << 3u) & 16u))' out/tile_pattern_byte.wesl
expect_mismatch tile_pattern_byte out/tile_pattern_byte.wesl

echo "== negative control: the bit order of the pattern reversed"
sed 's/((k ^ 4294967295u) \& 31u)/(k \& 31u)/' "$gen/tile_pattern.wesl" > out/tile_pattern_bit.wesl
grep -q '>> (k & 31u)' out/tile_pattern_bit.wesl
expect_mismatch tile_pattern_bit out/tile_pattern_bit.wesl

echo "== record"
record_platform out/tile-pattern-record.json out/tile-pattern.txt
# The digest of the WGSL that was run, so a record names the code it was taken from.
python3 "$tc" set out/tile-pattern-record.json wgsl.sha256 \
  "$(sha256sum "$gen/tile_pattern.wesl" | cut -d' ' -f1)"
python3 "$tc" grab-all out/tile-pattern-record.json tile_pattern. out/tile-pattern.txt \
  '^tile_pattern (?P<key>[a-z]+): (?P<inputs>[0-9]+) inputs, (?P<mismatched>[0-9]+) mismatched words, (?P<native_mismatched>[0-9]+) native mismatched words'
check_record tile-pattern out/tile-pattern-record.json
