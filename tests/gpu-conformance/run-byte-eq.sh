#!/usr/bin/env bash
# Runs the WGSL function byte_eq_mask of experiments/swar-byte-eq (which bytes of a packed u32
# word equal a given byte, as a 4-bit mask, computed on the whole word at once) on Mesa lavapipe
# (the llvmpipe Vulkan driver, which runs on the CPU), and compares every output word with the
# generated Rust function (bitwise: the function is u32 integer arithmetic) and the Rust
# function with a native implementation that compares the bytes one at a time.
#
# Usage: bash run-byte-eq.sh [RANDOM_COUNT]
#
# Requires what run.sh requires, and out/ of experiments/swar-byte-eq (run its check.sh first).
# Steps: build the binary byte_eq (cargo feature byte-eq), run it on the vectors and random sets
# (exit code 0), then two negative controls: a copy of the WGSL whose carry guard has lost its
# mask, `(t & 2139062143u) + 2139062143u` changed to `t + 2139062143u`, must make it exit with 1
# with mismatched words in both sets, and so must a copy whose shift `m >> 28u` is changed to
# `m >> 27u`. Last, the record of the run (record.sh): out/byte-eq-record.json must equal
# records/byte-eq.json, the date apart.
set -euo pipefail
cd "$(dirname "$0")"
. ./record.sh

gen=../../experiments/swar-byte-eq/out
for f in "$gen/byte_eq.rs" "$gen/byte_eq.wesl" "$gen/vectors.txt"; do
  [ -s "$f" ] || { echo "missing $f: run experiments/swar-byte-eq/check.sh first" >&2; exit 2; }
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

cargo build --release --locked --features byte-eq --bin byte_eq
bin=target/release/byte_eq

mkdir -p out
echo "== byte_eq_mask: GPU against CPU"
"$bin" "$gen/byte_eq.wesl" "$gen/vectors.txt" ${1:+"$1"} | tee out/byte-eq.txt

# expect_mismatch NAME FILE: the program on FILE must exit with 1, with mismatched GPU words in
# both sets and none of the CPU words differing from the native implementation.
expect_mismatch() {
  local code
  set +e
  "$bin" "$2" "$gen/vectors.txt" 4096 > "out/$1.txt"
  code=$?
  set -e
  grep -E '^byte_eq ' "out/$1.txt"
  if [ "$code" != 1 ] || grep -qE '^byte_eq [a-z]+: [0-9]+ pairs, 0 mismatched words' "out/$1.txt" \
    || grep -qE ' [1-9][0-9]* native mismatched words' "out/$1.txt"; then
    echo "negative control $1: exit code $code, expected 1 with mismatched GPU words in both sets" >&2
    exit 1
  fi
  echo "negative control $1: found"
}

echo "== negative control: the mask of the carry guard dropped"
sed 's/(t & 2139062143u) + 2139062143u/t + 2139062143u/' "$gen/byte_eq.wesl" > out/byte_eq_guard.wesl
grep -q '(t + 2139062143u)' out/byte_eq_guard.wesl
expect_mismatch byte_eq_guard out/byte_eq_guard.wesl

echo "== negative control: one shift amount changed"
sed 's/(m >> 28u)/(m >> 27u)/' "$gen/byte_eq.wesl" > out/byte_eq_shift.wesl
grep -q '(m >> 27u)' out/byte_eq_shift.wesl
expect_mismatch byte_eq_shift out/byte_eq_shift.wesl

echo "== record"
record_platform out/byte-eq-record.json out/byte-eq.txt
python3 "$tc" grab-all out/byte-eq-record.json byte_eq. out/byte-eq.txt \
  '^byte_eq (?P<key>[a-z]+): (?P<pairs>[0-9]+) pairs, (?P<mismatched>[0-9]+) mismatched words, (?P<native_mismatched>[0-9]+) native mismatched words'
check_record byte-eq out/byte-eq-record.json
