#!/usr/bin/env bash
# Runs the WGSL function splitmix64_next of experiments/splitmix64 (one step of SplitMix64,
# each 64-bit value as two u32 words) on Mesa lavapipe (the llvmpipe Vulkan driver, which runs
# on the CPU), and compares every output word with the generated Rust function (bitwise: the
# step is u32 integer arithmetic) and the Rust function with a native u64 implementation.
#
# Usage: bash run-splitmix64.sh [RANDOM_COUNT]
#
# Requires what run.sh requires, and out/ of experiments/splitmix64 (run its check.sh first).
# Steps: build the binary splitmix64 (cargo feature splitmix64), run it on the vectors and
# random sets (exit code 0), then two negative controls: a copy of the WGSL whose carry of the
# increment, `select(0u, 1u, ...)`, is changed to `select(0u, 0u, ...)` must make it exit with
# 1 with mismatched words in both sets, and so must a copy whose first product by the 16-bit
# half 7396 of the first multiplier is changed to 7397. Last, the record of the run (record.sh):
# out/splitmix64-record.json must equal records/splitmix64.json, the date apart.
set -euo pipefail
cd "$(dirname "$0")"
. ./record.sh

gen=../../experiments/splitmix64/out
for f in "$gen/splitmix64.rs" "$gen/splitmix64.wesl" "$gen/vectors.txt"; do
  [ -s "$f" ] || { echo "missing $f: run experiments/splitmix64/check.sh first" >&2; exit 2; }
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

cargo build --release --locked --features splitmix64 --bin splitmix64
bin=target/release/splitmix64

mkdir -p out
echo "== splitmix64: GPU against CPU"
"$bin" "$gen/splitmix64.wesl" "$gen/vectors.txt" ${1:+"$1"} | tee out/splitmix64.txt

# expect_mismatch NAME FILE: the program on FILE must exit with 1, with mismatched GPU words in
# both sets and none of the CPU words differing from the native implementation.
expect_mismatch() {
  local code
  set +e
  "$bin" "$2" "$gen/vectors.txt" 4096 > "out/$1.txt"
  code=$?
  set -e
  grep -E '^splitmix64 ' "out/$1.txt"
  if [ "$code" != 1 ] || grep -qE '^splitmix64 [a-z]+: [0-9]+ states, 0 mismatched words' "out/$1.txt" \
    || grep -qE ' [1-9][0-9]* native mismatched words' "out/$1.txt"; then
    echo "negative control $1: exit code $code, expected 1 with mismatched GPU words in both sets" >&2
    exit 1
  fi
  echo "negative control $1: found"
}

echo "== negative control: the carry of the increment dropped"
sed 's/select(0u, 1u, /select(0u, 0u, /' "$gen/splitmix64.wesl" > out/splitmix64_carry.wesl
grep -q 'select(0u, 0u, ' out/splitmix64_carry.wesl
expect_mismatch splitmix64_carry out/splitmix64_carry.wesl

echo "== negative control: one constant of a product changed"
sed '0,/\* 7396u/s//* 7397u/' "$gen/splitmix64.wesl" > out/splitmix64_const.wesl
grep -q '\* 7397u' out/splitmix64_const.wesl
expect_mismatch splitmix64_const out/splitmix64_const.wesl

echo "== record"
record_platform out/splitmix64-record.json out/splitmix64.txt
python3 "$tc" grab-all out/splitmix64-record.json splitmix64. out/splitmix64.txt \
  '^splitmix64 (?P<key>[a-z]+): (?P<states>[0-9]+) states, (?P<mismatched>[0-9]+) mismatched words, (?P<native_mismatched>[0-9]+) native mismatched words'
check_record splitmix64 out/splitmix64-record.json
