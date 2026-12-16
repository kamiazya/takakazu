#!/usr/bin/env bash
# Runs the WGSL functions prefix_xor and prefix_xor_u64 of experiments/prefix-xor (the prefix
# XOR of a u32 mask, and of a u64 mask as two u32 words, with an incoming state bit) on Mesa
# lavapipe (the llvmpipe Vulkan driver, which runs on the CPU), and compares every output word
# with the generated Rust functions (bitwise: the functions are u32 integer arithmetic) and the
# Rust functions with a native implementation that walks the bits one at a time.
#
# Usage: bash run-prefix-xor.sh [RANDOM_COUNT]
#
# Requires what run.sh requires, and out/ of experiments/prefix-xor (run its check.sh first).
# Steps: build the binary prefix_xor (cargo feature prefix-xor), run it on the vectors and random
# sets (exit code 0), then two negative controls: a copy of the WGSL whose last shift of
# prefix_xor, `x4 << 16u`, is changed to `x4 << 15u` must make it exit with 1 with mismatched
# words in both sets, and so must a copy whose carry of prefix_xor_u64 from the lower word to
# the upper word, `m_lo >> 31u`, is changed to `m_lo >> 30u`. Last, the record of the run
# (record.sh): out/prefix-xor-record.json must equal records/prefix-xor.json, the date apart.
set -euo pipefail
cd "$(dirname "$0")"
. ./record.sh

gen=../../experiments/prefix-xor/out
for f in "$gen/prefix_xor.rs" "$gen/prefix_xor.wesl" "$gen/vectors.txt"; do
  [ -s "$f" ] || { echo "missing $f: run experiments/prefix-xor/check.sh first" >&2; exit 2; }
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

cargo build --release --locked --features prefix-xor --bin prefix_xor
bin=target/release/prefix_xor

mkdir -p out
echo "== prefix_xor and prefix_xor_u64: GPU against CPU"
"$bin" "$gen/prefix_xor.wesl" "$gen/vectors.txt" ${1:+"$1"} | tee out/prefix-xor.txt

# expect_mismatch NAME FILE: the program on FILE must exit with 1, with mismatched GPU words in
# both sets and none of the CPU words differing from the native implementation.
expect_mismatch() {
  local code
  set +e
  "$bin" "$2" "$gen/vectors.txt" 4096 > "out/$1.txt"
  code=$?
  set -e
  grep -E '^prefix_xor ' "out/$1.txt"
  if [ "$code" != 1 ] || grep -qE '^prefix_xor [a-z]+: [0-9]+ inputs, 0 mismatched words' "out/$1.txt" \
    || grep -qE ' [1-9][0-9]* native mismatched words' "out/$1.txt"; then
    echo "negative control $1: exit code $code, expected 1 with mismatched GPU words in both sets" >&2
    exit 1
  fi
  echo "negative control $1: found"
}

echo "== negative control: the last shift of prefix_xor changed"
sed 's/(x4 << 16u)/(x4 << 15u)/' "$gen/prefix_xor.wesl" > out/prefix_xor_shift.wesl
grep -q '(x4 << 15u)' out/prefix_xor_shift.wesl
expect_mismatch prefix_xor_shift out/prefix_xor_shift.wesl

echo "== negative control: the carry of prefix_xor_u64 taken from bit 30"
sed 's/let c = m_lo >> 31u;/let c = m_lo >> 30u;/' "$gen/prefix_xor.wesl" > out/prefix_xor_carry.wesl
grep -q 'let c = m_lo >> 30u;' out/prefix_xor_carry.wesl
expect_mismatch prefix_xor_carry out/prefix_xor_carry.wesl

echo "== record"
record_platform out/prefix-xor-record.json out/prefix-xor.txt
python3 "$tc" grab-all out/prefix-xor-record.json prefix_xor. out/prefix-xor.txt \
  '^prefix_xor (?P<key>[a-z]+): (?P<inputs>[0-9]+) inputs, (?P<mismatched>[0-9]+) mismatched words, (?P<native_mismatched>[0-9]+) native mismatched words'
check_record prefix-xor out/prefix-xor-record.json
