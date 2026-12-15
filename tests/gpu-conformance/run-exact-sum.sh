#!/usr/bin/env bash
# Runs the hand-written WGSL prototype of experiments/exact-sum (an exact accumulator of f32
# values in ten u32 words, reduced over invocations and workgroups, rounded once) on Mesa
# lavapipe (the llvmpipe Vulkan driver, which runs on the CPU), and compares every result word
# with the test vectors of the Lean model and with the hand-written Rust prototype.
#
# Usage: bash run-exact-sum.sh [RANDOM_LISTS]
#
# Requires what run.sh requires, and out/vectors.txt of experiments/exact-sum (run its check.sh
# first). Steps: build the binary exact_sum (cargo feature exact-sum), run it on the vectors and
# random sets (exit code 0), then two negative controls: a copy of the WGSL whose merge drops the
# carry between words, and a copy that rounds ties away from zero (the test of the last bit of
# the significand dropped), must each make it exit with 1 with mismatched dispatches in the
# vectors set. Last, the record of the run (record.sh): out/exact-sum-record.json must equal
# records/exact-sum.json, the date apart.
set -euo pipefail
cd "$(dirname "$0")"
. ./record.sh

proto=../../experiments/exact-sum/prototype/exact_sum.wesl
vectors=../../experiments/exact-sum/out/vectors.txt
[ -s "$vectors" ] || { echo "missing $vectors: run experiments/exact-sum/check.sh first" >&2; exit 2; }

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

cargo build --release --locked --features exact-sum --bin exact_sum
bin=target/release/exact_sum

mkdir -p out
echo "== exact sum: GPU against the vectors and the CPU"
"$bin" "$proto" "$vectors" ${1:+"$1"} | tee out/exact-sum.txt

# expect_mismatch NAME FILE: the program on FILE must exit with 1, with mismatched dispatches
# in the vectors set.
expect_mismatch() {
  local code
  set +e
  "$bin" "$2" "$vectors" 3 > "out/$1.txt"
  code=$?
  set -e
  grep -E '^exact_sum ' "out/$1.txt"
  if [ "$code" != 1 ] || grep -qE '^exact_sum vectors: .* 0 mismatched$' "out/$1.txt"; then
    echo "negative control $1: exit code $code, expected 1 with mismatched dispatches in the vectors set" >&2
    exit 1
  fi
  echo "negative control $1: found"
}

echo "== negative control: the carry between words dropped in merge"
sed 's/    carry = c1 + c2;/    carry = 0u;/' "$proto" > out/exact_sum_nocarry.wesl
if cmp -s "$proto" out/exact_sum_nocarry.wesl; then
  echo "negative control nocarry: the substitution did not apply" >&2
  exit 1
fi
expect_mismatch exact_sum_nocarry out/exact_sum_nocarry.wesl

echo "== negative control: ties rounded away from zero"
sed 's/  if round_bit \&\& (sticky || (m0 \& 1u) == 1u) {/  if round_bit {/' "$proto" > out/exact_sum_tiesaway.wesl
if cmp -s "$proto" out/exact_sum_tiesaway.wesl; then
  echo "negative control tiesaway: the substitution did not apply" >&2
  exit 1
fi
expect_mismatch exact_sum_tiesaway out/exact_sum_tiesaway.wesl

echo "== record"
record_platform out/exact-sum-record.json out/exact-sum.txt
python3 "$tc" grab-all out/exact-sum-record.json exact_sum. out/exact-sum.txt \
  '^exact_sum (?P<key>[a-z]+): (?P<lists>[0-9]+) lists, (?P<dispatches>[0-9]+) dispatches, (?P<inputs>[0-9]+) inputs, (?P<mismatched>[0-9]+) mismatched$'
check_record exact-sum out/exact-sum-record.json
