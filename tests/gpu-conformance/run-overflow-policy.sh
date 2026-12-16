#!/usr/bin/env bash
# Runs the WGSL functions of experiments/overflow-policy (the wrapping, saturating, checked and
# widening policies of the u32 and i32 sum and of the conversions between u32 and i32, written
# with the u32 sum, comparisons and select) on Mesa lavapipe (the llvmpipe Vulkan driver, which
# runs on the CPU), and compares every output word with the generated Rust functions (bitwise:
# the functions are u32 integer arithmetic) and the Rust functions with the operations of the
# Rust standard library.
#
# Usage: bash run-overflow-policy.sh [RANDOM_COUNT]
#
# Requires what run.sh requires, and out/ of experiments/overflow-policy (run its check.sh
# first). Steps: build the binary overflow_policy (cargo feature overflow-policy), run it on the
# vectors and random sets (exit code 0), then two negative controls: a copy of the WGSL whose
# u32_saturating_add returns the plain sum `a + b` (the overflow check dropped), and a copy whose
# signed overflow flag is read at bit 30 (`>> 30u`) in place of bit 31, must each make it exit
# with 1 with mismatched words in both sets. Last, the record of the run (record.sh):
# out/overflow-policy-record.json must equal records/overflow-policy.json, the date apart.
set -euo pipefail
cd "$(dirname "$0")"
. ./record.sh

gen=../../experiments/overflow-policy/out
for f in "$gen/overflow_policy.rs" "$gen/overflow_policy.wesl" "$gen/vectors.txt"; do
  [ -s "$f" ] || { echo "missing $f: run experiments/overflow-policy/check.sh first" >&2; exit 2; }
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

cargo build --release --locked --features overflow-policy --bin overflow_policy
bin=target/release/overflow_policy

mkdir -p out
echo "== overflow policies: GPU against CPU"
"$bin" "$gen/overflow_policy.wesl" "$gen/vectors.txt" ${1:+"$1"} | tee out/overflow-policy.txt

# expect_mismatch NAME FILE: the program on FILE must exit with 1, with mismatched GPU words in
# both sets and no CPU word differing from the standard library.
expect_mismatch() {
  local code
  set +e
  "$bin" "$2" "$gen/vectors.txt" 4096 > "out/$1.txt"
  code=$?
  set -e
  grep -E '^overflow_policy ' "out/$1.txt"
  if [ "$code" != 1 ] || grep -qE '^overflow_policy [a-z]+: [0-9]+ inputs, 0 mismatched words' "out/$1.txt" \
    || grep -qE ' [1-9][0-9]* native mismatched words' "out/$1.txt"; then
    echo "negative control $1: exit code $code, expected 1 with mismatched GPU words in both sets" >&2
    exit 1
  fi
  echo "negative control $1: found"
}

echo "== negative control: the overflow check of u32_saturating_add dropped"
sed 's/return select(a + b, 4294967295u, (a + b) < a);/return a + b;/' "$gen/overflow_policy.wesl" \
  > out/overflow_policy_unchecked.wesl
if cmp -s "$gen/overflow_policy.wesl" out/overflow_policy_unchecked.wesl; then
  echo "negative control unchecked: the substitution did not apply" >&2
  exit 1
fi
expect_mismatch overflow_policy_unchecked out/overflow_policy_unchecked.wesl

echo "== negative control: the signed overflow flag read at bit 30"
sed 's/(b ^ (a + b))) >> 31u)/(b ^ (a + b))) >> 30u)/g' "$gen/overflow_policy.wesl" \
  > out/overflow_policy_bit30.wesl
if cmp -s "$gen/overflow_policy.wesl" out/overflow_policy_bit30.wesl; then
  echo "negative control bit30: the substitution did not apply" >&2
  exit 1
fi
expect_mismatch overflow_policy_bit30 out/overflow_policy_bit30.wesl

echo "== record"
record_platform out/overflow-policy-record.json out/overflow-policy.txt
python3 "$tc" grab-all out/overflow-policy-record.json overflow_policy. out/overflow-policy.txt \
  '^overflow_policy (?P<key>[a-z]+): (?P<inputs>[0-9]+) inputs, (?P<mismatched>[0-9]+) mismatched words, (?P<native_mismatched>[0-9]+) native mismatched words'
check_record overflow-policy out/overflow-policy-record.json
