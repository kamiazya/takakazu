#!/usr/bin/env bash
# Runs the WGSL functions fir_floor and fir_nearest of experiments/fixed-point (a 5-tap linear
# filter in fixed point, written with u32 products, sums, shifts and bit operations) on Mesa
# lavapipe (the llvmpipe Vulkan driver, which runs on the CPU), and compares every output word
# with the generated Rust functions, bitwise (claims cpu_gpu_agreement_rust and
# cpu_gpu_agreement_wesl of experiments/fixed-point).
#
# Usage: bash run-fixed-point.sh [RANDOM_COUNT]
#
# Requires what run.sh requires, and out/ of experiments/fixed-point (run its check.sh first).
# Steps: build the binary fixed_point (cargo feature fixed-point), run it on the vectors and
# random sets (exit code 0), then two negative controls: a copy of the WGSL whose arithmetic
# shift is by 12 in place of 13, and a copy whose rounding drops the parity term `q & 1u`, must
# each make it exit with 1 with mismatched words in both sets. Last, the record of the run
# (record.sh): out/fixed-point-record.json must equal records/fixed-point.json, the date apart.
set -euo pipefail
cd "$(dirname "$0")"
. ./record.sh

gen=../../experiments/fixed-point/out
for f in "$gen/fixed_point.rs" "$gen/fixed_point.wesl" "$gen/vectors.txt"; do
  [ -s "$f" ] || { echo "missing $f: run experiments/fixed-point/check.sh first" >&2; exit 2; }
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

cargo build --release --locked --features fixed-point --bin fixed_point
bin=target/release/fixed_point

mkdir -p out
echo "== fixed-point filter: GPU against CPU"
"$bin" "$gen/fixed_point.wesl" "$gen/vectors.txt" ${1:+"$1"} | tee out/fixed-point.txt

# expect_mismatch NAME FILE: the program on FILE must exit with 1, with mismatched GPU words in
# both sets.
expect_mismatch() {
  local code
  set +e
  "$bin" "$2" "$gen/vectors.txt" 65536 > "out/$1.txt"
  code=$?
  set -e
  grep -E '^fixed_point ' "out/$1.txt"
  if [ "$code" != 1 ] || grep -qE '^fixed_point [a-z]+: [0-9]+ inputs, 0 mismatched words' "out/$1.txt"; then
    echo "negative control $1: exit code $code, expected 1 with mismatched GPU words in both sets" >&2
    exit 1
  fi
  echo "negative control $1: found"
}

# mutated NAME FROM TO: a copy of the WGSL with every FROM replaced by TO, which must differ.
mutated() {
  python3 - "$2" "$3" "$gen/fixed_point.wesl" "out/$1.wesl" <<'PY'
import sys
old, new, src, dst = sys.argv[1:]
text = open(src).read()
if text.count(old) == 0:
    sys.exit(f"the text to mutate does not occur: {old}")
open(dst, "w").write(text.replace(old, new))
PY
}

echo "== negative control: the arithmetic shift by 12"
mutated fixed_point_shift12 '>> 13u) ^ m' '>> 12u) ^ m'
expect_mismatch fixed_point_shift12 out/fixed_point_shift12.wesl

echo "== negative control: the parity term of the rounding dropped"
mutated fixed_point_noparity ' + (q & 1u)) >> 13u' ') >> 13u'
expect_mismatch fixed_point_noparity out/fixed_point_noparity.wesl

echo "== record"
record_platform out/fixed-point-record.json out/fixed-point.txt
python3 "$tc" grab-all out/fixed-point-record.json fixed_point. out/fixed-point.txt \
  '^fixed_point (?P<key>[a-z]+): (?P<inputs>[0-9]+) inputs, (?P<mismatched>[0-9]+) mismatched words'
check_record fixed-point out/fixed-point-record.json
