#!/usr/bin/env bash
# Runs, on Mesa lavapipe (the llvmpipe Vulkan driver, which runs on the CPU), WGSL's built-in
# atan2 and the WGSL atan2_f32 function of experiments/f32-transcendentals on the pairs of its
# `generate atan2-vectors` (the special set V x V and 4000 pseudo-random pairs; S6 of its
# PREREGISTRATION-atan2.md): atan2_f32 is compared with the bits of the IR program on every pair
# (NaN as NaN); the built-in is observed at the pairs with a zero, an infinity or a NaN and
# compared with the values of section 4 there, and its bits are recorded.
#
# Usage: bash run-atan2.sh
#
# The run observes and records; it does not judge: the pairs where atan2_f32 differs from the
# IR program are recorded (the pre-registration predicted none; see records/atan2.json and the
# README). Requires what run.sh requires, and out/atan2_f32.wesl and out/atan2_vectors.txt of
# experiments/f32-transcendentals (run its check.sh first). Steps: build the binary atan2 (cargo
# feature atan2), run it on the generated WGSL, then a negative control: on a copy of the WGSL
# whose coefficient 1/5, (0.2), is replaced by (0.25), atan2_f32 must differ from the IR program
# on pseudo-random pairs (the line `atan2_f32 S3:` with mismatches). Last, the record of the run
# (record.sh): out/atan2-record.json must equal records/atan2.json, the date apart.
set -euo pipefail
cd "$(dirname "$0")"
. ./record.sh

gen=../f32-transcendentals/out
for f in "$gen/atan2_f32.wesl" "$gen/atan2_vectors.txt"; do
  [ -s "$f" ] || { echo "missing $f: run experiments/f32-transcendentals/check.sh first" >&2; exit 2; }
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

cargo build --release --locked --features atan2 --bin atan2
bin=target/release/atan2

mkdir -p out
echo "== atan2: the built-in and atan2_f32 on the GPU"
"$bin" "$gen/atan2_f32.wesl" "$gen/atan2_vectors.txt" | tee out/atan2.txt

echo "== negative control"
sed 's/((0\.2) - /((0.25) - /' "$gen/atan2_f32.wesl" > out/atan2_mutant.wesl
grep -q '((0\.25) - ' out/atan2_mutant.wesl
"$bin" out/atan2_mutant.wesl "$gen/atan2_vectors.txt" > out/atan2_mutant.txt
grep -E '^atan2_f32 (V x V|S3):' out/atan2_mutant.txt
if ! grep -qE '^atan2_f32 S3: .*, [1-9][0-9]* mismatched$' out/atan2_mutant.txt; then
  echo "negative control: the coefficient 1/5 as 1/4 gave the bits of the IR program" >&2
  exit 1
fi
echo "negative control: the coefficient 1/5 as 1/4 was found to differ from the IR program"

echo "== record"
record_platform out/atan2-record.json out/atan2.txt
python3 "$tc" grab-all out/atan2-record.json "" out/atan2.txt "^(?P<key>atan2_f32 V x V|atan2_f32 S3|builtin atan2 special pairs against section 4): $agree_re"
python3 "$tc" grab out/atan2-record.json builtin.bits out/atan2.txt '^builtin bits: (.*)$'
python3 "$tc" grab out/atan2-record.json differs out/atan2.txt '^atan2_f32 differs: (.*)$'
check_record atan2 out/atan2-record.json
