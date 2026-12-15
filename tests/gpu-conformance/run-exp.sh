#!/usr/bin/env bash
# Runs the WGSL exp_f32 function of experiments/exp-f32 on Mesa lavapipe (the llvmpipe Vulkan
# driver, which runs on the CPU) on the inputs of its `generate vectors` and on 16777216
# pseudo-random inputs of the domain |x| <= 87, and compares each result with the generated Rust
# function within the tolerance 17·u that the README of exp-f32 derives from the accuracy table
# of WGSL (claims cpu_gpu_agreement_rust and cpu_gpu_agreement_wesl of exp-f32).
#
# Usage: bash run-exp.sh
#
# Requires what run.sh requires, and out/exp_f32.rs, out/exp_f32.wesl and out/vectors.txt of
# experiments/exp-f32 (run its check.sh first). Steps: build the binary exp (cargo feature exp),
# run it on the generated WGSL (exit code 0), then a negative control: a copy of the WGSL whose
# last coefficient of the polynomial, 0.0001984126984126984 (1/7!), is replaced by 0.001984126984126984
# (ten times as large) must make it exit with 1. Last, the record of the run (record.sh):
# out/exp-record.json must equal records/exp.json, the date apart.
set -euo pipefail
cd "$(dirname "$0")"
. ./record.sh

gen=../../experiments/exp-f32/out
for f in "$gen/exp_f32.rs" "$gen/exp_f32.wesl" "$gen/vectors.txt"; do
  [ -s "$f" ] || { echo "missing $f: run experiments/exp-f32/check.sh first" >&2; exit 2; }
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

cargo build --release --locked --features exp --bin exp
bin=target/release/exp

mkdir -p out
echo "== exp_f32: GPU against CPU"
"$bin" "$gen/exp_f32.wesl" "$gen/vectors.txt" | tee out/exp.txt

echo "== negative control"
sed 's/(0\.0001984126984126984)/(0.001984126984126984)/' "$gen/exp_f32.wesl" > out/exp_mutant.wesl
grep -q '(0\.001984126984126984)' out/exp_mutant.wesl
set +e
"$bin" out/exp_mutant.wesl "$gen/vectors.txt" 1048576 > out/exp_mutant.txt
code=$?
set -e
tail -n 3 out/exp_mutant.txt
if [ "$code" != 1 ]; then
  echo "negative control: exit code $code, expected 1" >&2
  exit 1
fi
echo "negative control: the last coefficient times ten was found outside the tolerance"

echo "== record"
record_platform out/exp-record.json out/exp.txt
python3 "$tc" grab-all out/exp-record.json "" out/exp.txt \
  '^(?P<key>vectors|random): (?P<items>[0-9]+) inputs, (?P<domain>[0-9]+) in the domain, (?P<outside>[0-9]+) outside 17u, (?P<identical>[0-9]+) bit-identical, .* = (?P<max_u>[0-9.]+) u$'
python3 "$tc" grab-all out/exp-record.json "agree." out/exp.txt "^(?P<key>vectors|random) f32 results: $agree_re"
check_record exp out/exp-record.json
