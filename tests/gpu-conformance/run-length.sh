#!/usr/bin/env bash
# Runs the WGSL vector_length function of experiments/vector-length on Mesa lavapipe (the
# llvmpipe Vulkan driver, which runs on the CPU) on the pairs of its `generate vectors` and on
# 16777216 pseudo-random pairs of the domain 2^-62 <= |x|, |y| < 2^62, and compares each result
# with the generated Rust function within the tolerance 14·u that the README of vector-length
# derives from the accuracy table of WGSL (claims cpu_gpu_agreement_rust and
# cpu_gpu_agreement_wesl of vector-length).
#
# Usage: bash run-length.sh
#
# Requires what run.sh requires, and out/vector_length.rs, out/vector_length.wesl and
# out/vectors.txt of experiments/vector-length (run its check.sh first). Steps: build the binary
# length (cargo feature length), run it on the generated WGSL (exit code 0), then a negative
# control: a copy of the WGSL that computes y * x in place of y * y must make it exit with 1.
# Last, the record of the run (record.sh): out/length-record.json must equal records/length.json,
# the date apart.
set -euo pipefail
cd "$(dirname "$0")"
. ./record.sh

gen=../../experiments/vector-length/out
for f in "$gen/vector_length.rs" "$gen/vector_length.wesl" "$gen/vectors.txt"; do
  [ -s "$f" ] || { echo "missing $f: run experiments/vector-length/check.sh first" >&2; exit 2; }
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

cargo build --release --locked --features length --bin length
bin=target/release/length

mkdir -p out
echo "== vector_length: GPU against CPU"
"$bin" "$gen/vector_length.wesl" "$gen/vectors.txt" | tee out/length.txt

echo "== negative control"
sed 's/((y) \* (y))/((y) * (x))/' "$gen/vector_length.wesl" > out/length_mutant.wesl
grep -q '((y) \* (x))' out/length_mutant.wesl
set +e
"$bin" out/length_mutant.wesl "$gen/vectors.txt" 1048576 > out/length_mutant.txt
code=$?
set -e
tail -n 3 out/length_mutant.txt
if [ "$code" != 1 ]; then
  echo "negative control: exit code $code, expected 1" >&2
  exit 1
fi
echo "negative control: y * x in place of y * y was found outside the tolerance"

echo "== record"
record_platform out/length-record.json out/length.txt
python3 "$tc" grab-all out/length-record.json "" out/length.txt \
  '^(?P<key>vectors|random): (?P<pairs>[0-9]+) pairs, (?P<domain>[0-9]+) in the domain, (?P<outside>[0-9]+) outside 14u, (?P<identical>[0-9]+) bit-identical, .* = (?P<max_u>[0-9.]+) u$'
python3 "$tc" grab-all out/length-record.json "agree." out/length.txt "^(?P<key>vectors|random) f32 results: $agree_re"
check_record length out/length-record.json
