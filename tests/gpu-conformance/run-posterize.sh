#!/usr/bin/env bash
# Runs the WGSL posterize function of experiments/posterize-f32 on Mesa lavapipe (the llvmpipe
# Vulkan driver, which runs on the CPU) on the inputs of its `generate vectors` and on every one
# of the 2^32 f32 bit patterns, and compares each result with the generated Rust function
# (claim gpu_values of posterize-f32). Inputs outside the claim of the WGSL function (a NaN, an
# infinity or a subnormal x) are run but not compared; on the others the results must be equal
# under the equality of scripts/f32_results.rs (the same bits on results that are not NaN; a NaN
# for a NaN), the sign of a zero apart (src/bin/posterize.rs). The record holds the counts of that
# equality (agree.*: results compared, both NaN, of those with different bits, mismatched).
#
# Usage: bash run-posterize.sh
#
# Requires what run.sh requires, and out/posterize_f32.rs, out/posterize_f32.wesl and
# out/vectors.txt of experiments/posterize-f32 (run its check.sh first). Steps: build the binary
# posterize (cargo feature posterize), run it on the generated WGSL (exit code 0), then a
# negative control: a copy of the WGSL whose upper bound of the clamp is compared as 2 instead
# of 1 (`(1.) < (m)` replaced by `(2.) < (m)`) must make it exit with 1. Last, the record of the
# run (record.sh): out/posterize-record.json must equal records/posterize.json, the date apart.
set -euo pipefail
cd "$(dirname "$0")"
. ./record.sh

gen=../../experiments/posterize-f32/out
for f in "$gen/posterize_f32.rs" "$gen/posterize_f32.wesl" "$gen/vectors.txt"; do
  [ -s "$f" ] || { echo "missing $f: run experiments/posterize-f32/check.sh first" >&2; exit 2; }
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

cargo build --release --locked --features posterize --bin posterize
bin=target/release/posterize

mkdir -p out
echo "== posterize: GPU against CPU"
"$bin" "$gen/posterize_f32.wesl" "$gen/vectors.txt" | tee out/posterize.txt

echo "== negative control"
sed 's/(1\.) < (m)/(2.) < (m)/' "$gen/posterize_f32.wesl" > out/posterize_mutant.wesl
grep -qF '(2.) < (m)' out/posterize_mutant.wesl
set +e
"$bin" out/posterize_mutant.wesl "$gen/vectors.txt" > out/posterize_mutant.txt
code=$?
set -e
grep -E '^(vectors|exhaustive):' out/posterize_mutant.txt
if [ "$code" != 1 ]; then
  echo "negative control: exit code $code, expected 1" >&2
  exit 1
fi
echo "negative control: the upper bound of the clamp compared as 2 was found to differ"

echo "== record"
record_platform out/posterize-record.json out/posterize.txt
python3 "$tc" grab-all out/posterize-record.json "" out/posterize.txt \
  '^(?P<key>vectors|exhaustive): (?P<items>[0-9]+) inputs, (?P<compared>[0-9]+) compared, (?P<mismatched>[0-9]+) mismatched, (?P<identical>[0-9]+) bit-identical, (?P<zero_sign>[0-9]+) differ only in the sign of zero$'
python3 "$tc" grab-all out/posterize-record.json "agree." out/posterize.txt \
  "^(?P<key>vectors|exhaustive) f32 results: $agree_re"
python3 "$tc" grab-all out/posterize-record.json "mutant." out/posterize_mutant.txt \
  '^(?P<key>vectors|exhaustive): [0-9]+ inputs, [0-9]+ compared, (?P<mismatched>[0-9]+) mismatched,'
check_record posterize out/posterize-record.json
