#!/usr/bin/env bash
# Runs the two forms of the wave step of experiments/storage-lowering on Mesa lavapipe (the
# llvmpipe Vulkan driver, which runs on the CPU): the per-cell compute entry point over storage
# buffers and the loop form called by one invocation, on 8 x 8 and 64 x 64 grids, and compares
# every output value with the Rust loop form and with the vectors of the Lean loop program, bit
# for bit (src/bin/storage.rs). It also times one step of each form; the times are printed, not
# recorded, since they vary from run to run.
#
# Usage: bash run-storage.sh [RANDOM_COUNT [STEPS]]
#
# Requires what run.sh requires, and out/default and out/n64 of experiments/storage-lowering
# (run its check.sh first). Steps: build the binary storage (cargo feature storage-lowering),
# run it (exit code 0; the kernel without the bounds check must differ from the CPU on the
# vectors of the 8 x 8 grid), then a negative control: a copy of the 8 x 8 kernel whose
# coefficient 0.2 is changed to 0.21 must make it exit with 1. Last, the record of the run
# (record.sh): out/storage-record.json must equal records/storage.json, the date apart.
set -euo pipefail
cd "$(dirname "$0")"
. ./record.sh

gen=../storage-lowering/out
for f in "$gen/default/wave_kernel.wgsl" "$gen/default/wave_kernel_no_bounds.wgsl" "$gen/default/wave_loop.wesl" \
  "$gen/default/wave_loop.rs" "$gen/default/vectors.txt" "$gen/n64/wave_kernel.wgsl" "$gen/n64/wave_loop.wesl" \
  "$gen/n64/wave_loop.rs" "$gen/n64/vectors.txt"; do
  [ -s "$f" ] || { echo "missing $f: run experiments/storage-lowering/check.sh first" >&2; exit 2; }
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

cargo build --release --locked --features storage-lowering --bin storage
bin=target/release/storage

mkdir -p out
echo "== storage: both forms on the GPU against the CPU"
"$bin" "$gen/default" "$gen/n64" ${1:+"$1"} ${2:+"$2"} | tee out/storage.txt

echo "== negative control: a changed coefficient"
mkdir -p out/storage-mutant/default
cp "$gen/default/wave_loop.wesl" "$gen/default/vectors.txt" "$gen/default/wave_kernel_no_bounds.wgsl" \
  out/storage-mutant/default/
sed 's/(0\.2) \*/(0.21) */' "$gen/default/wave_kernel.wgsl" > out/storage-mutant/default/wave_kernel.wgsl
grep -q '(0\.21) \*' out/storage-mutant/default/wave_kernel.wgsl
set +e
"$bin" out/storage-mutant/default "$gen/n64" 64 1 > out/storage-mutant.txt
code=$?
set -e
grep -E '^storage n8 ' out/storage-mutant.txt
if [ "$code" != 1 ] || grep -qE '^storage n8 (vectors|unit): .* 0 kernel mismatched' out/storage-mutant.txt; then
  echo "negative control: exit code $code, expected 1 with kernel mismatches in every 8 x 8 set" >&2
  exit 1
fi
echo "negative control: the changed coefficient was found"

echo "== record"
record_platform out/storage-record.json out/storage.txt
python3 "$tc" grab-all out/storage-record.json storage. out/storage.txt \
  '^(?P<key>storage n[0-9]+ [a-z]+): (?P<pairs>[0-9]+) pairs, (?P<kernel>[0-9]+) kernel mismatched, (?P<loop>[0-9]+) loop mismatched, (?P<lean>[0-9]+) lean mismatched$'
python3 "$tc" grab-all out/storage-record.json storage.agree. out/storage.txt \
  "^(?P<key>storage n[0-9]+ [a-z]+ (kernel|loop|lean)): $agree_re"
python3 "$tc" grab-all out/storage-record.json control. out/storage.txt \
  '^(?P<key>storage n[0-9]+ control): (?P<pairs>[0-9]+) pairs, (?P<differ>[0-9]+) differ$'
check_record storage out/storage-record.json
