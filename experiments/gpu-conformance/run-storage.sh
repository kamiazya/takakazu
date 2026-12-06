#!/usr/bin/env bash
# Runs the two forms of the wave step of experiments/storage-lowering on Mesa lavapipe (the
# llvmpipe Vulkan driver, which runs on the CPU): the per-cell compute entry point over storage
# buffers and the loop form called by one invocation, on 8 x 8 and 64 x 64 grids, and compares
# every output value with the Rust loop form and with the vectors of the Lean loop program, bit
# for bit (src/bin/storage.rs). It also times one step of each form; the times are recorded
# under keys measured. as information and are not compared, since they vary between runs.
# run.sh runs this script last, so the gpu-conformance workflow runs it.
#
# Usage: bash run-storage.sh [RANDOM_COUNT [STEPS]]
#
# Requires what run.sh requires, and lake (elan, the toolchain of experiments/storage-lowering).
# Steps: generate the inputs into out/default and out/n64 of experiments/storage-lowering with
# `lake exe generate` (the commands of its check.sh, which also checks them with naga and Lean);
# build the binary storage (cargo feature storage-lowering), run it (exit code 0; the kernel
# without the bounds check must differ from the CPU on the vectors of the 8 x 8 grid), then a
# negative control: a copy of the 8 x 8 kernel whose coefficient 0.2 is changed to 0.21 must
# make it exit with 1. Last, the record of the run (record.sh): out/storage-record.json must
# equal records/storage.json, the date and the keys measured. (the times of one step, and the
# machine they were measured on) apart: both are copied to out/ without the keys measured. and
# the copies are compared (every other key, timing. included, is compared).
set -euo pipefail
cd "$(dirname "$0")"
. ./record.sh

if [ -d "$HOME/.elan/bin" ]; then
  export PATH="$HOME/.elan/bin:$PATH"
fi
command -v lake > /dev/null || { echo "lake not found: install elan (see experiments/storage-lowering)" >&2; exit 2; }

gen=../storage-lowering/out
echo "== generate the two forms (experiments/storage-lowering, lake exe generate)"
mkdir -p "$gen/default" "$gen/n64"
(
  cd ../storage-lowering
  lake exe generate kernel > out/default/wave_kernel.wgsl
  lake exe generate kernel-no-bounds > out/default/wave_kernel_no_bounds.wgsl
  lake exe generate loop-wesl > out/default/wave_loop.wesl
  lake exe generate rust > out/default/wave_loop.rs
  lake exe generate vectors > out/default/vectors.txt
  lake exe generate --n 64 kernel > out/n64/wave_kernel.wgsl
  lake exe generate --n 64 loop-wesl > out/n64/wave_loop.wesl
  lake exe generate --n 64 rust > out/n64/wave_loop.rs
  lake exe generate --n 64 --count 4 vectors > out/n64/vectors.txt
)
for f in "$gen/default/wave_kernel.wgsl" "$gen/default/wave_kernel_no_bounds.wgsl" "$gen/default/wave_loop.wesl" \
  "$gen/default/wave_loop.rs" "$gen/default/vectors.txt" "$gen/n64/wave_kernel.wgsl" "$gen/n64/wave_loop.wesl" \
  "$gen/n64/wave_loop.rs" "$gen/n64/vectors.txt"; do
  [ -s "$f" ] || { echo "generated file is empty: $f" >&2; exit 2; }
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
python3 "$tc" grab-all out/storage-record.json timing. out/storage.txt \
  '^(?P<key>timing n[0-9]+): (?P<steps>[0-9]+) steps, per-cell [0-9.]+ ms per step, loop [0-9.]+ ms per step, (?P<mismatched>[0-9]+) mismatched$'
# Measured, not compared (dropped before the comparison below): the time of one step of each
# form, and the machine it was measured on (the adapter and driver are the compared keys above).
python3 "$tc" grab-all out/storage-record.json measured.time. out/storage.txt \
  '^timing (?P<key>n[0-9]+): [0-9]+ steps, per-cell (?P<per_cell_ms>[0-9.]+) ms per step, loop (?P<loop_ms>[0-9.]+) ms per step'
cpu=$(sed -n 's/^model name[[:space:]]*: //p' /proc/cpuinfo 2> /dev/null | head -n 1)
python3 "$tc" set out/storage-record.json measured.cpu "${cpu:-unknown} ($(nproc) logical CPUs)"
if [ "${GITHUB_ACTIONS:-}" = true ]; then
  runner="GitHub Actions, ${RUNNER_ENVIRONMENT:-unknown} runner, image ${ImageOS:-unknown} ${ImageVersion:-unknown}"
else
  runner="not CI"
fi
python3 "$tc" set out/storage-record.json measured.runner "$runner"
# The times are information, not compared: drop the keys measured. from the committed and the
# observed record, and compare the copies (tested-claims.py same, which ignores the date only).
drop_measured() {
  python3 -I -c 'import json, sys
r = {k: v for k, v in json.load(open(sys.argv[1])).items() if not k.startswith("measured.")}
with open(sys.argv[2], "w") as f:
    json.dump(r, f, indent=2, sort_keys=True)
    f.write("\n")' "$1" "$2"
}
drop_measured records/storage.json out/storage-committed-compared.json
drop_measured out/storage-record.json out/storage-observed-compared.json
python3 "$tc" same out/storage-committed-compared.json out/storage-observed-compared.json || {
  echo "the run differs from records/storage.json (keys measured. apart). If this run is the one to claim," \
    "copy out/storage-record.json (with its keys measured.) to records/storage.json and update the claims." >&2
  exit 1
}
