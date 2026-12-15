#!/usr/bin/env bash
# Runs the WGSL rayleigh function of experiments/derive-rayleigh on Mesa lavapipe (the
# llvmpipe Vulkan driver, which runs on the CPU) on every f32 input from 1 to 10^6, and
# compares each result with the generated Rust function within the tolerance 43·u of
# DeriveRayleigh.sky_cpu_gpu (claims cpu_gpu_agreement_rust and cpu_gpu_agreement_wesl of
# derive-rayleigh).
#
# Usage: bash run-rayleigh.sh
#
# Requires what run.sh requires, and out/rayleigh.rs and out/rayleigh.wesl of
# experiments/derive-rayleigh (run its check.sh first). Steps: build the binary rayleigh
# (cargo feature rayleigh), run it on the generated WGSL (exit code 0), then a negative
# control: a copy of the WGSL whose constant 0.00124062 is changed to 0.00124063 (a relative
# change of about 8e-6, above the tolerance of 2.6e-6) must make it exit with 1. Last, the
# record of the run (record.sh): out/rayleigh-record.json must equal records/rayleigh.json,
# the date apart.
set -euo pipefail
cd "$(dirname "$0")"
. ./record.sh

gen=../../experiments/derive-rayleigh/out
for f in "$gen/rayleigh.rs" "$gen/rayleigh.wesl"; do
  [ -s "$f" ] || { echo "missing $f: run experiments/derive-rayleigh/check.sh first" >&2; exit 2; }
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

cargo build --release --locked --features rayleigh --bin rayleigh
bin=target/release/rayleigh

mkdir -p out
echo "== rayleigh: GPU against CPU"
"$bin" "$gen/rayleigh.wesl" | tee out/rayleigh.txt

echo "== negative control"
sed 's/0\.00124062/0.00124063/' "$gen/rayleigh.wesl" > out/rayleigh_mutant.wesl
grep -q '0\.00124063' out/rayleigh_mutant.wesl
set +e
"$bin" out/rayleigh_mutant.wesl > out/rayleigh_mutant.txt
code=$?
set -e
tail -n 2 out/rayleigh_mutant.txt
if [ "$code" != 1 ]; then
  echo "negative control: exit code $code, expected 1" >&2
  exit 1
fi
echo "negative control: the changed constant was found outside the tolerance"

echo "== record"
record_platform out/rayleigh-record.json out/rayleigh.txt
python3 "$tc" grab-all out/rayleigh-record.json "" out/rayleigh.txt \
  '^(?P<key>rayleigh): (?P<inputs>[0-9]+) inputs, (?P<outside>[0-9]+) outside 43u, (?P<identical>[0-9]+) bit-identical, .* formula = (?P<formula_error_u>[0-9.]+) u'
python3 "$tc" grab-all out/rayleigh-record.json "agree." out/rayleigh.txt "^(?P<key>rayleigh) f32 results: $agree_re"
check_record rayleigh out/rayleigh-record.json
