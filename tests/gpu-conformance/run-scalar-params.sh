#!/usr/bin/env bash
# Runs the WGSL function wave_step of experiments/scalar-params (one step of a damped 2-D wave
# equation on 8 x 8 f32 cells whose coefficients a, b and d are function parameters) on Mesa
# lavapipe (the llvmpipe Vulkan driver, which runs on the CPU), with the coefficients passed
# through a uniform binding, and compares every output value with the generated Rust function,
# bit for bit.
#
# Usage: bash run-scalar-params.sh [RANDOM_COUNT]
#
# Requires what run.sh requires, and out/ of experiments/scalar-params (run its check.sh first,
# which also writes the mutated lowerings to out/mutants/). Steps: build the binary
# scalar_params (cargo feature scalar-params), run it on every parameter set of the vectors
# (exit code 0), then two negative controls, the code of the mutated lowerings of
# experiments/scalar-params: swap (the parameters a and b exchanged in the signature) and
# as_element (a read as a cell of cur) must each make it exit with 1, with mismatched values in
# every set whose coefficients are finite. Last, the record of the run (record.sh):
# out/scalar-params-record.json must equal records/scalar-params.json, the date apart.
set -euo pipefail
cd "$(dirname "$0")"
. ./record.sh

gen=../../experiments/scalar-params/out
for f in "$gen/scalar_params.rs" "$gen/scalar_params.wesl" "$gen/vectors.txt" \
  "$gen/mutants/swap/scalar_params.wesl" "$gen/mutants/as_element/scalar_params.wesl"; do
  [ -s "$f" ] || { echo "missing $f: run experiments/scalar-params/check.sh first" >&2; exit 2; }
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

cargo build --release --locked --features scalar-params --bin scalar_params
bin=target/release/scalar_params

mkdir -p out
echo "== scalar_params: GPU against CPU"
"$bin" "$gen/scalar_params.wesl" "$gen/vectors.txt" ${1:+"$1"} | tee out/scalar-params.txt

# expect_mismatch NAME FILE: the program must exit with 1 on FILE, with mismatches in every set
# that has compared pairs.
expect_mismatch() {
  set +e
  "$bin" "$2" "$gen/vectors.txt" > "out/$1.txt"
  local code=$?
  set -e
  grep -E '^wave_step ' "out/$1.txt"
  if [ "$code" != 1 ] || grep -E '^wave_step ' "out/$1.txt" | grep -vE ' 0 compared,' \
    | grep -qE ' 0 mismatched values'; then
    echo "negative control $1: exit code $code, expected 1 with mismatches in every compared set" >&2
    exit 1
  fi
}

for m in swap as_element; do
  echo "== negative control: the mutated lowering $m"
  expect_mismatch "scalar-params-$m" "$gen/mutants/$m/scalar_params.wesl"
  echo "negative control: the mutant $m was found"
done

echo "== record"
record_platform out/scalar-params-record.json out/scalar-params.txt
python3 "$tc" grab-all out/scalar-params-record.json scalar-params. out/scalar-params.txt \
  '^wave_step (?P<key>[a-z_]+): (?P<pairs>[0-9]+) pairs, (?P<compared>[0-9]+) compared, (?P<mismatched>[0-9]+) mismatched values, (?P<identical_other>[0-9]+) of (?P<other>[0-9]+) other pairs identical'
python3 "$tc" grab-all out/scalar-params-record.json scalar-params.agree. out/scalar-params.txt \
  "^wave_step (?P<key>[a-z_]+ (compared|other) values): $agree_re"
for m in swap as_element; do
  python3 "$tc" grab-all out/scalar-params-record.json "mutant.$m." "out/scalar-params-$m.txt" \
    '^wave_step (?P<key>[a-z_]+): [0-9]+ pairs, [0-9]+ compared, (?P<mismatched>[0-9]+) mismatched values'
done
check_record scalar-params out/scalar-params-record.json
