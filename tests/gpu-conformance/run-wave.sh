#!/usr/bin/env bash
# Runs the WGSL function wave_step of experiments/wave-grid (one step of the damped 2-D wave
# equation on 8 x 8 f32 cells) on Mesa lavapipe (the llvmpipe Vulkan driver, which runs on the
# CPU), and compares every output value with the generated Rust function, bit for bit.
#
# Usage: bash run-wave.sh [RANDOM_COUNT]
#
# Requires what run.sh requires, and out/default of experiments/wave-grid (run its check.sh
# first). Steps: build the binary wave (cargo feature wave), run it on the vectors, unit and
# scaled sets (exit code 0), then two negative controls: a copy of the WGSL whose coefficient
# 0.2 is changed to 0.21 must make it exit with 1, and so must a copy that reads the cell
# k - 7 where it reads the north neighbour k - 8 (the wrapping sum + 4294967288u changed to
# + 4294967289u). Last, the record of the run (record.sh): out/wave-record.json must equal
# records/wave.json, the date apart.
set -euo pipefail
cd "$(dirname "$0")"
. ./record.sh

gen=../../experiments/wave-grid/out/default
for f in "$gen/wave_grid.rs" "$gen/wave_grid.wesl" "$gen/vectors.txt"; do
  [ -s "$f" ] || { echo "missing $f: run experiments/wave-grid/check.sh first" >&2; exit 2; }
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

cargo build --release --locked --features wave --bin wave
bin=target/release/wave

mkdir -p out
echo "== wave: GPU against CPU"
"$bin" "$gen/wave_grid.wesl" "$gen/vectors.txt" ${1:+"$1"} | tee out/wave.txt

# expect_mismatch NAME FILE: the program must exit with 1 on FILE, with mismatches in every set.
expect_mismatch() {
  set +e
  "$bin" "$2" "$gen/vectors.txt" 4096 > "out/$1.txt"
  local code=$?
  set -e
  grep -E '^wave_step ' "out/$1.txt"
  if [ "$code" != 1 ] || grep -qE '^wave_step .* 0 mismatched values' "out/$1.txt"; then
    echo "negative control $1: exit code $code, expected 1 with mismatches in every set" >&2
    exit 1
  fi
}

mkdir -p out
echo "== negative control: a changed coefficient"
sed 's/(0\.2) \*/(0.21) */' "$gen/wave_grid.wesl" > out/wave_coef_mutant.wesl
grep -q '(0\.21) \*' out/wave_coef_mutant.wesl
expect_mismatch wave_coef_mutant out/wave_coef_mutant.wesl
echo "negative control: the changed coefficient was found"

echo "== negative control: a changed neighbour index"
sed 's/+ 4294967288u\]/+ 4294967289u]/' "$gen/wave_grid.wesl" > out/wave_index_mutant.wesl
grep -q 'let north = .* + 4294967289u\]' out/wave_index_mutant.wesl
expect_mismatch wave_index_mutant out/wave_index_mutant.wesl
echo "negative control: the changed index was found"

echo "== record"
record_platform out/wave-record.json out/wave.txt
python3 "$tc" grab-all out/wave-record.json wave. out/wave.txt \
  '^(?P<key>wave_step [a-z]+): (?P<pairs>[0-9]+) pairs, (?P<mismatched>[0-9]+) mismatched values'
python3 "$tc" grab-all out/wave-record.json wave.agree. out/wave.txt "^(?P<key>wave_step [a-z]+) f32 results: $agree_re"
check_record wave out/wave-record.json
