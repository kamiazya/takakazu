#!/usr/bin/env bash
# Runs the WGSL functions heat_step and heat_advance of experiments/heat-grid, with held and
# with reflecting ends, on Mesa lavapipe (the llvmpipe Vulkan driver, which runs on the CPU),
# and compares every output word with the generated Rust functions (bitwise: the step is
# u32 integer arithmetic).
#
# Usage: bash run-heat.sh [RANDOM_COUNT]
#
# Requires what run.sh requires, and out/held and out/reflecting of experiments/heat-grid
# (run its check.sh first). Steps: build the binary heat (cargo feature heat), run it for
# each boundary rule on the vectors, random and in-range sets (exit code 0), then two negative
# controls: a copy of the held WGSL whose first shift amount `>> 8u` (in heat_step) is changed
# to `>> 7u` must make it exit with 1, and so must a copy whose loop in heat_advance reads
# `(*state)[i + 1u]` where it reads the right neighbour `(*state)[i + 2u]`, with mismatches
# reported for heat_advance only. Last, the record of the run (record.sh): out/heat-record.json
# must equal records/heat.json, the date apart.
set -euo pipefail
cd "$(dirname "$0")"
. ./record.sh

gen=../../experiments/heat-grid/out
for b in held reflecting; do
  for f in "$gen/$b/heat_grid.rs" "$gen/$b/heat_grid.wesl" "$gen/$b/vectors.txt"; do
    [ -s "$f" ] || { echo "missing $f: run experiments/heat-grid/check.sh first" >&2; exit 2; }
  done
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

cargo build --release --locked --features heat --bin heat
bin=target/release/heat

mkdir -p out
for b in held reflecting; do
  echo "== heat ($b ends): GPU against CPU"
  "$bin" "$b" "$gen/$b/heat_grid.wesl" "$gen/$b/vectors.txt" ${1:+"$1"}
done | tee out/heat.txt

echo "== negative control"
sed '0,/>> 8u/s//>> 7u/' "$gen/held/heat_grid.wesl" > out/heat_mutant.wesl
grep -q '>> 7u' out/heat_mutant.wesl
set +e
"$bin" held out/heat_mutant.wesl "$gen/held/vectors.txt" 1024 > out/heat_mutant.txt
code=$?
set -e
grep -E '^held heat_' out/heat_mutant.txt
if [ "$code" != 1 ]; then
  echo "negative control: exit code $code, expected 1" >&2
  exit 1
fi
echo "negative control: the changed shift amount was found"

echo "== negative control in the loop of heat_advance"
# Read the cell itself where the right neighbour (*state)[i + 2u] is read: the loop of
# heat_advance must then be reported with mismatched words, and heat_step not.
sed 's/(\*state)\[i + 2u\]/(*state)[i + 1u]/' "$gen/held/heat_grid.wesl" > out/heat_index_mutant.wesl
grep -q 'let r = (\*state)\[i + 1u\]' out/heat_index_mutant.wesl
set +e
"$bin" held out/heat_index_mutant.wesl "$gen/held/vectors.txt" 1024 > out/heat_index_mutant.txt
code=$?
set -e
grep -E '^held heat_' out/heat_index_mutant.txt
if [ "$code" != 1 ] || grep -qE '^held heat_advance .* 0 mismatched words' out/heat_index_mutant.txt \
  || grep -qE '^held heat_step .* [1-9][0-9]* mismatched words' out/heat_index_mutant.txt; then
  echo "negative control in the loop: exit code $code, expected 1 with mismatches in heat_advance only" >&2
  exit 1
fi
echo "negative control in the loop: the changed index was found"

echo "== record"
record_platform out/heat-record.json out/heat.txt
python3 "$tc" grab-all out/heat-record.json heat. out/heat.txt \
  '^(?P<key>[a-z]+ heat_[a-z]+ [a-z-]+): (?P<states>[0-9]+) states, (?P<mismatched>[0-9]+) mismatched words'
check_record heat out/heat-record.json
