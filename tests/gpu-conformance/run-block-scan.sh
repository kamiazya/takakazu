#!/usr/bin/env bash
# Runs the WGSL function block_step of experiments/block-scan (one block of 32 positions of a
# quoted, separated text under the toggle rule, from the masks of the quotes, separators and
# line breaks and an incoming state word) on Mesa lavapipe (the llvmpipe Vulkan driver, which
# runs on the CPU), called twice in a row with the state passed, and compares every output word
# with the generated Rust function (bitwise: the function is u32 integer arithmetic) and the
# Rust function with a native implementation that walks the positions one at a time.
#
# Usage: bash run-block-scan.sh [RANDOM_COUNT]
#
# Requires what run.sh requires, and out/ of experiments/block-scan (run its check.sh first).
# Steps: build the binary block_scan (cargo feature block-scan), run it on the vectors and random
# sets (exit code 0), then two negative controls: a copy of the WGSL whose complement of the
# prefix mask, `let o = m ^ 4294967295u;`, is changed to `let o = m;` must make it exit with 1
# with mismatched words in both sets, and so must a copy whose outgoing state, `m >> 31u`, is
# changed to `m >> 30u`. Last, the record of the run (record.sh): out/block-scan-record.json must
# equal records/block-scan.json, the date apart.
set -euo pipefail
cd "$(dirname "$0")"
. ./record.sh

gen=../../experiments/block-scan/out
for f in "$gen/block_scan.rs" "$gen/block_scan.wesl" "$gen/vectors.txt"; do
  [ -s "$f" ] || { echo "missing $f: run experiments/block-scan/check.sh first" >&2; exit 2; }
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

cargo build --release --locked --features block-scan --bin block_scan
bin=target/release/block_scan

mkdir -p out
echo "== block_step, twice in a row: GPU against CPU"
"$bin" "$gen/block_scan.wesl" "$gen/vectors.txt" ${1:+"$1"} | tee out/block-scan.txt

# expect_mismatch NAME FILE: the program on FILE must exit with 1, with mismatched GPU words in
# both sets and none of the CPU words differing from the native implementation.
expect_mismatch() {
  local code
  set +e
  "$bin" "$2" "$gen/vectors.txt" 4096 > "out/$1.txt"
  code=$?
  set -e
  grep -E '^block_scan ' "out/$1.txt"
  if [ "$code" != 1 ] || grep -qE '^block_scan [a-z]+: [0-9]+ inputs, 0 mismatched words' "out/$1.txt" \
    || grep -qE ' [1-9][0-9]* native mismatched words' "out/$1.txt"; then
    echo "negative control $1: exit code $code, expected 1 with mismatched GPU words in both sets" >&2
    exit 1
  fi
  echo "negative control $1: found"
}

echo "== negative control: the complement of the prefix mask left out"
sed 's/let o = m ^ 4294967295u;/let o = m;/' "$gen/block_scan.wesl" > out/block_scan_complement.wesl
grep -q 'let o = m;' out/block_scan_complement.wesl
expect_mismatch block_scan_complement out/block_scan_complement.wesl

echo "== negative control: the outgoing state taken from bit 30"
sed 's/m >> 31u)/m >> 30u)/' "$gen/block_scan.wesl" > out/block_scan_carry.wesl
grep -q 'm >> 30u)' out/block_scan_carry.wesl
expect_mismatch block_scan_carry out/block_scan_carry.wesl

echo "== record"
record_platform out/block-scan-record.json out/block-scan.txt
python3 "$tc" grab-all out/block-scan-record.json block_scan. out/block-scan.txt \
  '^block_scan (?P<key>[a-z]+): (?P<inputs>[0-9]+) inputs, (?P<mismatched>[0-9]+) mismatched words, (?P<native_mismatched>[0-9]+) native mismatched words'
check_record block-scan out/block-scan-record.json
