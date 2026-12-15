#!/usr/bin/env bash
# Runs the WGSL conversions of experiments/conversions (prototype/conversions.wgsl, written by
# hand with WGSL's built-ins: f32 to i32 and u32, u32 and i32 to f32, the f32 bitcast round
# trip, i16 to i32 by extractBits) on Mesa lavapipe (the llvmpipe Vulkan driver, which runs on
# the CPU), and compares every output word with the hand-written Rust prototype of that
# experiment (prototype/conversions.rs), which follows the WGSL specification where it
# determines the value. Where WGSL leaves the value open (a NaN or an infinity converted to an
# integer, the neighbour of an inexact integer to float conversion, a bitcast of a subnormal, a
# NaN or an infinity), the run records what the driver gave; that is an observation of this
# driver, not a property of WGSL.
#
# Usage: bash run-conversions.sh [RANDOM_COUNT]
#
# Requires what run.sh requires, and out/vectors.txt of experiments/conversions (run its
# check.sh first). Steps: build the binary conversions (cargo feature conversions), run it on the
# vectors and random sets (exit code 0), then two negative controls: a copy of the WGSL whose
# i16_to_i32 extracts the bits unsigned (zero extension), and a copy whose u32_to_f32 converts
# w | 1u, must each make it exit with 1 with mismatched words in both sets. Last, the record of
# the run (record.sh): out/conversions-record.json must equal records/conversions.json, the
# date apart.
set -euo pipefail
cd "$(dirname "$0")"
. ./record.sh

exp=../../experiments/conversions
wgsl="$exp/prototype/conversions.wgsl"
vectors="$exp/out/vectors.txt"
for f in "$wgsl" "$vectors"; do
  [ -s "$f" ] || { echo "missing $f: run experiments/conversions/check.sh first" >&2; exit 2; }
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

cargo build --release --locked --features conversions --bin conversions
bin=target/release/conversions

mkdir -p out
echo "== conversions: GPU against the prototype"
"$bin" "$wgsl" "$vectors" ${1:+"$1"} | tee out/conversions.txt

# expect_mismatch NAME FILE: the program on FILE must exit with 1, with mismatched words in both
# sets.
expect_mismatch() {
  local code
  set +e
  "$bin" "$2" "$vectors" 4096 > "out/$1.txt"
  code=$?
  set -e
  grep -E '^conversions [a-z]+\.[a-z0-9_]+: ' "out/$1.txt"
  if [ "$code" != 1 ] \
    || ! grep -qE '^conversions vectors\.[a-z0-9_]+: [0-9]+ inputs, [1-9][0-9]* mismatched' "out/$1.txt" \
    || ! grep -qE '^conversions random\.[a-z0-9_]+: [0-9]+ inputs, [1-9][0-9]* mismatched' "out/$1.txt"; then
    echo "negative control $1: exit code $code, expected 1 with mismatched words in both sets" >&2
    exit 1
  fi
  echo "negative control $1: found"
}

# mutant NAME FROM TO: a copy of the WGSL with the fixed text FROM replaced by TO.
mutant() {
  python3 - "$2" "$3" "$wgsl" "out/$1.wgsl" <<'PY'
import sys
old, new, src, dst = sys.argv[1:]
text = open(src).read()
if text.count(old) != 1:
    sys.exit(f"the text to mutate occurs {text.count(old)} times: {old}")
open(dst, "w").write(text.replace(old, new))
PY
  expect_mismatch "$1" "out/$1.wgsl"
}

echo "== negative control: i16_to_i32 by zero extension"
mutant conversions_zero_extend "extractBits(bitcast<i32>(w), 0u, 16u)" "bitcast<i32>(extractBits(w, 0u, 16u))"
echo "== negative control: u32_to_f32 of w | 1u"
mutant conversions_or1 "return bitcast<u32>(f32(w));" "return bitcast<u32>(f32(w | 1u));"

echo "== record"
record_platform out/conversions-record.json out/conversions.txt
python3 "$tc" grab-all out/conversions-record.json conversions. out/conversions.txt \
  '^conversions (?P<key>[a-z]+\.[a-z0-9_]+): (?P<inputs>[0-9]+) inputs, (?P<mismatched>[0-9]+) mismatched, (?P<allowed>[0-9]+) allowed differences$'
python3 "$tc" grab-all out/conversions-record.json nonfinite. out/conversions.txt \
  '^conversions (?P<key>[a-z]+\.[a-z0-9_]+)\.nonfinite: (?P<inputs>[0-9]+) inputs, (?P<rust_as>[0-9]+) equal to Rust as, (?P<zero>[0-9]+) zero$'
python3 "$tc" grab-all out/conversions-record.json observed. out/conversions.txt \
  '^observed (?P<key>[a-z0-9_]+\.[0-9a-f]{8}): (?P<out>[0-9a-f]{8})$'
check_record conversions out/conversions-record.json
