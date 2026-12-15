#!/usr/bin/env bash
# Runs the WGSL functions of experiments/float-float (float-float addition and multiplication)
# on Mesa lavapipe (the llvmpipe Vulkan driver, which runs on the CPU), compares every output
# word with the generated Rust functions, and checks the error bounds of
# FloatFloat.add_error and FloatFloat.mulDekker_error_of_exact on the GPU's own results (claims
# gpu_bounds_lavapipe and gpu_guard_lavapipe of experiments/float-float).
#
# Usage: bash run-float-float.sh [RANDOM_COUNT]
#
# Requires what run.sh requires, and out/ of experiments/float-float (run its check.sh first).
# Steps: build the binary float_float (cargo feature float-float) and run it on the vectors and
# random sets, three times: on the emitted WGSL (plain); on a copy in which the value of every
# `let` is passed through `ff_opaque`, which converts it to its bits and back (bitcast); and on a
# copy in which `ff_opaque` also XORs the bits with `ff_guard`, a word that the entry reads from
# a buffer holding 0 at run time, so that the shader compiler cannot see through it (xor). Each
# exit code, 0 when every bound held and 1 when one failed, is a result to record (WGSL allows
# reassociation, which breaks the bounds); only a usage or setup error (exit code 2) stops the
# script. Then two controls on the vectors and 65536 random inputs: the xor copy with
# `c = sl + th` changed to `c = sl - th` must make the bound of the sum fail on inputs of both
# sets (negative control); and a copy that XORs with the constant 0u in place of ff_guard (const),
# whose exit code and counts are recorded. Last, the record of the run (record.sh), with the
# counts of both controls: out/float-float-record.json must equal records/float-float.json, the
# date apart.
set -euo pipefail
cd "$(dirname "$0")"
. ./record.sh

gen=../../experiments/float-float/out
for f in "$gen/float_float.rs" "$gen/float_float.wesl" "$gen/vectors.txt"; do
  [ -s "$f" ] || { echo "missing $f: run experiments/float-float/check.sh first" >&2; exit 2; }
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

cargo build --release --locked --features float-float --bin float_float
bin=target/release/float_float

mkdir -p out
# guard KIND OUT: the emitted WGSL with the value of every `let` passed through ff_opaque.
guard() {
  python3 - "$gen/float_float.wesl" "$2" "$1" <<'PY'
import re, sys
src, dst, kind = sys.argv[1:]
text = open(src).read()
pat = re.compile(r'^(    let [a-z0-9]+: f32 = )(.*);$', re.M)
if len(pat.findall(text)) != 74:
    sys.exit(f"expected 74 f32 declarations, found {len(pat.findall(text))}")
text = pat.sub(lambda m: f'{m.group(1)}ff_opaque({m.group(2)});', text)
body = {'xor': 'return bitcast<f32>(bitcast<u32>(x) ^ ff_guard);',
        'const': 'return bitcast<f32>(bitcast<u32>(x) ^ 0u);',
        'bitcast': 'return bitcast<f32>(bitcast<u32>(x));'}[kind]
open(dst, 'w').write(text + 'fn ff_opaque(x: f32) -> f32 {\n    ' + body + '\n}\n')
PY
}
guard bitcast out/float_float_bitcast.wesl
guard xor out/float_float_xor.wesl
guard const out/float_float_const.wesl

declare -A codes
for variant in plain bitcast xor; do
  case "$variant" in
    plain) wgsl="$gen/float_float.wesl" ;;
    *) wgsl="out/float_float_$variant.wesl" ;;
  esac
  echo "== float-float ($variant): GPU against CPU, and the bounds on the GPU's results"
  set +e
  "$bin" "$wgsl" "$gen/vectors.txt" ${1:+"$1"} > "out/float-float-$variant.txt"
  code=$?
  set -e
  grep -v '^  bound fails' "out/float-float-$variant.txt" || true
  if [ "$code" != 0 ] && [ "$code" != 1 ]; then
    echo "float_float ($variant): exit code $code (usage or setup error)" >&2
    exit 1
  fi
  echo "float_float ($variant): exit code $code"
  codes[$variant]=$code
done

echo "== negative control: the xor copy with c = sl - th"
sed 's/let c: f32 = ff_opaque((sl) + (th));/let c: f32 = ff_opaque((sl) - (th));/' out/float_float_xor.wesl > out/float_float_xor_mutant.wesl
if cmp -s out/float_float_xor.wesl out/float_float_xor_mutant.wesl; then
  echo "negative control: the substitution did not apply" >&2
  exit 1
fi
set +e
"$bin" out/float_float_xor_mutant.wesl "$gen/vectors.txt" 65536 > out/float-float-mutant.txt
code=$?
set -e
grep -E '^(vectors|random) bounds' out/float-float-mutant.txt
if [ "$code" != 1 ] || grep -qE 'add 0 of' out/float-float-mutant.txt; then
  echo "negative control: exit code $code, expected 1 with failures of the sum in both sets" >&2
  exit 1
fi
echo "negative control: the changed sum fails the bound on the GPU in both sets"

echo "== control: the guard XORs with the constant 0u in place of a run-time zero"
set +e
"$bin" out/float_float_const.wesl "$gen/vectors.txt" 65536 > out/float-float-const.txt
codes[const]=$?
set -e
grep -E '^(vectors|random) bounds' out/float-float-const.txt
if [ "${codes[const]}" != 0 ] && [ "${codes[const]}" != 1 ]; then
  echo "float_float (const): exit code ${codes[const]} (usage or setup error)" >&2
  exit 1
fi
echo "float_float (const): exit code ${codes[const]}"
codes[mutant]=$code

echo "== record"
record_platform out/float-float-record.json out/float-float-plain.txt
for variant in plain bitcast xor const mutant; do
  python3 "$tc" set out/float-float-record.json "$variant.exit-code" "${codes[$variant]}"
  python3 "$tc" grab-all out/float-float-record.json "$variant." "out/float-float-$variant.txt" \
    '^(?P<key>vectors|random): (?P<inputs>[0-9]+) inputs, GPU words that differ from the CPU: ff_add_hi (?P<add_hi_words>[0-9]+), ff_add_lo (?P<add_lo_words>[0-9]+), ff_mul_hi (?P<mul_hi_words>[0-9]+), ff_mul_lo (?P<mul_lo_words>[0-9]+)$'
  python3 "$tc" grab-all out/float-float-record.json "$variant." "out/float-float-$variant.txt" \
    '^(?P<key>vectors|random) bounds on the GPU: add (?P<add_fail>[0-9]+) of (?P<add>[0-9]+) inputs fail, mul (?P<mul_fail>[0-9]+) of (?P<mul>[0-9]+) inputs fail$'
  python3 "$tc" grab-all out/float-float-record.json "$variant." "out/float-float-$variant.txt" \
    '^(?P<key>vectors|random): of the inputs with the hypotheses, a GPU zero where the CPU'"'"'s low part is nonzero: add (?P<add_zero>[0-9]+), mul (?P<mul_zero>[0-9]+)$'
  python3 "$tc" grab-all out/float-float-record.json "$variant.agree." "out/float-float-$variant.txt" \
    "^(?P<key>(vectors|random) ff_(add|mul)_(hi|lo)): $agree_re"
done
check_record float-float out/float-float-record.json
