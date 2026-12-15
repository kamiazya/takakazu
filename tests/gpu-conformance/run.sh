#!/usr/bin/env bash
# Runs the GPU conformance test on Mesa lavapipe (the llvmpipe Vulkan driver, which runs on
# the CPU), so that no GPU hardware is needed.
#
# Usage: bash run.sh [RANDOM_COUNT]
#
# Requires Rust 1.97.1 or later, python3, network access to crates.io (cargo runs with --locked
# against the committed Cargo.lock), the Vulkan loader and lavapipe (on Debian and Ubuntu:
# apt-get install mesa-vulkan-drivers libvulkan1), and lake (elan) for the last two steps. LVP_ICD
# overrides the path of the lavapipe ICD file.
#
# Steps: build; run every entry in shaders/ on both input sets and require every output
# word to equal the Rust module (exit code 0); then a negative control: a copy of the
# entries in which xorshift32_step flips bit 0 of item 7, xoshiro128_next, which writes
# four words per item, flips bit 0 of word 2 of item 7, and the entry of xoshiro128_advance
# (the update in place) flips bit 0 of word 1 of item 7 in the array behind the pointer after
# the call, must fail with exactly one mismatched word in each set of these three functions
# and none elsewhere. Then the opt-in GPU
# test of the crate (cargo test --features gpu-test), which must run all 12 functions, and
# its negative control: a copy of the crate with one changed WESL constant must fail exactly
# that module's GPU test. Last, mutation testing of that GPU test
# (experiments/evident-kernels/mutants.py wesl): each mutant of a WESL kernel (one operator or
# one integer constant replaced, or the first two arguments of a select swapped; the list is in
# mutants.py) must fail the GPU test of its model, and no test of another
# model, unless mutants.py lists it as equivalent. Then the record of the run (record.sh):
# out/lavapipe-record.json must equal records/lavapipe.json, the date apart. Then the u32 heat
# step of experiments/scalar-params, whose weights and shift p, q and s are u32 function
# parameters: lake exe generate writes its Rust, WGSL, vectors and mutated lowerings to out/u32 of
# that experiment (so this script also needs elan and the Lean toolchain), the binary
# scalar_params_u32 (cargo feature scalar-params-u32) runs the WGSL with p, q and s in a uniform
# binding against the Rust on the CPU and must match on every word, the mutated lowerings swap and
# as_element must each make it exit with 1 with mismatched words in every set, and
# out/scalar-params-u32-record.json, which is printed, must equal records/scalar-params-u32.json,
# the date apart. Last, run-storage.sh (the two forms of the wave step of
# experiments/storage-lowering, generated with lake; it fails on a mismatch, on a kernel without
# the bounds check that agrees with the CPU, on a changed coefficient that is not caught, and on
# a record that differs from records/storage.json), with its default counts whatever
# RANDOM_COUNT is.
set -euo pipefail
cd "$(dirname "$0")"
. ./record.sh

icd="${LVP_ICD:-/usr/share/vulkan/icd.d/lvp_icd.json}"
if [ ! -f "$icd" ]; then
  echo "lavapipe ICD not found: $icd (install mesa-vulkan-drivers, or set LVP_ICD)" >&2
  exit 2
fi
# Only lavapipe is visible to the Vulkan loader (VK_DRIVER_FILES for loaders since 1.3.207,
# VK_ICD_FILENAMES for older ones).
export VK_DRIVER_FILES="$icd" VK_ICD_FILENAMES="$icd"
echo "ICD: $icd"
if command -v dpkg-query > /dev/null; then
  dpkg-query -W -f='package: ${Package} ${Version}\n' mesa-vulkan-drivers libvulkan1 || true
fi

cargo build --release --locked
bin=target/release/evident-kernels-gpu-conformance

mkdir -p out/mutant
echo "== conformance"
"$bin" ${1:+"$1"} | tee out/conformance.txt

echo "== negative control"
cp shaders/*.wesl out/mutant/
sed -i 's/output\[i\] = xorshift32_step(input\[i\]);/output[i] = xorshift32_step(input[i]) ^ select(0u, 1u, i == 7u);/' \
  out/mutant/xorshift32_step.wesl
grep -q 'select(0u, 1u, i == 7u)' out/mutant/xorshift32_step.wesl
sed -i 's/output\[4u \* i + 2u\] = next\[2\];/output[4u * i + 2u] = next[2] ^ select(0u, 1u, i == 7u);/' \
  out/mutant/xoshiro128_next.wesl
grep -q 'select(0u, 1u, i == 7u)' out/mutant/xoshiro128_next.wesl
sed -i 's/xoshiro128_advance(&state);/xoshiro128_advance(\&state);\n        state[1] = state[1] ^ select(0u, 1u, i == 7u);/' \
  out/mutant/xoshiro128_advance.wesl
grep -q 'state\[1\] = state\[1\] ^ select(0u, 1u, i == 7u);' out/mutant/xoshiro128_advance.wesl
set +e
"$bin" 1024 out/mutant > out/mutant.txt
code=$?
set -e
cat out/mutant.txt
if [ "$code" != 1 ]; then
  echo "negative control: exit code $code, expected 1" >&2
  exit 1
fi
mismatch_lines=$(grep -E '^[a-z0-9_]+ (vectors|random): ' out/mutant.txt | sed -E 's/^([a-z0-9_]+ [a-z]+): [0-9]+ items, ([0-9]+) mismatched.*/\1 \2/')
expected="xorshift32_step vectors 1
xorshift32_step random 1
xorshift32_chip_word vectors 0
xorshift32_chip_word random 0
xorshift32_state32 vectors 0
xorshift32_state32 random 0
crc16_ccitt_false_magic_id vectors 0
crc16_ccitt_false_magic_id random 0
xoshiro128pp_output vectors 0
xoshiro128pp_output random 0
xoshiro128ss_output vectors 0
xoshiro128ss_output random 0
xoshiro128_next vectors 1
xoshiro128_next random 1
xoshiro128_advance vectors 1
xoshiro128_advance random 1
bounded_u32_try vectors 0
bounded_u32_try random 0
tile_pattern_word vectors 0
tile_pattern_word random 0
tile_pattern_masked_word vectors 0
tile_pattern_masked_word random 0"
if [ "$mismatch_lines" != "$expected" ]; then
  echo "negative control: mismatch counts differ from the expected ones:" >&2
  echo "$mismatch_lines" >&2
  exit 1
fi
if ! grep -q '^  item 7, word 2: ' out/mutant.txt; then
  echo "negative control: the flipped word of xoshiro128_next was not reported as item 7, word 2" >&2
  exit 1
fi
for set in vectors random; do
  if ! grep -A1 "^xoshiro128_advance $set: " out/mutant.txt | grep -q '^  item 7, word 1: '; then
    echo "negative control: the flipped word of xoshiro128_advance ($set) was not reported as item 7, word 1" >&2
    exit 1
  fi
done
echo "negative control: the flipped bits were found, once in each set of xorshift32_step, of xoshiro128_next (item 7, word 2) and of xoshiro128_advance (item 7, word 1)"

# The crate's own opt-in GPU test (cargo test --features gpu-test of crates/evident-kernels),
# on the same driver: it must run (not print that it skipped) and match on all 12 functions.
# Then a copy of the crate whose WESL module random/xorshift32 has its first shift amount
# changed from 13u to 12u must make exactly the GPU test of that module fail.
crate=../../crates/evident-kernels
echo "== crate gpu-test"
cargo test --locked --manifest-path "$crate/Cargo.toml" --target-dir target --features gpu-test \
  -- --test-threads=1 > out/crate-gpu-test.txt 2>&1 || { cat out/crate-gpu-test.txt; echo "crate gpu-test failed" >&2; exit 1; }
grep 'evident-kernels gpu-test:' out/crate-gpu-test.txt
if grep -q 'gpu-test: SKIPPED' out/crate-gpu-test.txt \
  || [ "$(grep -c 'evident-kernels gpu-test: .* matched' out/crate-gpu-test.txt)" -ne 12 ]; then
  echo "crate gpu-test: expected 12 functions run and matched, none skipped" >&2
  exit 1
fi

echo "== crate gpu-test negative control"
rm -rf out/crate-mutant
mkdir -p out/crate-mutant
cp -r "$crate/Cargo.toml" "$crate/Cargo.lock" "$crate/build.rs" "$crate/src" "$crate/manifests" out/crate-mutant/
sed -i '0,/x << 13u/s//x << 12u/' out/crate-mutant/src/shaders/random/xorshift32.wesl
grep -q 'x << 12u' out/crate-mutant/src/shaders/random/xorshift32.wesl
set +e
cargo test --locked --manifest-path out/crate-mutant/Cargo.toml --target-dir target --features gpu-test \
  --no-fail-fast -- --test-threads=1 > out/crate-mutant.txt 2>&1
code=$?
set -e
failed=$(grep -E '^test .* \.\.\. FAILED$' out/crate-mutant.txt | sed -E 's/^test (.*) \.\.\. FAILED$/\1/')
if [ "$code" = 0 ] || [ "$failed" != "random_xorshift32_tests::wesl_on_gpu_matches_lean_vectors" ]; then
  cat out/crate-mutant.txt
  echo "crate gpu-test negative control: exit code $code, failed tests: $failed" >&2
  exit 1
fi
echo "crate gpu-test negative control: only $failed failed"

echo "== crate gpu-test mutation testing"
python3 ../../experiments/evident-kernels/mutants.py wesl --crate "$crate" --work out/mutants-wesl --target-dir target \
  | tee out/mutants-wesl.txt

echo "== record"
r=out/lavapipe-record.json
record_platform "$r" out/conformance.txt
python3 "$tc" lock "$r" crate-test. "$crate/Cargo.lock" wgpu wesl
python3 "$tc" grab-all "$r" conformance. out/conformance.txt \
  '^(?P<key>[a-z0-9_]+ (vectors|random)): (?P<items>[0-9]+) items, (?P<mismatched>[0-9]+) mismatched words'
python3 "$tc" grab-all "$r" gpu-test. out/crate-gpu-test.txt \
  '(^|[.][.][.] )evident-kernels gpu-test: (?P<key>[a-z0-9_:]+) matched (?P<vectors>[0-9]+) vectors'
python3 "$tc" grab-all "$r" mutants-wesl. out/mutants-wesl.txt \
  '^  (?P<key>(?!total )[a-z0-9_]+) (?P<mutants>[0-9]+) (?P<detected>[0-9]+) (?P<equivalent>[0-9]+)$'
check_record lavapipe "$r"

# The u32 heat step of experiments/scalar-params, with its parameters in a uniform binding.
echo "== scalar-params u32: generate"
sp=../../experiments/scalar-params
(
  cd "$sp"
  mkdir -p out/u32/mutants/swap out/u32/mutants/as_element
  lake exe generate u32-rust > out/u32/scalar_params_u32.rs
  lake exe generate u32-wesl > out/u32/scalar_params_u32.wesl
  lake exe generate u32-vectors > out/u32/vectors.txt
  for m in swap as_element; do
    lake exe generate u32-mutant wesl "$m" > "out/u32/mutants/$m/scalar_params_u32.wesl"
  done
)
cargo build --release --locked --features scalar-params-u32 --bin scalar_params_u32
ubin=target/release/scalar_params_u32

echo "== scalar-params u32: GPU against CPU"
"$ubin" "$sp/out/u32/scalar_params_u32.wesl" "$sp/out/u32/vectors.txt" | tee out/scalar-params-u32.txt

for m in swap as_element; do
  echo "== scalar-params u32: negative control, the mutated lowering $m"
  set +e
  "$ubin" "$sp/out/u32/mutants/$m/scalar_params_u32.wesl" "$sp/out/u32/vectors.txt" 1024 > "out/scalar-params-u32-$m.txt"
  code=$?
  set -e
  grep -E '^heat_advance ' "out/scalar-params-u32-$m.txt"
  if [ "$code" != 1 ] || grep -qE '^heat_advance .* 0 mismatched words' "out/scalar-params-u32-$m.txt"; then
    echo "negative control $m: exit code $code, expected 1 with mismatched words in every set" >&2
    exit 1
  fi
  echo "negative control: the mutant $m was found in every set"
done

echo "== scalar-params u32: record"
r=out/scalar-params-u32-record.json
record_platform "$r" out/scalar-params-u32.txt
python3 "$tc" grab-all "$r" scalar-params-u32. out/scalar-params-u32.txt \
  '^heat_advance (?P<key>[a-z0-9_]+): (?P<states>[0-9]+) states, (?P<mismatched>[0-9]+) mismatched words'
for m in swap as_element; do
  python3 "$tc" grab-all "$r" "mutant.$m." "out/scalar-params-u32-$m.txt" \
    '^heat_advance (?P<key>[a-z0-9_]+): [0-9]+ states, (?P<mismatched>[0-9]+) mismatched words'
done
# Printed, so that the record of a run in CI can be copied from its log (see README.md).
cat "$r"
check_record scalar-params-u32 "$r"

echo "== storage-lowering: the per-cell kernel and the loop form (run-storage.sh)"
bash ./run-storage.sh
