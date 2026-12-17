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
# Steps: build; run every entry in shaders/ (the WESL package of tests/generation/expected,
# the reference output of the downstream generation suite) on both input sets and require
# every output word to equal the Rust module of that crate (exit code 0); then a negative
# control: a copy of the entry in which xorshift32_step flips bit 0 of item 7 must fail with
# exactly one mismatched word in each set. Then the opt-in GPU test of that crate (cargo test
# --features gpu-test), which must run its four functions, and its negative control: a copy of
# the crate with one changed WESL constant must fail exactly that module's GPU test. Then the
# record of the run (record.sh):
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

build
bin=$bindir/gpu-conformance

mkdir -p out/mutant
echo "== conformance"
run_main out/conformance.txt "$bin" ${1:+"$1"}

echo "== negative control"
cp shaders/*.wesl out/mutant/
sed -i 's/output\[i\] = xorshift32_step(input\[i\]);/output[i] = xorshift32_step(input[i]) ^ select(0u, 1u, i == 7u);/' \
  out/mutant/xorshift32_step.wesl
grep -q 'select(0u, 1u, i == 7u)' out/mutant/xorshift32_step.wesl
set +e
"$bin" 1024 out/mutant > out/mutant.txt
code=$?
set -e
cat out/mutant.txt
control_exit '' "$code"
mismatch_lines=$(grep -E '^[a-z0-9_]+ (vectors|random): ' out/mutant.txt | sed -E 's/^([a-z0-9_]+ [a-z]+): [0-9]+ items, ([0-9]+) mismatched.*/\1 \2/')
expected="xorshift32_step vectors 1
xorshift32_step random 1"
if [ "$mismatch_lines" != "$expected" ]; then
  echo "negative control: mismatch counts differ from the expected ones:" >&2
  echo "$mismatch_lines" >&2
  exit 1
fi
if [ "$(grep -c '^  item 7, word 0: ' out/mutant.txt)" -ne 2 ]; then
  echo "negative control: the flipped word of xorshift32_step was not reported as item 7, word 0 in both sets" >&2
  exit 1
fi
echo "negative control: the flipped bit was found, once in each set of xorshift32_step (item 7, word 0)"

# The opt-in GPU test of the reference crate (cargo test --features gpu-test of
# tests/generation/expected), on the same driver: it must run (not print that it skipped) and
# match on its four functions: xorshift32_step, and the fixtures of compiler constructs
# array_state_next (an array return value), array_state_advance (a whole-array store through a
# pointer) and guarded_div_rem (nine parameters, a division and a remainder by a guarded
# divisor). The generation job of the experiments workflow has no Vulkan
# driver, so there that test only prints that it skipped; this is where it runs. Then a copy of
# the crate whose WESL module random/xorshift32 has its first shift amount changed from 13u to
# 12u must make exactly the GPU test of that module fail.
crate=../generation/expected
echo "== crate gpu-test"
cargo test --locked --manifest-path "$crate/Cargo.toml" --target-dir target --features gpu-test \
  -- --test-threads=1 --show-output > out/crate-gpu-test.txt 2>&1 || { cat out/crate-gpu-test.txt; echo "crate gpu-test failed" >&2; exit 1; }
grep 'generation-reference gpu-test:' out/crate-gpu-test.txt
if grep -q 'gpu-test: SKIPPED' out/crate-gpu-test.txt \
  || [ "$(grep -c 'generation-reference gpu-test: .* matched' out/crate-gpu-test.txt)" -ne 4 ]; then
  echo "crate gpu-test: expected 4 functions run and matched, none skipped" >&2
  exit 1
fi

echo "== crate gpu-test negative control"
rm -rf out/crate-mutant
mkdir -p out/crate-mutant
cp -r "$crate/Cargo.toml" "$crate/Cargo.lock" "$crate/build.rs" "$crate/src" out/crate-mutant/
sed -i '0,/x << 13u/s//x << 12u/' out/crate-mutant/src/shaders/random/xorshift32.wesl
grep -q 'x << 12u' out/crate-mutant/src/shaders/random/xorshift32.wesl
set +e
cargo test --locked --manifest-path out/crate-mutant/Cargo.toml --target-dir target --features gpu-test \
  --no-fail-fast -- --test-threads=1 --show-output > out/crate-mutant.txt 2>&1
code=$?
set -e
failed=$(grep -E '^test .* \.\.\. FAILED$' out/crate-mutant.txt | sed -E 's/^test (.*) \.\.\. FAILED$/\1/')
# The test must fail at its vector comparison (the assertion that names the function on the
# GPU), not by a panic elsewhere in it, such as an overflow check.
if [ "$code" = 0 ] || [ "$failed" != "random_xorshift32_tests::wesl_on_gpu_matches_lean_vectors" ] \
    || ! grep -qF 'xorshift32_step on the GPU (' out/crate-mutant.txt; then
  cat out/crate-mutant.txt
  echo "crate gpu-test negative control: exit code $code, failed tests: $failed" >&2
  exit 1
fi
echo "crate gpu-test negative control: only $failed failed, at its vector comparison"

# Mutation testing of those GPU tests (wesl-mutants.py): each semantic mutant of a generated
# WESL module, in classes by compiler construct, must fail only the GPU test of the mutated
# function, on its vector-mismatch assertion; 3 equivalent mutants must survive, and 3 invalid
# ones must each be rejected before execution (at build or by naga at link).
echo "== crate gpu-test mutation testing"
python3 wesl-mutants.py --crate "$crate" --work out/wesl-mutants --target-dir target | tee out/wesl-mutants.txt

echo "== record"
r=out/lavapipe-record.json
record_platform "$r" out/conformance.txt
python3 "$tc" lock "$r" crate-test. "$crate/Cargo.lock" wgpu wesl
python3 "$tc" grab-all "$r" conformance. out/conformance.txt \
  '^(?P<key>[a-z0-9_]+ (vectors|random)): (?P<items>[0-9]+) items, (?P<mismatched>[0-9]+) mismatched words'
python3 "$tc" grab-all "$r" gpu-test. out/crate-gpu-test.txt \
  '(^|[.][.][.] )generation-reference gpu-test: (?P<key>[a-z0-9_:]+) matched (?P<vectors>[0-9]+) vectors'
python3 "$tc" grab-all "$r" mutants-wesl. out/wesl-mutants.txt \
  '^  (?P<key>[a-z0-9-]+) (?P<mutants>[0-9]+) (?P<detected>[0-9]+) (?P<rejected>[0-9]+)$'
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
build --features scalar-params-u32 --bin scalar_params_u32
ubin=$bindir/scalar_params_u32

echo "== scalar-params u32: GPU against CPU"
run_main out/scalar-params-u32.txt \
  "$ubin" "$sp/out/u32/scalar_params_u32.wesl" "$sp/out/u32/vectors.txt"

for m in swap as_element; do
  echo "== scalar-params u32: negative control, the mutated lowering $m"
  set +e
  "$ubin" "$sp/out/u32/mutants/$m/scalar_params_u32.wesl" "$sp/out/u32/vectors.txt" 1024 > "out/scalar-params-u32-$m.txt"
  code=$?
  set -e
  control_exit "$m" "$code"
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
