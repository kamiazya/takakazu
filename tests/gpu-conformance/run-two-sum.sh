#!/usr/bin/env bash
# Runs the WGSL functions of experiments/two-sum (the error terms of FastTwoSum, TwoSum and
# Dekker's TwoProd) on Mesa lavapipe (the llvmpipe Vulkan driver, which runs on the CPU),
# compares every output word with the generated Rust functions, and checks the exact relations
# a + b = s + e and a * b = p + e on the GPU's own results (claims gpu_sum_relation_lavapipe and
# gpu_dekker_lavapipe of experiments/two-sum).
#
# Usage: bash run-two-sum.sh [RANDOM_COUNT]
#
# Requires what run.sh requires, and out/ of experiments/two-sum (run its check.sh first).
# Steps: build the binary two_sum (cargo feature two-sum) and run it on the vectors and random
# sets. Its exit code is 0 when every relation held and 1 when one failed; both are results to
# record (WGSL allows reassociation, which breaks the sum relations), and any other exit code, an
# execution failure (record.sh, exit_class), stops the script. Then a negative control: a copy
# of the WGSL whose dekker_two_prod_err multiplies al by bh in place of al by bl, the last term,
# must make the Dekker relation fail on pairs of both sets. Last, the record of the run (record.sh):
# out/two-sum-record.json must equal records/two-sum.json, the date apart.
set -euo pipefail
cd "$(dirname "$0")"
. ./record.sh

gen=../../experiments/two-sum/out
for f in "$gen/two_sum.rs" "$gen/two_sum.wesl" "$gen/vectors.txt"; do
  [ -s "$f" ] || { echo "missing $f: run experiments/two-sum/check.sh first" >&2; exit 2; }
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

build --features two-sum --bin two_sum
bin=$bindir/two_sum

mkdir -p out
echo "== two-sum: GPU against CPU, and the relations on the GPU's results"
set +e
"$bin" "$gen/two_sum.wesl" "$gen/vectors.txt" ${1:+"$1"} > out/two-sum.txt
main_code=$?
set -e
cat out/two-sum.txt
if [ "$main_code" != 0 ] && [ "$main_code" != 1 ]; then
  echo "two_sum: $(exit_class "$main_code"), expected 0 or 1" >&2
  exit 1
fi
echo "two_sum: $(exit_class "$main_code")"

echo "== negative control: the last term of dekker_two_prod_err multiplies al by bh"
sed 's/((al) \* (bh))) + ((al) \* (bl))/((al) * (bh))) + ((al) * (bh))/' "$gen/two_sum.wesl" > out/two_sum_dekker_mutant.wesl
if cmp -s "$gen/two_sum.wesl" out/two_sum_dekker_mutant.wesl; then
  echo "negative control: the substitution did not apply" >&2
  exit 1
fi
set +e
"$bin" out/two_sum_dekker_mutant.wesl "$gen/vectors.txt" 65536 > out/two-sum-mutant.txt
code=$?
set -e
control_exit '' "$code"
grep -E '^(vectors|random) relations' out/two-sum-mutant.txt
if [ "$code" != 1 ] || grep -qE 'dekker_two_prod_err 0 of' out/two-sum-mutant.txt; then
  echo "negative control: exit code $code, expected 1 with Dekker relation failures in both sets" >&2
  exit 1
fi
echo "negative control: the changed Dekker term fails the relation on the GPU in both sets"

echo "== record"
record_platform out/two-sum-record.json out/two-sum.txt
python3 "$tc" set out/two-sum-record.json exit-code "$main_code"
python3 "$tc" grab-all out/two-sum-record.json "" out/two-sum.txt \
  '^(?P<key>vectors|random): (?P<pairs>[0-9]+) pairs, GPU words that differ from the CPU: a \+ b (?P<sum_words>[0-9]+), fast_two_sum_err (?P<fast_words>[0-9]+), two_sum_err (?P<two_words>[0-9]+), a \* b (?P<prod_words>[0-9]+), dekker_two_prod_err (?P<dekker_words>[0-9]+)$'
python3 "$tc" grab-all out/two-sum-record.json "" out/two-sum.txt \
  '^(?P<key>vectors|random) relations on the GPU: two_sum_err (?P<two_fail>[0-9]+) of (?P<two>[0-9]+) pairs fail, fast_two_sum_err (?P<fast_fail>[0-9]+) of (?P<fast>[0-9]+) pairs fail, dekker_two_prod_err (?P<dekker_fail>[0-9]+) of (?P<dekker>[0-9]+) pairs fail$'
python3 "$tc" grab-all out/two-sum-record.json "" out/two-sum.txt \
  '^(?P<key>vectors|random): of the pairs with the hypotheses, a GPU zero where the CPU'"'"'s error term is nonzero: fast_two_sum_err (?P<fast_zero>[0-9]+), two_sum_err (?P<two_zero>[0-9]+)$'
python3 "$tc" grab-all out/two-sum-record.json "agree." out/two-sum.txt \
  "^(?P<key>(vectors|random) (sum|fast_two_sum_err|two_sum_err|product|dekker_two_prod_err)): $agree_re"
check_record two-sum out/two-sum-record.json
