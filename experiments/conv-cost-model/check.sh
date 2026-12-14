#!/usr/bin/env bash
# Run the checks of the conv-cost-model experiment.
# Exit code 0 means every check passed. On the first failure, print which check failed
# and exit with a nonzero code.
#
# Steps: evident-std and the shared evidentc library each on its own; the proofs, the negative
# controls (ConvCostModel.Controls, decided by the kernel) and the generator (Lean core,
# evidentc, experiments/radix2-fft, experiments/ntt-convolution and experiments/modular-arithmetic
# only, every Lean process under a bound of 3 GiB of resident memory); no native_decide; axioms
# of the theorems (none may trust Lean.ofReduceBool), and every theorem that a proven claim of
# the manifest names must be among them; generation (vectors, manifest, the emitted conv8;
# `generate vectors` fails unless every applicable candidate returns the reference on every
# input, and unless Evidentc.Cost counts 200 products and 592 operations in conv8); the
# requirement checker (the proven claims met; conv_fusion_not_proven_here, which is not
# proven, unmet); the vectors against an oracle on Python integers that shares nothing with the
# generator (check_vectors.py), and four negative controls: copies of the vectors with one value,
# one cost and one selection changed, which must fail with exactly that line reported, and a
# copy with one cost line deleted, which must fail with exactly that request reported; the
# hand-written Rust plans and the emitted conv8 against the vectors (bench_cpu.rs check); and
# four mutated copies of bench_cpu.rs, which must fail that check.
# Last, tested claims: the manifest must state what these checks observe (out/tested-claims.json)
# and what bench.sh recorded (records/timing.json), by scripts/tested-claims.py verify with the
# rules in tested-claims.txt; a copy with a wrong count must fail that verification.
#
# The timings are not taken here: bench.sh is run by hand (see README.md).
#
# Usage: bash experiments/conv-cost-model/check.sh
set -euo pipefail

case "${1:-}" in
  "") ;;
  *) echo "usage: check.sh" >&2; exit 2 ;;
esac

cd "$(dirname "$0")"
if [ -d "$HOME/.elan/bin" ]; then
  export PATH="$HOME/.elan/bin:$PATH"
fi
# Lean elaborates the theorems of a module in parallel threads; each thread's malloc arena
# reserves address space, which counts against the bound of virtual memory below (only a stop
# for a runaway allocation). Two arenas keep the reservation small without limiting the threads.
export MALLOC_ARENA_MAX=2

current=""
on_exit() {
  status=$?
  if [ "$status" -ne 0 ]; then
    echo "FAIL: ${current:-setup} (exit code $status)" >&2
  fi
}
trap on_exit EXIT

step() {
  current="$1"
  echo "==> $1"
}

for tool in lake python3 rustc; do
  command -v "$tool" >/dev/null || { echo "FAIL: required tool not found: $tool" >&2; exit 127; }
done

# What the checks observe, for the tested claims of the manifest (scripts/tested-claims.py).
tc=../../scripts/tested-claims.py
rec=out/tested-claims.json
mkdir -p out
rm -f "$rec"

step "lake build of evident-std alone (std/, Lean core only)"
(cd ../../std && lake build)

# The memory bound of every Lean process: resident memory, in KiB (scripts/lean-mem.py, which
# stops the command as soon as one of its processes is over it). The bound of virtual memory
# only stops a runaway allocation between two readings of the resident memory.
rss_kib=3145728
vm_kib=67108864
lean_mem="python3 -I $PWD/../../scripts/lean-mem.py"
step "lake build of the shared evidentc library alone (repository root, no mathlib), every process under $((rss_kib / 1048576)) GiB of resident memory"
(cd ../.. && $lean_mem "$rss_kib" --vm-kib "$vm_kib" -- lake build)

step "lake build (checks the proofs and the negative controls), every process under $((rss_kib / 1048576)) GiB of resident memory"
$lean_mem "$rss_kib" --vm-kib "$vm_kib" -- lake build

step "no native_decide in the sources"
if grep -rn "native_decide" ConvCostModel ConvCostModel.lean Main.lean; then
  echo "native_decide is not allowed (the kernel must decide concrete statements)" >&2
  exit 1
fi

step "axioms of the theorems"
axioms=$($lean_mem "$rss_kib" --vm-kib "$vm_kib" -- lake env lean Axioms.lean)
echo "$axioms"
# No proof here may trust the compiler (Lean.ofReduceBool).
python3 -I ../../scripts/check-axioms.py check --count 54 <<<"$axioms"

step "generation (vectors, manifest, the emitted conv8)"
lake exe generate vectors > out/vectors.txt
lake exe generate manifest > out/manifest.json
lake exe generate rust > out/conv8.rs
for f in out/vectors.txt out/manifest.json out/conv8.rs; do
  [ -s "$f" ] || { echo "generated file is empty: $f" >&2; exit 1; }
done
grep -qF 'pub fn conv8(' out/conv8.rs || { echo "out/conv8.rs: no function conv8" >&2; exit 1; }
python3 "$tc" set "$rec" requests "$(grep -c '^req ' out/vectors.txt)"

step "every theorem named by a proven claim is listed in Axioms.lean"
python3 - out/manifest.json Axioms.lean <<'PY'
import json, re, sys
manifest, axioms = sys.argv[1:]
listed = set(re.findall(r"^#print axioms (\S+)$", open(axioms).read(), re.M))
missing, named = [], 0
for c in json.load(open(manifest))["claims"]:
    if c["status"] != "proven":
        continue
    for name in re.findall(r"((?:ConvCostModel|NttConvolution|Radix2Fft)\.[A-Za-z0-9_.?]+?)(?=[,; )]|$)", c["evidence"]):
        named += 1
        if name not in listed:
            missing.append(name)
if missing or named == 0:
    sys.exit(f"theorems named by proven claims but not in Axioms.lean: {missing} (named: {named})")
print(f"theorems named by proven claims, all in Axioms.lean: {named}")
PY

step "generate check: the proven claims are met; conv_fusion_not_proven_here, which is not proven, is not"
lake exe generate check selector_sound=proven,selector_least_modelled_cost=proven,selector_fallback=proven,linear_chain_padding=proven,cost_closed_forms=proven,model_crossovers=proven,evaluation_exact=proven,negative_controls=proven
set +e
lake exe generate check selector_sound=proven,conv_fusion_not_proven_here=proven > out/check_unmet.log 2>&1
rc=$?
set -e
cat out/check_unmet.log
if [ "$rc" -ne 1 ] || ! grep -qF 'conv_fusion_not_proven_here: required proven, actual unknown' out/check_unmet.log \
  || [ "$(grep -c '^  [a-z_0-9]*: required' out/check_unmet.log || true)" -ne 1 ]; then
  echo "generate check did not report exactly conv_fusion_not_proven_here as unmet with exit code 1 (exit code $rc)" >&2
  exit 1
fi
echo "generate check: conv_fusion_not_proven_here unmet (exit code 1), as expected"

step "the vectors against the oracle on Python integers (own applicability, costs, selections, plain convolutions)"
python3 -I check_vectors.py out/vectors.txt | tee out/oracle.log
python3 "$tc" grab "$rec" oracle.requests out/oracle.log '^oracle: ([0-9]+) requests'
python3 "$tc" grab "$rec" oracle.runs out/oracle.log '^oracle: [0-9]+ requests, ([0-9]+) run lines'
python3 "$tc" grab "$rec" oracle.mismatches out/oracle.log ', ([0-9]+) mismatches$'

step "negative control: the oracle rejects copies of the vectors with one value, one cost or one selection changed, and reports exactly that line"
# plant NAME PREFIX: in a copy of the vectors, change the first line that starts with PREFIX (a
# run line: add 1 to its last value; a cost line: add 1 to its costOps; a select line: replace
# the name by direct or radix2Staged); the oracle must exit with 1 and report that line and no
# other.
plant() {
  local name="$1" prefix="$2" line code
  line=$(python3 - "$prefix" out/vectors.txt "out/vectors_$name.txt" <<'PY'
import sys
prefix, src, dst = sys.argv[1:]
lines = open(src).read().split("\n")
for i, l in enumerate(lines):
    if l.startswith(prefix):
        parts = l.split()
        if parts[0] == "run":
            parts[-1] = str(int(parts[-1]) + 1)
        elif parts[0] == "cost":
            parts[5] = str(int(parts[5]) + 1)
        else:
            parts[-2] = "radix2Staged" if parts[-2] != "radix2Staged" else "direct"
        lines[i] = " ".join(parts)
        open(dst, "w").write("\n".join(lines))
        print(i + 1)
        break
else:
    sys.exit(f"no vector starts with: {prefix}")
PY
)
  set +e
  python3 -I check_vectors.py "out/vectors_$name.txt" > "out/oracle_$name.log" 2>&1
  code=$?
  set -e
  if [ "$code" -ne 1 ] || [ "$(grep -c '^line ' "out/oracle_$name.log")" -ne 1 ] \
    || ! grep -q "^line $line: " "out/oracle_$name.log" \
    || ! grep -q '^oracle: [0-9]* requests, [0-9]* run lines, 1 mismatches$' "out/oracle_$name.log"; then
    cat "out/oracle_$name.log" >&2
    echo "oracle control $name: exit code $code, expected 1 with exactly line $line reported" >&2
    exit 1
  fi
  echo "oracle control $name: $(grep '^line ' "out/oracle_$name.log")"
}
plant value 'run 4 radix2Staged '
plant cost 'cost 4 radix2Staged 4 '
plant selection 'select 4 ops '

step "negative control: the oracle rejects a copy of the vectors with one cost line deleted, and reports exactly that request"
# In a copy of the vectors, delete the first line that starts with 'cost 4 radix2Fused '; the
# oracle must exit with 1 and report request 4 and nothing else.
python3 - out/vectors.txt out/vectors_missing.txt <<'PY'
import sys
src, dst = sys.argv[1:]
lines = open(src).read().split("\n")
i = next((i for i, l in enumerate(lines) if l.startswith("cost 4 radix2Fused ")), None)
if i is None:
    sys.exit("no vector starts with: cost 4 radix2Fused ")
del lines[i]
open(dst, "w").write("\n".join(lines))
PY
set +e
python3 -I check_vectors.py out/vectors_missing.txt > out/oracle_missing.log 2>&1
code=$?
set -e
if [ "$code" -ne 1 ] || [ "$(grep -c '^line \|^request ' out/oracle_missing.log)" -ne 1 ] \
  || ! grep -q '^request 4: 0 cost radix2Fused [0-9]* lines, expected 1$' out/oracle_missing.log \
  || ! grep -q '^oracle: [0-9]* requests, [0-9]* run lines, 1 mismatches$' out/oracle_missing.log; then
  cat out/oracle_missing.log >&2
  echo "oracle control missing: exit code $code, expected 1 with exactly request 4 reported" >&2
  exit 1
fi
echo "oracle control missing: $(grep '^request ' out/oracle_missing.log)"

step "the hand-written Rust plans and the emitted conv8 against the vectors (bench_cpu.rs check)"
rustc --edition=2021 --crate-type lib -Dwarnings --crate-name conv8 out/conv8.rs -o out/libconv8.rlib
rustc --edition=2021 -Dwarnings -O bench_cpu.rs --extern conv8=out/libconv8.rlib -o out/bench_cpu
./out/bench_cpu check out/vectors.txt | tee out/cpu.log
python3 "$tc" grab "$rec" cpu.runs out/cpu.log '^vectors: ([0-9]+) direct runs'
python3 "$tc" grab "$rec" cpu.evals out/cpu.log ', ([0-9]+) plan evaluations'
python3 "$tc" grab "$rec" cpu.mismatches out/cpu.log ', ([0-9]+) mismatches$'

step "negative control: four mutated copies of bench_cpu.rs fail the check"
# mutate NAME FROM=>TO: a copy of bench_cpu.rs with the fixed text FROM replaced by TO (it must
# occur), which must compile and make the check exit with 1, with mismatches.
mutants=0
mutate() {
  local name="$1" dir="out/mutants/$1" code
  mkdir -p "$dir"
  python3 - bench_cpu.rs "$dir/bench_cpu.rs" "$2" <<'PY'
import sys
src, dst, pair = sys.argv[1:]
old, new = pair.split("=>")
text = open(src).read()
if old not in text:
    sys.exit(f"the text to mutate does not occur: {old}")
open(dst, "w").write(text.replace(old, new))
PY
  rustc --edition=2021 -O "$dir/bench_cpu.rs" --extern conv8=out/libconv8.rlib -o "$dir/bench_cpu" 2>/dev/null
  set +e
  "$dir/bench_cpu" check out/vectors.txt > "$dir/log" 2>&1
  code=$?
  set -e
  if [ "$code" != 1 ] || ! grep -q '^vectors: [0-9]* direct runs, [0-9]* plan evaluations, [1-9][0-9]* mismatches$' "$dir/log"; then
    tail -3 "$dir/log" >&2
    echo "mutant $name: exit code $code, expected 1 with mismatches" >&2
    exit 1
  fi
  mutants=$((mutants + 1))
  echo "mutant $name: $(grep '^vectors:' "$dir/log")"
}
# A twiddle factor of the radix-2 transform changed.
mutate twiddle 'let v = a[i + j + half] * tw[j * step] % M;=>let v = a[i + j + half] * tw[(j * step + 1) % tw.len()] % M;'
# The bit-reversal permutation removed.
mutate no-bitrev 'a.swap(i, j);=>let _ = (i, j);'
# The factor 1/n of the radix-2 inverse dropped.
mutate no-ninv '*v = *v * t.ninv % M;=>*v %= M;'
# The combined filter computed with one filter missing.
mutate combine 'for f in r.filters.iter().skip(1) {=>for f in r.filters.iter().skip(2) {'
[ "$mutants" -eq 4 ] || { echo "expected 4 mutants, ran $mutants" >&2; exit 1; }
python3 "$tc" set "$rec" mutants.count "$mutants"

step "tested claims: the manifest states what the checks above observed and what bench.sh recorded"
python3 "$tc" verify "$rec" tested-claims.txt out/manifest.json
# Teeth: the manifest with a wrong count of the direct runs must fail.
n=$(sed -n 's/^vectors: \([0-9]*\) direct runs.*/\1/p' out/cpu.log)
python3 "$tc" teeth "$rec" tested-claims.txt out/manifest.json cpu_matches_vectors \
  "on the $n direct run lines" "on the $((n + 1)) direct run lines"

current=""
echo "All conv-cost-model checks passed."
