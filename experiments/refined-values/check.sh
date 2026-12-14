#!/usr/bin/env bash
# Run the checks of the refined-values experiment.
# Exit code 0 means every check passed. On the first failure, print which check failed
# and exit with a nonzero code.
#
# Steps: the self-test of the shared checker of emitted code (scripts/check-generated.sh);
# evident-std and the shared evidentc library each on its own; the proofs, the concrete
# instances and the negative controls (decided by the kernel) and the generator (Lean core,
# evidentc, experiments/overflow-policy, experiments/conversions and experiments/two-sum, no
# mathlib, every Lean process under a bound of 3 GiB of resident memory); no native_decide;
# axioms of the theorems (none may trust Lean.ofReduceBool), and every theorem that a proven
# claim of the manifest names must be among them; code generation (rust, wesl, vectors,
# manifest; `generate vectors` fails unless every result of every program equals the model);
# the vectors against Python's int (check_vectors.py), and four vectors with a wrong result,
# which must each fail it with exactly one mismatch, at the added line; the static cost of the emitted functions
# against the committed cost.json (scripts/cost-check.py, with its negative control); rustc on
# the emitted Rust and naga on the emitted WESL (through the shared checker); the requirement
# checker (the proven claims met; evidence_reaches_lowering, which is not proven, unmet); the
# emitted Rust against the vectors and against a reference in u64 on pseudo-random inputs
# (vectors_cpu.rs); and six mutated copies of the emitted Rust, each of one function, which
# must each make vectors_cpu.rs fail on the vectors of that function only.
# Last, tested claims: the manifest must state what these checks observe (tool versions,
# counts; out/tested-claims.json), by scripts/tested-claims.py verify with the rules in
# tested-claims.txt; a copy with a wrong count must fail that verification.
#
# The emitted WGSL is validated, not run: there is no GPU run of this experiment.
#
# Usage: bash experiments/refined-values/check.sh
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

# naga is required too; the self-test of the shared checker fails with exit code 127 if it or
# rustc is missing.
for tool in lake python3 rustc; do
  command -v "$tool" >/dev/null || { echo "FAIL: required tool not found: $tool" >&2; exit 127; }
done

checker=../../scripts/check-generated.sh
# What the checks observe, for the tested claims of the manifest (scripts/tested-claims.py).
tc=../../scripts/tested-claims.py
rec=out/tested-claims.json
mkdir -p out
rm -f "$rec"

step "shared checker self-test: rustc and naga present, a u32 shift by 32 rejected in Rust and WGSL"
bash "$checker" self-test out/check-generated-self-test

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

step "lake build (checks the proofs, the concrete instances and the negative controls), every process under $((rss_kib / 1048576)) GiB of resident memory"
$lean_mem "$rss_kib" --vm-kib "$vm_kib" -- lake build

step "no native_decide in the sources"
if grep -rn "native_decide" RefinedValues RefinedValues.lean Main.lean; then
  echo "native_decide is not allowed (the kernel must decide concrete statements)" >&2
  exit 1
fi

step "axioms of the theorems"
axioms=$($lean_mem "$rss_kib" --vm-kib "$vm_kib" -- lake env lean Axioms.lean)
echo "$axioms"
# No proof here may trust the compiler (Lean.ofReduceBool).
python3 -I ../../scripts/check-axioms.py check --count 97 <<<"$axioms"

step "code generation (rust, wesl, vectors, manifest)"
lake exe generate rust > out/refined_values.rs
lake exe generate wesl > out/refined_values.wesl
lake exe generate vectors > out/vectors.txt
lake exe generate manifest > out/manifest.json
for f in out/refined_values.rs out/refined_values.wesl out/vectors.txt out/manifest.json; do
  [ -s "$f" ] || { echo "generated file is empty: $f" >&2; exit 1; }
done
python3 "$tc" set "$rec" vectors.count "$(wc -l < out/vectors.txt | tr -d ' ')"
# Every remainder has the divisor guard, and the erased function has no comparison with a bound.
[ "$(grep -cF '% (if m == 0u32 { 1u32 } else { m })' out/refined_values.rs)" -eq 3 ] || { echo "out/refined_values.rs: not three remainders with the divisor guard" >&2; exit 1; }
[ "$(grep -cF '% select(m, 1u, m == 0u)' out/refined_values.wesl)" -eq 3 ] || { echo "out/refined_values.wesl: not three remainders with the divisor guard" >&2; exit 1; }
[ "$(grep -c '^    let ok = ' out/refined_values.rs)" -eq 2 ] || { echo "out/refined_values.rs: not two functions with checks" >&2; exit 1; }
# The rejected input of the theorems erased_differs and targets_differ.
grep -qxF 'index_checked 65536 0 1 = 0 0' out/vectors.txt || { echo "out/vectors.txt: index_checked does not reject (65536, 0, 1)" >&2; exit 1; }
grep -qxF 'index_boundary 65536 0 1 = 0 0' out/vectors.txt || { echo "out/vectors.txt: index_boundary does not reject (65536, 0, 1)" >&2; exit 1; }
grep -qxF 'index_erased 65536 0 1 = 0 1' out/vectors.txt || { echo "out/vectors.txt: index_erased does not accept (65536, 0, 1)" >&2; exit 1; }

step "every theorem named by a proven claim is listed in Axioms.lean"
python3 - out/manifest.json Axioms.lean <<'PY'
import json, re, sys
manifest, axioms = sys.argv[1:]
listed = set(re.findall(r"^#print axioms (\S+)$", open(axioms).read(), re.M))
missing, named = [], 0
for c in json.load(open(manifest))["claims"]:
    if c["status"] != "proven":
        continue
    for name in re.findall(r"((?:RefinedValues|Conversions|TwoSum|OverflowPolicy)\.[A-Za-z0-9_.']+?)(?=[,; )]|$)", c["evidence"]):
        named += 1
        if name not in listed:
            missing.append(name)
if missing or named == 0:
    sys.exit(f"theorems named by proven claims but not in Axioms.lean: {missing} (named: {named})")
print(f"theorems named by proven claims, all in Axioms.lean: {named}")
PY

step "the vectors against Python's int (check_vectors.py)"
python3 check_vectors.py out/vectors.txt | tee out/check_vectors.log
python3 "$tc" grab "$rec" python.count out/check_vectors.log "^Lean vectors compared with Python's int: ([0-9]+), [0-9]+ mismatches\$"
python3 "$tc" grab "$rec" python.mismatches out/check_vectors.log "^Lean vectors compared with Python's int: [0-9]+, ([0-9]+) mismatches\$"

step "negative control: check_vectors.py rejects a boundary check erased, a missing zero check, a rejection by the erased function and a value without the remainder"
# One more line of the vectors, each with a wrong result: index_checked accepting a = 65536;
# index_boundary accepting m = 0; index_erased rejecting an input outside the contract; and
# index_checked returning a * b + a = 15 where (3 * 4 + 3) mod 5 = 0. check_vectors.py must
# exit with 1 and report exactly one mismatch, at the number of the added line, with the
# arguments of that line.
planted=$(($(wc -l < out/vectors.txt) + 1))
controls=0
while IFS= read -r line; do
  { cat out/vectors.txt; echo "$line"; } > out/vectors_control.txt
  set +e
  python3 check_vectors.py out/vectors_control.txt > out/check_vectors_control.log 2>&1
  rc=$?
  set -e
  # `name a b m` of the added line, as check_vectors.py prints it: `name(a, b, m)`.
  read -r cname ca cb cm _ <<<"$line"
  if [ "$rc" -ne 1 ] || ! grep -qE "^Lean vectors compared with Python's int: [0-9]+, 1 mismatches\$" out/check_vectors_control.log \
    || ! grep -qF "line $planted: $cname($ca, $cb, $cm): vector " out/check_vectors_control.log; then
    cat out/check_vectors_control.log >&2
    echo "check_vectors.py did not report exactly one mismatch, at line $planted (exit code $rc): $line" >&2
    exit 1
  fi
  echo "check_vectors.py: one mismatch at line $planted (exit code 1), as expected: $line"
  controls=$((controls + 1))
done <<'LINES'
index_checked 65536 0 1 = 0 1
index_boundary 1 1 0 = 0 1
index_erased 65536 0 1 = 0 0
index_checked 3 4 5 = 15 1
LINES
[ "$controls" -eq 4 ] || { echo "expected 4 controls of the vectors, ran $controls" >&2; exit 1; }

step "static cost: the committed cost.json equals the generator's (scripts/cost-check.py)"
lake exe generate cost > out/cost.json
python3 ../../scripts/cost-check.py cost.json out/cost.json out/manifest.json

step "rustc compiles the emitted Rust (printed from the Rust AST; shared checker, full library build)"
bash "$checker" rust out out/refined_values.rs
python3 "$tc" set "$rec" rustc "$(rustc --version | cut -d' ' -f2)"
python3 "$tc" set "$rec" host "$(uname -m) $(uname -s)"

step "naga validates the emitted WESL as WGSL (printed from the WGSL AST; shared checker)"
bash "$checker" wgsl out/refined_values.wesl
python3 "$tc" set "$rec" naga-cli "$(naga --version)"

step "generate check: the proven claims are met; evidence_reaches_lowering, which is not proven, is not"
lake exe generate check evidence_rules=proven,contracts_compose=proven,u32_propagation=proven,u32_conversions=proven,real_vs_rounded_positivity=proven,positive_is_library_comparison=proven,positivity_through_operations=proven,finiteness_needs_range=proven,erasure_safe=proven,boundary_validation_required=proven,kernel_model=proven,kernel_ir_programs=proven,lowering_exact_rust=proven,lowering_exact_wesl=proven
set +e
lake exe generate check erasure_safe=proven,evidence_reaches_lowering=proven > out/check_unmet.log 2>&1
rc=$?
set -e
cat out/check_unmet.log
if [ "$rc" -ne 1 ] || ! grep -qF 'evidence_reaches_lowering: required proven, actual unknown' out/check_unmet.log \
  || [ "$(grep -c '^  [a-z_0-9]*: required' out/check_unmet.log || true)" -ne 1 ]; then
  echo "generate check did not report exactly evidence_reaches_lowering as unmet with exit code 1 (exit code $rc)" >&2
  exit 1
fi
echo "generate check: evidence_reaches_lowering unmet (exit code 1), as expected"

step "the emitted Rust against the vectors and against the reference in u64"
rustc --edition=2021 -Dwarnings -O vectors_cpu.rs --extern refined_values=out/librefined_values.rlib -o out/vectors_cpu
./out/vectors_cpu out/vectors.txt | tee out/vectors_cpu.log
python3 "$tc" grab "$rec" cpu.vectors out/vectors_cpu.log '^vectors: ([0-9]+) lines, [0-9]+ mismatches$'
python3 "$tc" grab "$rec" cpu.vectors.mismatches out/vectors_cpu.log '^vectors: [0-9]+ lines, ([0-9]+) mismatches$'
python3 "$tc" grab "$rec" cpu.reference out/vectors_cpu.log '^reference comparison: ([0-9]+) argument triples'
python3 "$tc" grab "$rec" cpu.reference.mismatched out/vectors_cpu.log '^reference comparison: .*, ([0-9]+) mismatched$'

step "negative control: six mutated copies of the emitted Rust, each of one function, fail vectors_cpu.rs on the vectors of that function only"
# mutate NAME FN FROM TO: a copy of the emitted Rust with the fixed text FROM, which must occur
# exactly once in the body of the function FN (from `pub fn FN(` to the closing brace of the
# item), replaced by TO; it must compile and make vectors_cpu exit with 1, with mismatches on
# the vectors of FN and none on the vectors of the other functions.
mutants=0
mutate() {
  local name="$1" fn="$2" dir="out/mutants/$1" code
  mkdir -p "$dir"
  python3 - "$fn" "$3" "$4" out/refined_values.rs "$dir/refined_values.rs" <<'PY'
import sys
fn, old, new, src, dst = sys.argv[1:]
text = open(src).read()
start = text.find(f"pub fn {fn}(")
if start < 0:
    sys.exit(f"no function {fn}")
end = text.index("\n}\n", start) + 3
body = text[start:end]
if body.count(old) != 1:
    sys.exit(f"the text to mutate occurs {body.count(old)} times in {fn}: {old}")
open(dst, "w").write(text[:start] + body.replace(old, new) + text[end:])
PY
  rustc --edition=2021 --crate-type lib -Dwarnings --crate-name refined_values "$dir/refined_values.rs" -o "$dir/librefined_values.rlib"
  rustc --edition=2021 -Dwarnings -O vectors_cpu.rs --extern refined_values="$dir/librefined_values.rlib" -o "$dir/vectors_cpu"
  set +e
  "$dir/vectors_cpu" out/vectors.txt > "$dir/log" 2>&1
  code=$?
  set -e
  if [ "$code" != 1 ] || ! grep -q "^function $fn: [0-9]* vectors, [1-9][0-9]* mismatches\$" "$dir/log" \
    || [ "$(grep -c '^function [a-z_0-9]*: [0-9]* vectors, [1-9][0-9]* mismatches$' "$dir/log")" -ne 1 ]; then
    cat "$dir/log" >&2
    echo "mutant $name: exit code $code, expected 1 with mismatches on the vectors of $fn and of no other function" >&2
    exit 1
  fi
  mutants=$((mutants + 1))
  echo "mutant $name: $(grep -m1 "^function $fn:" "$dir/log")"
}
# index_checked: the bound of a is one too large.
mutate checked-bound-a index_checked 'if a < 65536u32 {' 'if a < 65537u32 {'
# index_checked: the bound of m is one too large.
mutate checked-bound-m index_checked 'if m < 65537u32 {' 'if m < 65538u32 {'
# index_boundary: the bound of b is one too large.
mutate boundary-bound-b index_boundary 'if b < 65536u32 {' 'if b < 65537u32 {'
# index_boundary: no check that m is not zero.
mutate boundary-no-zero-check index_boundary 'if m == 0u32 { 0u32 } else { if m < 65537u32' 'if m == 0u32 { 1u32 } else { if m < 65537u32'
# index_erased: the product without the added a.
mutate erased-no-add index_erased 'a.wrapping_mul(b).wrapping_add(a) %' 'a.wrapping_mul(b) %'
# index_erased: the divisor guard replaces 0 by 2.
mutate erased-guard index_erased '(if m == 0u32 { 1u32 } else { m })' '(if m == 0u32 { 2u32 } else { m })'
[ "$mutants" -eq 6 ] || { echo "expected 6 mutants, ran $mutants" >&2; exit 1; }
python3 "$tc" set "$rec" mutants.count "$mutants"

step "tested claims: the manifest states what the checks above observed"
python3 "$tc" verify "$rec" tested-claims.txt out/manifest.json
# Teeth: the manifest with a wrong count of the vectors must fail.
n=$(sed -n 's/^vectors: \([0-9]*\) lines.*/\1/p' out/vectors_cpu.log)
python3 "$tc" teeth "$rec" tested-claims.txt out/manifest.json cpu_matches_reference \
  "equal the vectors on the $n vector argument lists" "equal the vectors on the $((n + 1)) vector argument lists"

current=""
echo "All refined-values checks passed."
