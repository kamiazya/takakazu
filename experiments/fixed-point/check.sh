#!/usr/bin/env bash
# Run the checks of the fixed-point experiment.
# Exit code 0 means every check passed. On the first failure, print which check failed
# and exit with a nonzero code.
#
# Steps: the self-test of the shared checker of emitted code (scripts/check-generated.sh);
# evident-std and the shared evidentc library each on its own; the proofs, the negative controls
# (FixedPoint.Controls, decided by the kernel) and the generator (Lean core and evidentc only,
# every Lean process under a bound of 4 GiB of virtual memory); no native_decide; axioms of the
# theorems (none may trust Lean.ofReduceBool), and every theorem that a proven claim of the
# manifest names must be among them; code generation (rust, wesl, vectors, manifest; `generate
# vectors` fails unless every result of fir_floor and fir_nearest equals the model); the static
# cost of the emitted functions against the committed cost.json (scripts/cost-check.py, with its
# negative control); rustc on the emitted Rust and naga on the emitted WESL (through the shared
# checker); the decimal literals of fir_f32 against the exact coefficients (Python fractions);
# the requirement checker (the proven claims met; format_minimality, which is not proven,
# unmet); the emitted Rust against the vectors and the comparison with the exact values and
# binary32 (vectors_cpu.rs); and seven mutated copies of the emitted Rust, each of which must
# make vectors_cpu.rs fail.
# Last, tested claims: the manifest must state what these checks observe (tool versions,
# counts, errors; out/tested-claims.json) and the committed record of
# experiments/gpu-conformance/run-fixed-point.sh (records/fixed-point.json), by
# scripts/tested-claims.py verify with the rules in tested-claims.txt; a copy with a wrong count
# must fail that verification.
#
# The GPU run is by hand: bash ../gpu-conformance/run-fixed-point.sh after this script.
#
# Usage: bash experiments/fixed-point/check.sh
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
# reserves address space, which counts against the bound of ulimit -v below. Two arenas keep
# the reservation within the bound without limiting the threads.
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

# The memory bound of every Lean process (ulimit -v, in KiB).
mem_kib=4194304
step "lake build of the shared evidentc library alone (repository root, no mathlib), every process under $((mem_kib / 1048576)) GiB of virtual memory"
(cd ../.. && ulimit -v "$mem_kib" && lake build)

step "lake build (checks the proofs and the negative controls), every process under $((mem_kib / 1048576)) GiB of virtual memory"
(ulimit -v "$mem_kib" && lake build)

step "no native_decide in the sources"
if grep -rn "native_decide" FixedPoint FixedPoint.lean Main.lean; then
  echo "native_decide is not allowed (the kernel must decide concrete statements)" >&2
  exit 1
fi

step "axioms of the theorems"
axioms=$(ulimit -v "$mem_kib" && lake env lean Axioms.lean)
echo "$axioms"
if echo "$axioms" | grep -q sorryAx; then
  echo "a theorem depends on sorryAx" >&2
  exit 1
fi
allowed='propext|Classical.choice|Quot.sound'
unexpected=$(echo "$axioms" | sed -n 's/.*depends on axioms: \[\(.*\)\]/\1/p' | tr ',' '\n' | tr -d ' ' | grep -Ev "^($allowed)$" || true)
if [ -n "$unexpected" ]; then
  echo "unexpected axioms (no proof here may trust Lean.ofReduceBool): $unexpected" >&2
  exit 1
fi
reports=$(echo "$axioms" | grep -c -e 'depends on axioms' -e 'does not depend on any axioms' || true)
if [ "$reports" -ne 61 ]; then
  echo "expected axiom reports for 61 theorems, got $reports" >&2
  exit 1
fi

step "code generation (rust, wesl, vectors, manifest)"
lake exe generate rust > out/fixed_point.rs
lake exe generate wesl > out/fixed_point.wesl
lake exe generate vectors > out/vectors.txt
lake exe generate manifest > out/manifest.json
for f in out/fixed_point.rs out/fixed_point.wesl out/vectors.txt out/manifest.json; do
  [ -s "$f" ] || { echo "generated file is empty: $f" >&2; exit 1; }
done
# The coefficients and the rounding are printed as the plan prescribes.
grep -qF 'x2.wrapping_mul(3979u32)' out/fixed_point.rs || { echo "out/fixed_point.rs: no coefficient 3979" >&2; exit 1; }
grep -qF 'let q = ((s ^ m) >> 13u) ^ m;' out/fixed_point.wesl || { echo "out/fixed_point.wesl: no arithmetic shift by 13" >&2; exit 1; }

step "every theorem named by a proven claim is listed in Axioms.lean"
python3 - out/manifest.json Axioms.lean <<'PY'
import json, re, sys
manifest, axioms = sys.argv[1:]
listed = set(re.findall(r"^#print axioms (\S+)$", open(axioms).read(), re.M))
missing, named = [], 0
for c in json.load(open(manifest))["claims"]:
    if c["status"] != "proven":
        continue
    for name in re.findall(r"(FixedPoint\.[A-Za-z0-9_.]+?)(?=[,; )]|$)", c["evidence"]):
        named += 1
        if name not in listed:
            missing.append(name)
if missing or named == 0:
    sys.exit(f"theorems named by proven claims but not in Axioms.lean: {missing} (named: {named})")
print(f"theorems named by proven claims, all in Axioms.lean: {named}")
PY

step "static cost: the committed cost.json equals the generator's (scripts/cost-check.py)"
lake exe generate cost > out/cost.json
python3 ../../scripts/cost-check.py cost.json out/cost.json out/manifest.json

step "rustc compiles the emitted Rust (printed from the Rust AST; shared checker, full library build)"
bash "$checker" rust out out/fixed_point.rs
python3 "$tc" set "$rec" rustc "$(rustc --version | cut -d' ' -f2)"
python3 "$tc" set "$rec" host "$(uname -m) $(uname -s)"

step "naga validates the emitted WESL as WGSL (printed from the WGSL AST; shared checker)"
bash "$checker" wgsl out/fixed_point.wesl
python3 "$tc" set "$rec" naga-cli "$(naga --version)"

step "the decimal literals of fir_f32 round to the binary32 values nearest to the coefficients"
python3 - out/fixed_point.rs > out/literals.log <<'PY'
import re, sys
from fractions import Fraction as Fr

def rn32(x):
    """The binary32 value nearest to the positive rational x (ties to even), normal range."""
    e = 0
    while x >= 2:
        x /= 2
        e += 1
    while x < 1:
        x *= 2
        e -= 1
    m = x * 2 ** 23
    q, r = m.numerator // m.denominator, m - m.numerator // m.denominator
    if r > Fr(1, 2) or (r == Fr(1, 2) and q % 2 == 1):
        q += 1
    return Fr(q) * Fr(2) ** (e - 23)

text = open(sys.argv[1]).read()
lits = sorted(set(re.findall(r"\((0\.[0-9]+)\)", text)))
want = {"0.085714286": Fr(3, 35), "0.342857143": Fr(12, 35), "0.485714286": Fr(17, 35)}
if lits != sorted(want):
    sys.exit(f"unexpected literals in fir_f32: {lits}")
ok = sum(rn32(Fr(l)) == rn32(want[l]) for l in lits)
print(f"literals: {ok} of {len(lits)} round to the binary32 value nearest to the coefficient")
if ok != len(lits):
    sys.exit(1)
PY
cat out/literals.log
python3 "$tc" grab "$rec" literals.ok out/literals.log '^literals: ([0-9]+) of [0-9]+ round'

step "generate check: the proven claims are met; format_minimality, which is not proven, is not"
lake exe generate check derived_format_sound=proven,kernel_computes_plan=proven,negative_controls=proven,rust_lowering_exact=proven,wgsl_lowering_exact=proven,mul_rescaled=proven,rescale=proven
set +e
lake exe generate check derived_format_sound=proven,format_minimality=proven > out/check_unmet.log 2>&1
rc=$?
set -e
cat out/check_unmet.log
if [ "$rc" -ne 1 ] || ! grep -qF 'format_minimality: required proven, actual unknown' out/check_unmet.log \
  || [ "$(grep -c '^  [a-z_0-9]*: required' out/check_unmet.log || true)" -ne 1 ]; then
  echo "generate check did not report exactly format_minimality as unmet with exit code 1 (exit code $rc)" >&2
  exit 1
fi
echo "generate check: format_minimality unmet (exit code 1), as expected"

step "the emitted Rust against the vectors, and the comparison with the exact values and binary32"
rustc --edition=2021 -Dwarnings -O vectors_cpu.rs --extern fixed_point=out/libfixed_point.rlib -o out/vectors_cpu
./out/vectors_cpu out/vectors.txt | tee out/vectors_cpu.log
python3 "$tc" grab "$rec" vectors.kernel out/vectors_cpu.log '^vectors: ([0-9]+) kernel inputs'
python3 "$tc" grab "$rec" vectors.f32 out/vectors_cpu.log '^vectors: [0-9]+ kernel inputs, ([0-9]+) binary32 inputs'
python3 "$tc" grab "$rec" vectors.encode out/vectors_cpu.log ' ([0-9]+) rationals, [0-9]+ mismatches$'
python3 "$tc" grab "$rec" vectors.mismatches out/vectors_cpu.log ' rationals, ([0-9]+) mismatches$'
python3 "$tc" grab "$rec" comparison.count out/vectors_cpu.log '^comparison: ([0-9]+) input vectors'
python3 "$tc" grab "$rec" comparison.above out/vectors_cpu.log '^comparison: [0-9]+ input vectors, ([0-9]+) results above the tolerance'
python3 "$tc" grab "$rec" comparison.floor out/vectors_cpu.log '^fixed floor max error: (.*)$'
python3 "$tc" grab "$rec" comparison.nearest out/vectors_cpu.log '^fixed nearest max error: (.*)$'
python3 "$tc" grab "$rec" comparison.f32 out/vectors_cpu.log '^binary32 max error: (.*)$'

step "negative control: seven mutated copies of the emitted Rust each fail vectors_cpu.rs"
# mutate NAME FROM TO: a copy of the emitted Rust with every occurrence of the fixed text FROM
# replaced by TO, which must compile and make vectors_cpu exit with 1 with mismatches.
mutants=0
mutate() {
  local name="$1" dir="out/mutants/$1" code
  mkdir -p "$dir"
  python3 - "$2" "$3" out/fixed_point.rs "$dir/fixed_point.rs" <<'PY'
import sys
old, new, src, dst = sys.argv[1:]
text = open(src).read()
if text.count(old) == 0:
    sys.exit(f"the text to mutate does not occur: {old}")
open(dst, "w").write(text.replace(old, new))
PY
  rustc --edition=2021 --crate-type lib -Dwarnings --crate-name fixed_point "$dir/fixed_point.rs" -o "$dir/libfixed_point.rlib"
  rustc --edition=2021 -Dwarnings -O vectors_cpu.rs --extern fixed_point="$dir/libfixed_point.rlib" -o "$dir/vectors_cpu"
  set +e
  "$dir/vectors_cpu" out/vectors.txt > "$dir/log" 2>&1
  code=$?
  set -e
  if [ "$code" != 1 ] || ! grep -q '^vectors: .* [1-9][0-9]* mismatches$' "$dir/log"; then
    cat "$dir/log" >&2
    echo "mutant $name: exit code $code, expected 1 with mismatches" >&2
    exit 1
  fi
  mutants=$((mutants + 1))
  echo "mutant $name: $(grep -m1 '^vectors:' "$dir/log")"
}
mutate coefficient 'x2.wrapping_mul(3979u32)' 'x2.wrapping_mul(3980u32)'
mutate shift '>> 13u32) ^ m' '>> 12u32) ^ m'
mutate sign '(s >> 31u32).wrapping_mul(4294967295u32)' '(s >> 30u32).wrapping_mul(4294967295u32)'
mutate mask '(s & 8191u32)' '(s & 4095u32)'
mutate half '.wrapping_add(4095u32)' '.wrapping_add(4096u32)'
mutate parity '.wrapping_add(q & 1u32)' '.wrapping_add(q & 0u32)'
mutate f32-sign '- ((x4) * (0.085714286))' '+ ((x4) * (0.085714286))'
python3 "$tc" set "$rec" mutants.count "$mutants"

step "tested claims: the manifest states what the checks above and the record of run-fixed-point.sh observed"
python3 "$tc" verify "$rec" tested-claims.txt out/manifest.json
# Teeth: the manifest with a wrong count of the kernel vectors must fail.
n=$(sed -n 's/^vectors: \([0-9]*\) kernel inputs.*/\1/p' out/vectors_cpu.log)
python3 "$tc" teeth "$rec" tested-claims.txt out/manifest.json cpu_matches_vectors \
  "on the $n input vectors" "on the $((n + 1)) input vectors"

current=""
echo "All fixed-point checks passed."
