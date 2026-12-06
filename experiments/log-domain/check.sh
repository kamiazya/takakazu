#!/usr/bin/env bash
# Run the checks of the log-domain experiment.
# Exit code 0 means every check passed. On the first failure, print which check failed
# and exit with a nonzero code.
#
# Steps: the self-test of the shared checker of emitted code (scripts/check-generated.sh);
# evident-std and the shared evidentc library each on its own (Lean core only); the mathlib
# build cache; the proofs (the model, the integer certificates of the tables and the controls,
# decided by the kernel, and the statements over ℝ with mathlib) and the generator; no
# native_decide; axioms of the theorems (none may trust Lean.ofReduceBool), and every theorem
# that a proven claim of the manifest names must be among them; code generation (rust, wesl,
# vectors, manifest; `generate vectors` fails unless every result of lns_mul and lns_div equals
# the model); the vectors against a model on Python's int that recomputes the table entries
# (check_vectors.py), and six vectors with a wrong result, which must each fail it with exactly
# one mismatch, at the added line, with the expected value; the static cost of the emitted
# functions against the committed cost.json (scripts/cost-check.py, with its negative control);
# rustc on the emitted Rust and naga on the emitted WESL (through the shared checker); the
# requirement checker (the proven claims met; sum_target_cost, which is unknown, unmet); the
# emitted Rust against the vectors and against a reference on i64 exponents on pseudo-random
# words (vectors_cpu.rs); and eight mutated copies of the emitted Rust, each of one function,
# which must each make vectors_cpu.rs fail on the vectors of that function only.
# Last, tested claims: the manifest must state what these checks observe (tool versions,
# counts; out/tested-claims.json), by scripts/tested-claims.py verify with the rules in
# tested-claims.txt; a copy with a wrong count must fail that verification.
#
# The generator imports LogDomain.Kernel only (Lean core and evidentc), so building it does not
# compile mathlib's C code. The emitted WGSL is validated, not run: there is no GPU run of this
# experiment.
#
# Usage: bash experiments/log-domain/check.sh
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
# reserves address space. Two arenas keep the reservation small without limiting the threads.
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

step "lake build of the shared evidentc library alone (repository root, no mathlib)"
(cd ../.. && lake build)

step "lake exe cache get (mathlib build cache)"
# Retry as experiments/binary32-real/check.sh does: the download of the cache tool has failed
# transiently in CI, leaving a broken archive that the next attempt would reuse.
mathlib_cache="${XDG_CACHE_HOME:-$HOME/.cache}/mathlib"
for attempt in 1 2 3; do
  if lake exe cache get; then break; fi
  if [ "$attempt" = 3 ]; then echo "lake exe cache get failed 3 times" >&2; exit 1; fi
  rm -f "$mathlib_cache"/leantar-*.tar.gz
  echo "lake exe cache get failed; retrying in $((attempt * 20))s" >&2
  sleep $((attempt * 20))
done

step "lake build (checks the proofs, the certificates of the tables and the controls)"
lake build

step "no native_decide in the sources"
if grep -rn "native_decide" LogDomain LogDomain.lean Main.lean; then
  echo "native_decide is not allowed (the kernel must decide concrete statements)" >&2
  exit 1
fi

step "axioms of the theorems"
axioms=$(lake env lean Axioms.lean)
echo "$axioms"
# Lean's three standard axioms only: no proof here may trust the compiler (Lean.ofReduceBool).
python3 -I ../../scripts/check-axioms.py check --count 61 <<<"$axioms"

step "code generation (rust, wesl, vectors, manifest)"
lake exe generate rust > out/log_domain.rs
lake exe generate wesl > out/log_domain.wesl
lake exe generate vectors > out/vectors.txt
lake exe generate manifest > out/manifest.json
for f in out/log_domain.rs out/log_domain.wesl out/vectors.txt out/manifest.json; do
  [ -s "$f" ] || { echo "generated file is empty: $f" >&2; exit 1; }
done
python3 "$tc" set "$rec" vectors.pairs "$(grep -c '^lns_mul ' out/vectors.txt)"
# A lower bound written here, not taken from the generator: the 324 pairs of edge results and
# 4000 pseudo-random pairs.
[ "$(grep -c '^lns_mul ' out/vectors.txt)" -ge 4324 ] \
  || { echo "out/vectors.txt: fewer than 4324 lines of lns_mul" >&2; exit 1; }
[ "$(grep -c '^lns_div ' out/vectors.txt)" -eq "$(grep -c '^lns_mul ' out/vectors.txt)" ] \
  || { echo "out/vectors.txt: lns_mul and lns_div have different numbers of lines" >&2; exit 1; }
[ "$(grep -c '^sum ' out/vectors.txt)" -eq "$(grep -c '^prod ' out/vectors.txt)" ] \
  || { echo "out/vectors.txt: prod and sum have different numbers of lines" >&2; exit 1; }
# The emitted functions add and compare; they do not multiply or divide.
if grep -nE 'wrapping_mul|[^/]/[^/]| % ' out/log_domain.rs | grep -v '^[0-9]*://'; then
  echo "out/log_domain.rs has a multiplication, a division or a remainder" >&2
  exit 1
fi
# The inputs of the theorems range_controls, zero_controls, add_controls, sum_order_controls
# and absorption_controls, with the values that the theorems pin.
for line in 'lns_mul 65535 32769 = 2147483648' 'lns_mul 1 98303 = 2147483649' \
    'lns_div 32768 0 = 2147483650' 'lns_div 0 0 = 2147483650' 'add 32768 32768 = 32832' \
    'add 32768 98304 = 0' 'sum 32768 32896 32768 = 32934' 'sum 32768 32768 32896 = 32933' \
    'sum 32768 32256 98304 = 0' 'sum 32768 98304 32256 = 32256' 'encode 3 1 = 32869' \
    'encode 0 1 = none' 'encode 1 0 = none'; do
  grep -qxF "$line" out/vectors.txt || { echo "out/vectors.txt lacks the line: $line" >&2; exit 1; }
done

step "every theorem named by a proven claim is listed in Axioms.lean"
python3 - out/manifest.json Axioms.lean <<'PY'
import json, re, sys
manifest, axioms = sys.argv[1:]
listed = set(re.findall(r"^#print axioms (\S+)$", open(axioms).read(), re.M))
missing, named = [], 0
for c in json.load(open(manifest))["claims"]:
    if c["status"] != "proven":
        continue
    for name in re.findall(r"((?:LogDomain|Evidentc)\.[A-Za-z0-9_.'?]+?)(?=[,; )]|$)", c["evidence"]):
        named += 1
        if name not in listed:
            missing.append(name)
if missing or named == 0:
    sys.exit(f"theorems named by proven claims but not in Axioms.lean: {missing} (named: {named})")
print(f"theorems named by proven claims, all in Axioms.lean: {named}")
PY

step "the vectors against the Python model (check_vectors.py)"
python3 check_vectors.py out/vectors.txt | tee out/check_vectors.log
python3 "$tc" grab "$rec" python.count out/check_vectors.log '^Lean vectors compared with the Python model: ([0-9]+), [0-9]+ mismatches$'
python3 "$tc" grab "$rec" python.mismatches out/check_vectors.log '^Lean vectors compared with the Python model: [0-9]+, ([0-9]+) mismatches$'
for kind in lns_mul add prod encode; do
  python3 "$tc" grab "$rec" "python.$kind" out/check_vectors.log "^$kind: ([0-9]+) lines\$"
done

step "negative control: check_vectors.py rejects a wrong product, an unreported division by zero, a sum one step off, the nearest exponent in place of the model's sum, a product that ignores a zero, and a conversion one step off"
# One more line of the vectors, each with a wrong result, and the result that check_vectors.py
# must expect: 1 * 1 with the word of 2^(1/64); 1 / 0 as zero; 1 + 1 one step above 2; the sum
# of 1, 4 and 1 as 2^(165/64), a nearest exponent of 6, where the model returns 2^(166/64);
# the product of 1 and 0 as 1; and 3 as 2^(102/64). check_vectors.py must exit with 1 and
# report exactly one mismatch, at the number of the added line, with the expected word.
planted=$(($(wc -l < out/vectors.txt) + 1))
controls=0
while IFS='|' read -r line want; do
  { cat out/vectors.txt; echo "$line"; } > out/vectors_control.txt
  set +e
  python3 check_vectors.py out/vectors_control.txt > out/check_vectors_control.log 2>&1
  rc=$?
  set -e
  if [ "$rc" -ne 1 ] || ! grep -qE '^Lean vectors compared with the Python model: [0-9]+, 1 mismatches$' out/check_vectors_control.log \
    || ! grep -qxF "line $planted: ${line% = *}: vector ${line##* = }, expected $want" out/check_vectors_control.log; then
    cat out/check_vectors_control.log >&2
    echo "check_vectors.py did not report exactly one mismatch, at line $planted with the expected $want (exit code $rc): $line" >&2
    exit 1
  fi
  echo "check_vectors.py: one mismatch at line $planted (exit code 1), expected $want, as expected: $line"
  controls=$((controls + 1))
done <<'LINES'
lns_mul 32768 32768 = 32769|32768
lns_div 32768 0 = 0|2147483650
add 32768 32768 = 32833|32832
sum 32768 32896 32768 = 32933|32934
prod 32768 0 = 32768|0
encode 3 1 = 32870|32869
LINES
[ "$controls" -eq 6 ] || { echo "expected 6 controls of the vectors, ran $controls" >&2; exit 1; }

step "static cost: the committed cost.json equals the generator's (scripts/cost-check.py)"
lake exe generate cost > out/cost.json
python3 ../../scripts/cost-check.py cost.json out/cost.json out/manifest.json

step "rustc compiles the emitted Rust (printed from the Rust AST; shared checker, full library build)"
bash "$checker" rust out out/log_domain.rs
python3 "$tc" set "$rec" rustc "$(rustc --version | cut -d' ' -f2)"
python3 "$tc" set "$rec" host "$(uname -m) $(uname -s)"

step "naga validates the emitted WESL as WGSL (printed from the WGSL AST; shared checker)"
bash "$checker" wgsl out/log_domain.wesl
python3 "$tc" set "$rec" naga-cli "$(naga --version)"

step "generate check: the proven claims are met; sum_target_cost, which is unknown, is not"
lake exe generate check word_encoding=proven,exceptional_cases=proven,product_quotient_exact=proven,tables_nearest=proven,sum_within_half_step=proven,kernels_compared=proven,conversion_nearest=proven,kernel_ir_programs=proven,lowering_exact_rust=proven,lowering_exact_wesl=proven
set +e
lake exe generate check kernel_ir_programs=proven,sum_target_cost=proven > out/check_unmet.log 2>&1
rc=$?
set -e
cat out/check_unmet.log
if [ "$rc" -ne 1 ] || ! grep -qF 'sum_target_cost: required proven, actual unknown' out/check_unmet.log \
  || [ "$(grep -c '^  [a-z_0-9]*: required' out/check_unmet.log || true)" -ne 1 ]; then
  echo "generate check did not report exactly sum_target_cost as unmet with exit code 1 (exit code $rc)" >&2
  exit 1
fi
echo "generate check: sum_target_cost unmet (exit code 1), as expected"

step "the emitted Rust against the vectors and against the reference on i64 exponents"
rustc --edition=2021 -Dwarnings -O vectors_cpu.rs --extern log_domain=out/liblog_domain.rlib -o out/vectors_cpu
./out/vectors_cpu out/vectors.txt | tee out/vectors_cpu.log
python3 "$tc" grab "$rec" cpu.vectors out/vectors_cpu.log '^vectors: ([0-9]+) lines, [0-9]+ mismatches '
python3 "$tc" grab "$rec" cpu.vectors.mismatches out/vectors_cpu.log '^vectors: [0-9]+ lines, ([0-9]+) mismatches '
python3 "$tc" grab "$rec" cpu.reference out/vectors_cpu.log '^reference comparison: ([0-9]+) pairs of words'
python3 "$tc" grab "$rec" cpu.reference.mismatched out/vectors_cpu.log '^reference comparison: .*, ([0-9]+) mismatched$'

step "negative control: eight mutated copies of the emitted Rust, each of one function, fail vectors_cpu.rs on the vectors of that function only"
# mutate NAME FN FROM TO: a copy of the emitted Rust with the fixed text FROM, which must occur
# exactly once in the body of the function FN (from `pub fn FN(` to the closing brace of the
# item), replaced by TO; it must compile and make vectors_cpu exit with 1, with mismatches on
# the vectors of FN and none on the vectors of the other function.
mutants=0
mutate() {
  local name="$1" fn="$2" dir="out/mutants/$1" code
  mkdir -p "$dir"
  python3 - "$fn" "$3" "$4" out/log_domain.rs "$dir/log_domain.rs" <<'PY'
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
  rustc --edition=2021 --crate-type lib -Dwarnings --crate-name log_domain "$dir/log_domain.rs" -o "$dir/liblog_domain.rlib"
  rustc --edition=2021 -Dwarnings -O vectors_cpu.rs --extern log_domain="$dir/liblog_domain.rlib" -o "$dir/vectors_cpu"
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
# lns_mul: the overflow threshold is one too large.
mutate mul-overflow lns_mul 'if 98303u32 < t {' 'if 98304u32 < t {'
# lns_mul: the underflow threshold is one too small.
mutate mul-underflow lns_mul 'if t < 32769u32 {' 'if t < 32768u32 {'
# lns_mul: the signs are combined by or.
mutate mul-sign lns_mul '(a >> 16u32) ^ (b >> 16u32)' '(a >> 16u32) | (b >> 16u32)'
# lns_mul: the constant added to remove the bias from the sum of the fields is one larger.
mutate mul-bias lns_mul 't.wrapping_add(4294934528u32)' 't.wrapping_add(4294934529u32)'
# lns_mul: an exceptional first operand returns the second.
mutate mul-exceptional lns_mul 'if 2147483647u32 < a { a }' 'if 2147483647u32 < a { b }'
# lns_div: a zero divisor is not reported.
mutate div-zero lns_div 'if b == 0u32 { 2147483650u32 }' 'if b == 0u32 { 0u32 }'
# lns_div: the constant of the subtraction is one too small.
mutate div-constant lns_div '.wrapping_add(65537u32)' '.wrapping_add(65536u32)'
# lns_div: the exponent field of the divisor is not complemented (added, not subtracted).
mutate div-complement lns_div '(b & 65535u32) ^ 4294967295u32' '(b & 65535u32) ^ 0u32'
[ "$mutants" -eq 8 ] || { echo "expected 8 mutants, ran $mutants" >&2; exit 1; }
python3 "$tc" set "$rec" mutants.count "$mutants"

step "tested claims: the manifest states what the checks above observed"
python3 "$tc" verify "$rec" tested-claims.txt out/manifest.json
# Teeth: the manifest with a wrong count of the vectors must fail.
n=$(sed -n 's/^vectors: \([0-9]*\) lines.*/\1/p' out/vectors_cpu.log)
python3 "$tc" teeth "$rec" tested-claims.txt out/manifest.json cpu_matches_reference \
  "equal the vectors on the $n vector lines" "equal the vectors on the $((n + 1)) vector lines"

current=""
echo "All log-domain checks passed."
