#!/usr/bin/env bash
# Run the checks of the limb-float experiment.
# Exit code 0 means every check passed. On the first failure, print which check failed
# and exit with a nonzero code.
#
# Steps: the self-test of the shared checker of emitted code (scripts/check-generated.sh);
# evident-std and the shared evidentc library each on its own; the proofs, the concrete
# instances and negative controls (LimbFloat.Controls, decided by the kernel) and the
# generator (Lean core, evidentc, experiments/binary-format and experiments/exact-rational, no
# mathlib, every Lean process under a bound of 3 GiB of resident memory); no native_decide;
# axioms of the theorems (none may trust Lean.ofReduceBool), and every theorem of this package
# that a proven claim of the manifest names must be among them; code generation (rust, wesl,
# vectors, manifest; `generate vectors` fails unless every result of the program is the
# encoding of the model's product); the vectors against Python's fractions module and Python's
# float (check_vectors.py), with negative controls: a copy of the vectors in which a tie is
# rounded up instead of to even must fail with exactly one mismatch of each comparison, at the
# changed line, and a copy with one more line whose operands are outside the domain must be
# rejected at that line; the static cost of the emitted function against the committed
# cost.json (scripts/cost-check.py, with its negative control); rustc on the emitted Rust and
# naga on the emitted WESL (through the shared checker); the requirement checker (the proven
# claims met; exceptional_cases, which is not implemented, unmet); the emitted Rust against
# the vectors and against the f64 multiplication of Rust on pseudo-random operands in the
# domain (vectors_cpu.rs); and nine mutated copies of the emitted Rust, which must each make
# vectors_cpu.rs fail on the vectors.
# Last, tested claims: the manifest must state what these checks observe (tool versions,
# counts; out/tested-claims.json), by scripts/tested-claims.py verify with the rules in
# tested-claims.txt; a copy with a wrong count must fail that verification.
#
# The emitted WGSL is validated, not run: there is no GPU run of this experiment.
#
# Usage: bash experiments/limb-float/check.sh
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
if grep -rn "native_decide" LimbFloat LimbFloat.lean Main.lean; then
  echo "native_decide is not allowed (the kernel must decide concrete statements)" >&2
  exit 1
fi

step "axioms of the theorems"
axioms=$($lean_mem "$rss_kib" --vm-kib "$vm_kib" -- lake env lean Axioms.lean)
echo "$axioms"
# No proof here may trust the compiler (Lean.ofReduceBool).
python3 -I ../../scripts/check-axioms.py check --count 63 <<<"$axioms"

step "code generation (rust, wesl, vectors, manifest)"
lake exe generate rust > out/limb_float.rs
lake exe generate wesl > out/limb_float.wesl
lake exe generate vectors > out/vectors.txt
lake exe generate manifest > out/manifest.json
for f in out/limb_float.rs out/limb_float.wesl out/vectors.txt out/manifest.json; do
  [ -s "$f" ] || { echo "generated file is empty: $f" >&2; exit 1; }
done
python3 "$tc" set "$rec" vectors.count "$(wc -l < out/vectors.txt | tr -d ' ')"
# The function returns two words, and uses no floating-point type and no 64-bit type.
grep -qF -- '-> [u32; 2] {' out/limb_float.rs || { echo "out/limb_float.rs: mul_f64_words does not return 2 words" >&2; exit 1; }
grep -qF -- '-> array<u32, 2> {' out/limb_float.wesl || { echo "out/limb_float.wesl: mul_f64_words does not return 2 words" >&2; exit 1; }
if grep -hv '^ *//' out/limb_float.rs out/limb_float.wesl | grep -nE '\b(f32|f64|u64|i64|u128)\b'; then
  echo "the emitted code names a floating-point type or a type wider than u32" >&2
  exit 1
fi

step "every theorem named by a proven claim is listed in Axioms.lean"
python3 - out/manifest.json Axioms.lean <<'PY'
import json, re, sys
manifest, axioms = sys.argv[1:]
listed = set(re.findall(r"^#print axioms (\S+)$", open(axioms).read(), re.M))
missing, named = [], 0
for c in json.load(open(manifest))["claims"]:
    if c["status"] != "proven":
        continue
    for name in re.findall(
        r"((?:LimbFloat|BinaryFormat|ExactRational|Evidentc)\.[A-Za-z0-9_.'?]+?)(?=[,; )]|$)", c["evidence"]
    ):
        named += 1
        if name not in listed:
            missing.append(name)
if missing or named == 0:
    sys.exit(f"theorems named by proven claims but not in Axioms.lean: {missing} (named: {named})")
print(f"theorems named by proven claims, all in Axioms.lean: {named}")
PY

step "the vectors against Python's fractions module and Python's float (check_vectors.py)"
python3 check_vectors.py out/vectors.txt | tee out/check_vectors.log
python3 "$tc" grab "$rec" python.fractions out/check_vectors.log "^vectors compared with Python's fractions module: ([0-9]+), [0-9]+ mismatches\$"
python3 "$tc" grab "$rec" python.fractions.mismatches out/check_vectors.log "^vectors compared with Python's fractions module: [0-9]+, ([0-9]+) mismatches\$"
python3 "$tc" grab "$rec" python.float out/check_vectors.log "^vectors compared with Python's float: ([0-9]+), [0-9]+ mismatches\$"
python3 "$tc" grab "$rec" python.float.mismatches out/check_vectors.log "^vectors compared with Python's float: [0-9]+, ([0-9]+) mismatches\$"

step "negative control: check_vectors.py rejects a tie rounded up, at its line, and operands outside the domain"
# Line 7 is the tie of LimbFloat.Controls.inDomainCases with an even quotient, which is rounded
# down; the copy has it rounded up, one unit in the last place higher.
tie='mul 3ff3243f 6a8885a3 3ff80000 00000000 = 3ffcb65f 1fccc874'
[ "$(sed -n 7p out/vectors.txt)" = "$tie" ] || { echo "line 7 of the vectors is not the tie: $(sed -n 7p out/vectors.txt)" >&2; exit 1; }
sed '7s/1fccc874$/1fccc875/' out/vectors.txt > out/vectors_wrong.txt
set +e
python3 check_vectors.py out/vectors_wrong.txt > out/check_vectors_control.log 2>&1
rc=$?
set -e
if [ "$rc" -ne 1 ] \
  || ! grep -qE "^vectors compared with Python's fractions module: [0-9]+, 1 mismatches\$" out/check_vectors_control.log \
  || ! grep -qE "^vectors compared with Python's float: [0-9]+, 1 mismatches\$" out/check_vectors_control.log \
  || [ "$(grep -c '^out/vectors_wrong.txt:7: .*: vector 3ffcb65f1fccc875, \(fractions\|float\) 3ffcb65f1fccc874$' out/check_vectors_control.log)" -ne 2 ] \
  || [ "$(grep -c '^out/vectors_wrong.txt:' out/check_vectors_control.log)" -ne 2 ]; then
  cat out/check_vectors_control.log >&2
  echo "check_vectors.py did not report exactly the tie of line 7, once for each comparison (exit code $rc)" >&2
  exit 1
fi
echo "check_vectors.py: one mismatch of each comparison, at line 7 (exit code 1), as expected"
# One more line: 0 * 1.5 with the words that the function returns there
# (LimbFloat.Controls.outside_domain_differs).
{ cat out/vectors.txt; echo 'mul 00000000 00000000 3ff80000 00000000 = 00080000 00000000'; } > out/vectors_outside.txt
last=$(wc -l < out/vectors_outside.txt | tr -d ' ')
set +e
python3 check_vectors.py out/vectors_outside.txt > out/check_vectors_control.log 2>&1
rc=$?
set -e
if [ "$rc" -ne 2 ] || ! grep -qxF "out/vectors_outside.txt:$last: the operands are outside the domain" out/check_vectors_control.log; then
  cat out/check_vectors_control.log >&2
  echo "check_vectors.py did not reject the operands outside the domain at line $last (exit code $rc)" >&2
  exit 1
fi
echo "check_vectors.py: operands outside the domain rejected at line $last (exit code 2), as expected"

step "static cost: the committed cost.json equals the generator's (scripts/cost-check.py)"
lake exe generate cost > out/cost.json
python3 ../../scripts/cost-check.py cost.json out/cost.json out/manifest.json

step "rustc compiles the emitted Rust (printed from the Rust AST; shared checker, full library build)"
bash "$checker" rust out out/limb_float.rs
python3 "$tc" set "$rec" rustc "$(rustc --version | cut -d' ' -f2)"
python3 "$tc" set "$rec" host "$(uname -m) $(uname -s)"

step "naga validates the emitted WESL as WGSL (printed from the WGSL AST; shared checker)"
bash "$checker" wgsl out/limb_float.wesl
python3 "$tc" set "$rec" naga-cli "$(naga --version)"

step "generate check: the proven claims are met; exceptional_cases, which is not implemented, is not"
lake exe generate check agreement_on_domain=proven,domain_on_model=proven,model_product_closed_form=proven,word_algorithm=proven,program_exact=proven,lowering_exact_rust=proven,lowering_exact_wesl=proven,outside_domain_not_rejected=proven
set +e
lake exe generate check agreement_on_domain=proven,exceptional_cases=proven > out/check_unmet.log 2>&1
rc=$?
set -e
cat out/check_unmet.log
if [ "$rc" -ne 1 ] || ! grep -qF 'exceptional_cases: required proven, actual unknown' out/check_unmet.log \
  || [ "$(grep -c '^  [a-z_0-9]*: required' out/check_unmet.log || true)" -ne 1 ]; then
  echo "generate check did not report exactly exceptional_cases as unmet with exit code 1 (exit code $rc)" >&2
  exit 1
fi
echo "generate check: exceptional_cases unmet (exit code 1), as expected"

step "the emitted Rust against the vectors and against the f64 multiplication"
rustc --edition=2021 -Dwarnings -O vectors_cpu.rs --extern limb_float=out/liblimb_float.rlib -o out/vectors_cpu
./out/vectors_cpu out/vectors.txt | tee out/vectors_cpu.log
python3 "$tc" grab "$rec" cpu.vectors out/vectors_cpu.log '^vectors: ([0-9]+) lines, [0-9]+ mismatches$'
python3 "$tc" grab "$rec" cpu.vectors.mismatches out/vectors_cpu.log '^vectors: [0-9]+ lines, ([0-9]+) mismatches$'
python3 "$tc" grab "$rec" cpu.reference out/vectors_cpu.log '^reference comparison: ([0-9]+) pairs in the domain'
python3 "$tc" grab "$rec" cpu.reference.mismatched out/vectors_cpu.log '^reference comparison: .*, ([0-9]+) mismatched$'
# The kinds of operands that the comparisons rely on must not be lost by a change of the
# generation: minimum counts, which are the counts observed when this was written.
# family OF MIN_TIES MIN_WORD_CARRIES MIN_CARRY_OUTS MIN_SMALLEST_BINADE MIN_LARGEST_BINADE
family() {
  python3 - out/vectors_cpu.log "$@" <<'PY'
import re, sys
log, of, *minimums = sys.argv[1:]
names = ["ties", "word carries", "significand carry-outs", "in the smallest normal binade", "in the largest finite binade"]
pattern = f"^families of the {re.escape(of)}: " + ", ".join(f"([0-9]+) {re.escape(n)}" for n in names) + "$"
found = re.findall(pattern, open(log).read(), re.M)
if len(found) != 1:
    sys.exit(f"{log}: expected one line of the families of the {of}, found {len(found)}")
for name, count, minimum in zip(names, found[0], minimums, strict=True):
    if int(count) < int(minimum):
        sys.exit(f"families of the {of}: {count} {name}, expected at least {minimum}")
print(f"families of the {of}: at least the minimum counts {' '.join(minimums)}")
PY
}
family vectors 1519 5 3 368 358
# No pair of the pseudo-random reference pairs has a word carry or a significand carry-out
# (0 observed): those two kinds are compared on the vectors only.
family "reference pairs" 337084 0 0 75273 75226

step "negative control: nine mutated copies of the emitted Rust fail vectors_cpu.rs on the vectors"
# mutate NAME MIN FROM TO: a copy of the emitted Rust with the fixed text FROM, which must occur
# exactly once, replaced by TO; it must compile and make vectors_cpu exit with 1, with at least
# MIN mismatches against the vectors (the count observed when this was written).
mutants=0
mutate() {
  local name="$1" dir="out/mutants/$1" code found
  mkdir -p "$dir"
  python3 - "$3" "$4" out/limb_float.rs "$dir/limb_float.rs" <<'PY'
import sys
old, new, src, dst = sys.argv[1:]
text = open(src).read()
if text.count(old) != 1:
    sys.exit(f"the text to mutate occurs {text.count(old)} times: {old}")
open(dst, "w").write(text.replace(old, new))
PY
  rustc --edition=2021 --crate-type lib -Dwarnings --crate-name limb_float "$dir/limb_float.rs" -o "$dir/liblimb_float.rlib"
  rustc --edition=2021 -Dwarnings -O vectors_cpu.rs --extern limb_float="$dir/liblimb_float.rlib" -o "$dir/vectors_cpu"
  set +e
  "$dir/vectors_cpu" out/vectors.txt > "$dir/log" 2>&1
  code=$?
  set -e
  found=$(sed -n 's/^vectors: [0-9]* lines, \([0-9]*\) mismatches$/\1/p' "$dir/log")
  if [ "$code" != 1 ] || [ -z "$found" ] || [ "$found" -lt "$2" ]; then
    cat "$dir/log" >&2
    echo "mutant $name: exit code $code with '$found' mismatches, expected 1 with at least $2 mismatches against the vectors" >&2
    exit 1
  fi
  mutants=$((mutants + 1))
  echo "mutant $name: $(grep -m1 '^vectors:' "$dir/log")"
  python3 "$tc" grab "$rec" "mutant.$name" "$dir/log" '^vectors: [0-9]+ lines, ([0-9]+) mismatches$'
}
# No implicit leading bit of the significand of a.
mutate no-implicit-bit 4931 'let a1 = (a_hi & 1048575u32).wrapping_add(1048576u32);' 'let a1 = a_hi & 1048575u32;'
# A product of 105 bits shifted without the bit that moves from the second into the third word.
mutate shift-drops-bit 934 'let m2 = if nb == 0u32 { (w2 << 1u32).wrapping_add(w1 >> 31u32) } else { w2 };' 'let m2 = if nb == 0u32 { w2 << 1u32 } else { w2 };'
# The sticky word without the lowest word: differs only where the remainder is half a unit
# plus bits of the lowest word only.
mutate sticky-without-low-word 2 'let st = if m0 == 0u32 {' 'let st = if m0 == m0 {'
# The sticky word without bits 32 to 51.
mutate sticky-without-mid-bits 2 'if (m1 & 1048575u32) == 0u32 { 0u32 } else { 1u32 }' 'if (m1 & 0u32) == 0u32 { 0u32 } else { 1u32 }'
# Ties rounded up instead of to even.
mutate ties-up 776 '{ if st == 0u32 { qlo & 1u32 } else { 1u32 } }' '{ if st == 0u32 { 1u32 } else { 1u32 } }'
# No rounding up at all: the quotient truncated.
mutate truncate 1982 'let rlo = qlo.wrapping_add(inc);' 'let rlo = qlo.wrapping_add(inc & 0u32);'
# No carry from the lower into the upper word of the rounded significand: differs only where
# the lower word of the quotient is 0xFFFFFFFF and it is rounded up.
mutate no-word-carry 5 'let rhi = qhi.wrapping_add(if rlo < inc { 1u32 } else { 0u32 });' 'let rhi = qhi.wrapping_add(if rlo < inc { 0u32 } else { 0u32 });'
# An exponent constant that is one too large.
mutate exponent-off-by-one 4931 '.wrapping_add(4294966272u32)' '.wrapping_add(4294966273u32)'
# The sign of the first operand in place of the sign of the second.
mutate sign-of-one-operand 2389 '(a_hi >> 31u32).wrapping_add(b_hi >> 31u32)' '(a_hi >> 31u32).wrapping_add(a_hi >> 31u32)'
[ "$mutants" -eq 9 ] || { echo "expected 9 mutants, ran $mutants" >&2; exit 1; }
python3 "$tc" set "$rec" mutants.count "$mutants"

step "tested claims: the manifest states what the checks above observed"
python3 "$tc" verify "$rec" tested-claims.txt out/manifest.json
# Teeth: the manifest with a wrong count of the vectors must fail.
n=$(sed -n 's/^vectors: \([0-9]*\) lines.*/\1/p' out/vectors_cpu.log)
python3 "$tc" teeth "$rec" tested-claims.txt out/manifest.json cpu_matches_reference \
  "equals the vectors on the $n vector argument lists" "equals the vectors on the $((n + 1)) vector argument lists"

current=""
echo "All limb-float checks passed."
