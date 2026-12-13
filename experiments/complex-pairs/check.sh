#!/usr/bin/env bash
# Run the checks of the complex-pairs experiment.
# Exit code 0 means every check passed. On the first failure, print which check failed
# and exit with a nonzero code.
#
# Steps: the self-test of the shared checker of emitted code (scripts/check-generated.sh);
# evident-std and the shared evidentc library each on its own; the mathlib build cache; the
# definitions (ComplexPairs.Defs, Lean core and evidentc only), the controls decided by the
# kernel (ComplexPairs.Proof.Controls) and the generator executable, every Lean process under a
# bound of 3 GiB of resident memory; the proofs (ComplexPairs.Proof.*, with mathlib and
# experiments/binary32-real), every Lean process under 6 GiB; no native_decide; axioms of the
# theorems (none may trust Lean.ofReduceBool), and every theorem that a proven claim of the
# manifest names must be among them; code generation (rust, wesl, vectors, manifest); the
# vectors against an implementation of binary32 on Python's fractions (check_vectors.py), which
# also checks the bounds of the theorems exactly on the lines with their hypotheses, and four
# vectors with one wrong result, which must each fail it with exactly one mismatch, at the
# added line; the static cost of the emitted functions against the committed cost.json
# (scripts/cost-check.py, with its negative control); rustc on the emitted Rust and naga on the
# emitted WESL (through the shared checker); the requirement checker (the proven claims met;
# not_covered, which is unknown, unmet); the emitted Rust against the vectors, with Smith's
# division composed from its two emitted branches and the inverted branch as a negative control
# (vectors_cpu.rs; bit equality up to NaN, scripts/f32_results.rs, with the counts of NaN words
# and of those with different bits); a control of that equality (a NaN of other bits matches; a
# NaN word changed to +0, and a +0 word changed to a NaN, each mismatch); Smith's division with the choice in the IR (ComplexPairs.Select) against
# divSmith32 on the vector inputs (`generate smith-sel`); and twelve mutated copies of the
# emitted Rust, each of one function, which must each make vectors_cpu.rs fail on the vectors
# of that function only.
# Last, tested claims: the manifest must state what these checks observe (tool versions,
# counts; out/tested-claims.json), by scripts/tested-claims.py verify with the rules in
# tested-claims.txt; a copy with a wrong count must fail that verification.
#
# The emitted WGSL is validated, not run: there is no GPU run of this experiment.
#
# Usage: bash experiments/complex-pairs/check.sh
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

# rustc and naga are required too; the self-test of the shared checker fails with exit code 127
# if either is missing.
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
# The download of the cache tool (leantar) has failed transiently in CI with a short non-archive
# response; a failed download leaves a broken archive that the next attempt would reuse. Retry
# up to three times, removing that archive before each retry.
mathlib_cache="${XDG_CACHE_HOME:-$HOME/.cache}/mathlib"
for attempt in 1 2 3; do
  if lake exe cache get; then break; fi
  if [ "$attempt" = 3 ]; then echo "lake exe cache get failed 3 times" >&2; exit 1; fi
  rm -f "$mathlib_cache"/leantar-*.tar.gz
  echo "lake exe cache get failed; retrying in $((attempt * 20))s" >&2
  sleep $((attempt * 20))
done

# The memory bounds of every Lean process: resident memory, in KiB (scripts/lean-mem.py, which
# stops the command as soon as one of its processes is over it). A Lean process that imports
# mathlib gets twice the bound of one without it, as under the former bounds of virtual memory.
# The bound of virtual memory only stops a runaway allocation between two readings.
rss_core_kib=3145728
rss_mathlib_kib=6291456
vm_kib=67108864
lean_mem="python3 -I $PWD/../../scripts/lean-mem.py"
step "the definitions, the controls and the generator (no mathlib), every process under $((rss_core_kib / 1048576)) GiB of resident memory"
$lean_mem "$rss_core_kib" --vm-kib "$vm_kib" -- lake build ComplexPairs.Defs ComplexPairs.Proof.Controls generate

step "lake build (checks the proofs), every process under $((rss_mathlib_kib / 1048576)) GiB of resident memory"
$lean_mem "$rss_mathlib_kib" --vm-kib "$vm_kib" -- lake build

step "no native_decide in the sources"
if grep -rn "native_decide" ComplexPairs ComplexPairs.lean Main.lean; then
  echo "native_decide is not allowed (the kernel must decide concrete statements)" >&2
  exit 1
fi

step "axioms of the theorems"
axioms=$($lean_mem "$rss_mathlib_kib" --vm-kib "$vm_kib" -- lake env lean Axioms.lean)
echo "$axioms"
# Lean's three standard axioms only: no proof here may trust Lean.ofReduceBool.
python3 -I ../../scripts/check-axioms.py check --count 112 <<<"$axioms"

step "code generation (rust, wesl, vectors, manifest)"
lake exe generate rust > out/complex_pairs.rs
lake exe generate wesl > out/complex_pairs.wesl
lake exe generate vectors > out/vectors.txt
lake exe generate manifest > out/manifest.json
for f in out/complex_pairs.rs out/complex_pairs.wesl out/vectors.txt out/manifest.json; do
  [ -s "$f" ] || { echo "generated file is empty: $f" >&2; exit 1; }
done
# Smith's division with the choice in the IR prints the comparison and the choice.
grep -qF '    if (ac) < (ad) { (((a) * (rd)) + (b)) / (td) } else { ((a) + ((b) * (rc))) / (tc) }' out/complex_pairs.rs \
  || { echo "out/complex_pairs.rs: complex_div_smith_re does not choose by (ac) < (ad)" >&2; exit 1; }
grep -qF '    let ac: f32 = select(c, (0.) - (c), (c) < (0.));' out/complex_pairs.wesl \
  || { echo "out/complex_pairs.wesl: |c| is not printed as a select" >&2; exit 1; }
# The operations are printed in the order of the formulas, without reassociation.
grep -qF '    ((a) * (c)) - ((b) * (d))' out/complex_pairs.rs || { echo "out/complex_pairs.rs: no a * c - b * d" >&2; exit 1; }
grep -qF '    return ((a) * (d)) + ((b) * (c));' out/complex_pairs.wesl || { echo "out/complex_pairs.wesl: no a * d + b * c" >&2; exit 1; }
grep -qF '    let t: f32 = (c) + ((d) * (r));' out/complex_pairs.wesl || { echo "out/complex_pairs.wesl: no t = c + d * r" >&2; exit 1; }
# The operands and results of the theorems wrong_sign_breaks, (1, 2) * (3, 4) = (-5, 10), and
# inverted_breaks, (1, 1) / (2^100, 2^-100) = (2^-100, 2^-100) by Smith's algorithm.
grep -qE '^1065353216 1073741824 1077936128 1082130432 [0-9]+ [0-9]+ 3231711232 1092616192 ' out/vectors.txt || { echo "out/vectors.txt: no (1, 2) * (3, 4) = (-5, 10)" >&2; exit 1; }
grep -qE '^1065353216 1065353216 1904214016 226492416 .* 226492416 226492416$' out/vectors.txt || { echo "out/vectors.txt: no (1, 1) / (2^100, 2^-100) = (2^-100, 2^-100)" >&2; exit 1; }

step "every theorem named by a proven claim is listed in Axioms.lean"
# The generator does not import the proofs (it would compile mathlib), so the names in the
# manifest are checked here: every ComplexPairs.<name> or Binary32Real.<name> in the evidence
# of a proven claim must have an axiom report.
python3 - out/manifest.json Axioms.lean <<'PY'
import json, re, sys
manifest, axioms = sys.argv[1:]
listed = set(re.findall(r"^#print axioms (\S+)$", open(axioms).read(), re.M))
missing, named = [], 0
for c in json.load(open(manifest))["claims"]:
    if c["status"] != "proven":
        continue
    for name in re.findall(r"((?:ComplexPairs|Binary32Real)\.[A-Za-z0-9_.]+?)(?=[,; )]|$)", c["evidence"]):
        named += 1
        if name not in listed:
            missing.append(name)
if missing or named == 0:
    sys.exit(f"theorems named by proven claims but not in Axioms.lean: {missing} (named: {named})")
print(f"theorems named by proven claims, all in Axioms.lean: {named}")
PY

step "the vectors against binary32 on Python's fractions, and the bounds on them (check_vectors.py)"
python3 check_vectors.py out/vectors.txt | tee out/check_vectors.log
python3 "$tc" grab "$rec" python.count out/check_vectors.log '^Lean vectors compared with the Python implementation: ([0-9]+), [0-9]+ mismatches$'
python3 "$tc" grab "$rec" python.mismatches out/check_vectors.log '^Lean vectors compared with the Python implementation: [0-9]+, ([0-9]+) mismatches$'
python3 "$tc" grab "$rec" python.add out/check_vectors.log '^add_error hypotheses: ([0-9]+) lines, [0-9]+ failures$'
python3 "$tc" grab "$rec" python.mulu out/check_vectors.log '^mul_error_underflow hypotheses: ([0-9]+) lines, [0-9]+ failures$'
python3 "$tc" grab "$rec" python.mul out/check_vectors.log '^mul_error hypotheses: ([0-9]+) lines, [0-9]+ failures$'
failures=0
for f in $(sed -n 's/^[a-z_]* hypotheses: [0-9]* lines, \([0-9]*\) failures$/\1/p' out/check_vectors.log); do
  failures=$((failures + f))
done
python3 "$tc" set "$rec" python.failures "$failures"

step "negative control: check_vectors.py rejects a product with the wrong sign, the inverted Smith branch, a sum one unit off and a textbook quotient without its overflow"
# One more line of the vectors: the line of the vectors with the operands A B C D, with the
# result word of index I (0 to 11) replaced by W. check_vectors.py must exit with 1 and report
# exactly one mismatch, at the number of the added line, in the result NAME.
planted=$(($(wc -l < out/vectors.txt) + 1))
controls=0
while read -r a b c d index word name; do
  python3 - out/vectors.txt out/vectors_control.txt "$a" "$b" "$c" "$d" "$index" "$word" <<'PY'
import sys
src, dst, a, b, c, d, index, word = sys.argv[1:]
lines = open(src).read().splitlines()
found = [l.split() for l in lines if l.split()[:4] == [a, b, c, d]]
if not found:
    sys.exit(f"no vector with the operands {a} {b} {c} {d}")
line = found[0]
if line[4 + int(index)] == word:
    sys.exit("the planted word is the word of the vector")
line[4 + int(index)] = word
open(dst, "w").write("\n".join(lines + [" ".join(line)]) + "\n")
PY
  set +e
  python3 check_vectors.py out/vectors_control.txt > out/check_vectors_control.log 2>&1
  rc=$?
  set -e
  if [ "$rc" -ne 1 ] || ! grep -qE '^Lean vectors compared with the Python implementation: [0-9]+, 1 mismatches$' out/check_vectors_control.log \
    || ! grep -qF "line $planted: $name of (" out/check_vectors_control.log; then
    cat out/check_vectors_control.log >&2
    echo "check_vectors.py did not report exactly one mismatch, in $name at line $planted (exit code $rc)" >&2
    exit 1
  fi
  echo "check_vectors.py: one mismatch in $name at line $planted (exit code 1), as expected"
  controls=$((controls + 1))
done <<'LINES'
1065353216 1073741824 1077936128 1082130432 2 1093664768 mul.re
1065353216 1065353216 1904214016 226492416 10 2143289344 div_smith.re
1051372203 3225419776 1084227584 1073741824 1 3212836865 add.im
1652555776 1652555776 1652555776 1652555776 4 1065353216 div_naive.re
LINES
[ "$controls" -eq 4 ] || { echo "expected 4 controls of the vectors, ran $controls" >&2; exit 1; }
python3 "$tc" set "$rec" python.controls "$controls"

step "Smith's division with the choice in the IR (divSmithSel) against divSmith32 on the vector inputs"
lake exe generate smith-sel | tee out/smith_sel.log
grep -qE '^divSmithSel differs from divSmith32 on 0 of [0-9]+ vector inputs$' out/smith_sel.log \
  || { echo "divSmithSel differs from divSmith32" >&2; exit 1; }
python3 "$tc" grab "$rec" smith.count out/smith_sel.log ' on 0 of ([0-9]+) vector inputs$'
python3 "$tc" grab "$rec" smith.differs out/smith_sel.log ' differs from divSmith32 on ([0-9]+) of '

step "static cost: the committed cost.json equals the generator's (scripts/cost-check.py)"
lake exe generate cost > out/cost.json
python3 ../../scripts/cost-check.py cost.json out/cost.json out/manifest.json

step "rustc compiles the emitted Rust (printed from the Rust AST; shared checker, full library build)"
bash "$checker" rust out out/complex_pairs.rs
python3 "$tc" set "$rec" rustc "$(rustc --version | cut -d' ' -f2)"
python3 "$tc" set "$rec" host "$(uname -m) $(uname -s)"

step "naga validates the emitted WESL as WGSL (printed from the WGSL AST; shared checker)"
bash "$checker" wgsl out/complex_pairs.wesl
python3 "$tc" set "$rec" naga-cli "$(naga --version)"

step "generate check: the proven claims are met; what is not covered is not"
lake exe generate check algebraic_interpretation=proven,division_exact_scalars=proven,add_error_bound=proven,mul_error_bound=proven,mul_re_not_relative=proven,field_laws_fail=proven,division_binary32_controls=proven,abs_le_compares_magnitudes=proven,layouts_agree=proven,smith_select_equals_model=proven,model_mutations_fail=proven,rust_ast_denotes_program=proven,wgsl_ast_denotes_program=proven,lowering_keeps_exact_meaning_rust=proven,lowering_keeps_exact_meaning_wesl=proven,lowering_keeps_error_bounds_rust=proven,lowering_keeps_error_bounds_wesl=proven
set +e
lake exe generate check add_error_bound=proven,not_covered=proven > out/check_unmet.log 2>&1
rc=$?
set -e
cat out/check_unmet.log
if [ "$rc" -ne 1 ] || ! grep -qF 'not_covered: required proven, actual unknown' out/check_unmet.log \
  || [ "$(grep -c '^  [a-z_0-9]*: required' out/check_unmet.log || true)" -ne 1 ]; then
  echo "generate check did not report exactly not_covered as unmet with exit code 1 (exit code $rc)" >&2
  exit 1
fi
echo "generate check: not_covered unmet (exit code 1), as expected"

step "the emitted Rust against the vectors, Smith's division composed from its branches, and the inverted branch"
rustc --edition=2021 -Dwarnings -O vectors_cpu.rs --extern complex_pairs=out/libcomplex_pairs.rlib -o out/vectors_cpu
./out/vectors_cpu out/vectors.txt | tee out/vectors_cpu.log
python3 "$tc" grab "$rec" cpu.lines out/vectors_cpu.log '^vectors: ([0-9]+) lines, [0-9]+ mismatched words$'
python3 "$tc" grab "$rec" cpu.mismatched out/vectors_cpu.log '^vectors: [0-9]+ lines, ([0-9]+) mismatched words$'
python3 "$tc" grab "$rec" cpu.inverted out/vectors_cpu.log '^control inverted branch: differs from the vectors on ([0-9]+) lines$'
python3 "$tc" grab-all "$rec" cpu.agree. out/vectors_cpu.log \
  '^(?P<key>reference vector words|composition words): (?P<compared>[0-9]+) results compared, (?P<nan>[0-9]+) both NaN \((?P<nan_differ>[0-9]+) of them with different bits\), (?P<mismatched>[0-9]+) mismatched$'

step "the equality of scripts/f32_results.rs: a NaN for a NaN passes, a NaN against a value fails both ways"
# The comparison identifies NaNs and nothing else. Three copies of the vectors, each with one
# result word of the model changed: a NaN to another NaN (sign and payload changed), which must
# still match, with as many NaN words as before; a NaN to +0, and a +0 to a NaN, which must each
# give exactly one mismatched word of the twelve functions and make vectors_cpu fail. A lowering
# that turned a NaN into a value or a value into a NaN would give the same pairs with the
# operands exchanged, and the equality is symmetric.
nan_field=$(awk '{ for (i = 5; i <= 16; i++) if ($i == 2143289344) { print NR, i; exit } }' out/vectors.txt)
zero_field=$(awk '{ for (i = 5; i <= 16; i++) if ($i == "0") { print NR, i; exit } }' out/vectors.txt)
[ -n "$nan_field" ] && [ -n "$zero_field" ] || { echo "no vector word that is the model's NaN or +0" >&2; exit 1; }
base_nan=$(sed -nE 's/^reference vector words: [0-9]+ results compared, ([0-9]+) both NaN.*/\1/p' out/vectors_cpu.log)
nan_control() {
  local name="$1" at="$2" value="$3" want_rc="$4" want="$5" rc
  # shellcheck disable=SC2086
  set -- $at
  awk -v l="$1" -v f="$2" -v v="$value" 'NR == l { $f = v } { print }' out/vectors.txt > "out/vectors_$name.txt"
  set +e
  ./out/vectors_cpu "out/vectors_$name.txt" > "out/vectors_cpu_$name.log" 2>&1
  rc=$?
  set -e
  grep '^reference vector words: ' "out/vectors_cpu_$name.log"
  if [ "$rc" -ne "$want_rc" ]; then
    echo "vectors_cpu on $name: exit code $rc, expected $want_rc" >&2
    exit 1
  fi
  grep -qE "^reference vector words: [0-9]+ results compared, $want mismatched\$" "out/vectors_cpu_$name.log" \
    || { echo "$name: expected '$want mismatched' in out/vectors_cpu_$name.log" >&2; exit 1; }
}
nan_control other_nan "$nan_field" 4290772993 0 "$base_nan both NaN \\([0-9]+ of them with different bits\\), 0"
nan_control nan_to_value "$nan_field" 0 1 "$((base_nan - 1)) both NaN \\([0-9]+ of them with different bits\\), 1"
nan_control value_to_nan "$zero_field" 2143289344 1 "$base_nan both NaN \\([0-9]+ of them with different bits\\), 1"
echo "a NaN of other bits matches; a NaN word changed to +0 and a +0 word changed to a NaN each mismatch"

step "negative control: twelve mutated copies of the emitted Rust, each of one function, fail vectors_cpu.rs on the vectors of that function only"
# mutate NAME FN FROM TO: a copy of the emitted Rust with the fixed text FROM, which must occur
# exactly once in the body of the function FN (from `pub fn FN(` to the closing brace of the
# item), replaced by TO; it must compile and make vectors_cpu exit with 1, with mismatches on
# the vectors of FN and none on the vectors of the other functions. (A mutant of a branch of
# Smith's algorithm also changes the composition, which is not one of the twelve functions.)
mutants=0
mutate() {
  local name="$1" fn="$2" dir="out/mutants/$1" code
  mkdir -p "$dir"
  python3 - "$fn" "$3" "$4" out/complex_pairs.rs "$dir/complex_pairs.rs" <<'PY'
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
  rustc --edition=2021 --crate-type lib -Dwarnings --crate-name complex_pairs "$dir/complex_pairs.rs" -o "$dir/libcomplex_pairs.rlib"
  rustc --edition=2021 -Dwarnings -O vectors_cpu.rs --extern complex_pairs="$dir/libcomplex_pairs.rlib" -o "$dir/vectors_cpu"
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
# The sum: a difference in each component.
mutate add-re-sub complex_add_re '(a) + (c)' '(a) - (c)'
mutate add-im-sub complex_add_im '(b) + (d)' '(b) - (d)'
# The product: the sign of b * d (the theorem wrong_sign_breaks); the sign of b * c.
mutate mul-re-sign complex_mul_re '((a) * (c)) - ((b) * (d))' '((a) * (c)) + ((b) * (d))'
mutate mul-im-sign complex_mul_im '((a) * (d)) + ((b) * (c))' '((a) * (d)) - ((b) * (c))'
# The textbook division: the denominator c * c - d * d; the numerator negated.
mutate naive-re-den complex_div_naive_re '((c) * (c)) + ((d) * (d))' '((c) * (c)) - ((d) * (d))'
mutate naive-im-order complex_div_naive_im '((b) * (c)) - ((a) * (d))' '((a) * (d)) - ((b) * (c))'
# Smith's branches: the ratio inverted; a sign; the wrong term of t; the numerator negated.
mutate smith-c-re-ratio complex_div_smith_c_re 'let r: f32 = (d) / (c);' 'let r: f32 = (c) / (d);'
mutate smith-c-im-sign complex_div_smith_c_im '((b) - ((a) * (r)))' '((b) + ((a) * (r)))'
mutate smith-d-re-t complex_div_smith_d_re 'let t: f32 = ((c) * (r)) + (d);' 'let t: f32 = ((c) * (r)) + (c);'
mutate smith-d-im-order complex_div_smith_d_im '(((b) * (r)) - (a))' '((a) - ((b) * (r)))'
# Smith's division with the choice in the IR: the operands of the comparison exchanged; |d|
# replaced by d.
mutate smith-re-branch complex_div_smith_re 'if (ac) < (ad)' 'if (ad) < (ac)'
mutate smith-im-abs complex_div_smith_im 'let ad: f32 = if (d) < (0.) { (0.) - (d) } else { d };' 'let ad: f32 = d;'
[ "$mutants" -eq 12 ] || { echo "expected 12 mutants, ran $mutants" >&2; exit 1; }
python3 "$tc" set "$rec" mutants.count "$mutants"

step "tested claims: the manifest states what the checks above observed"
python3 "$tc" verify "$rec" tested-claims.txt out/manifest.json
# Teeth: the manifest with a wrong count of the lines of the vectors must fail.
n=$(sed -n 's/^vectors: \([0-9]*\) lines.*/\1/p' out/vectors_cpu.log)
python3 "$tc" teeth "$rec" tested-claims.txt out/manifest.json cpu_matches_reference \
  "on the $n lines of \`generate vectors\`" "on the $((n + 1)) lines of \`generate vectors\`"

current=""
echo "All complex-pairs checks passed."
