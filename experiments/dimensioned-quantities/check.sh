#!/usr/bin/env bash
# Run the checks of the dimensioned-quantities experiment.
# Exit code 0 means every check passed. On the first failure, print which check failed
# and exit with a nonzero code.
#
# Steps: the self-test of the shared checker of emitted code (scripts/check-generated.sh);
# evident-std and the shared evidentc library each on its own; the proofs, the negative controls
# decided by the kernel (Dimensioned.Instance, Dimensioned.Gauge) and the generator (Lean core,
# evidentc and FixedPoint.Round of experiments/fixed-point, no mathlib; every Lean process under
# a bound of 3 GiB of resident memory); no native_decide and no sorry; axioms of the theorems
# (none may trust Lean.ofReduceBool), and every theorem that a proven claim of the manifest names
# must be among them; the negative controls of the types (negative/AddDimensions.lean and
# negative/AddPoints.lean must each fail to elaborate with exactly one error, a missing HAdd, at
# the line after a sum or a difference that elaborates); code generation (rust, wesl, vectors,
# manifest); the generator refuses each rejected model, for both targets, with the checker's
# reason; the units in the manifest and in the comments of the emitted files, and none in the
# emitted functions; the static cost of the emitted functions against the committed cost.json
# (scripts/cost-check.py); rustc on the emitted Rust and naga on the emitted WESL (through the
# shared checker); the requirement checker (the proven claims met; f32_numeric_error, which is
# not proven, unmet); the emitted Rust against the vectors (vectors_cpu.rs, under bit equality
# up to NaN, scripts/f32_results.rs, with the counts of NaN results, and a copy of the vectors
# with one expected result changed to a NaN, which must fail); and three mutated
# copies of the emitted Rust, which must each make vectors_cpu.rs fail.
# Last, tested claims: the manifest must state what these checks observe (tool versions,
# counts; out/tested-claims.json), by scripts/tested-claims.py verify with the rules in
# tested-claims.txt; a copy with a wrong count must fail that verification.
#
# The emitted WGSL is validated, not run: there is no GPU run of this experiment.
#
# Usage: bash experiments/dimensioned-quantities/check.sh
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

step "lake build (checks the proofs and the negative controls), every process under $((rss_kib / 1048576)) GiB of resident memory"
$lean_mem "$rss_kib" --vm-kib "$vm_kib" -- lake build

step "no native_decide and no sorry in the sources"
if grep -rnw -e "native_decide" -e "sorry" Dimensioned Dimensioned.lean Main.lean negative; then
  echo "native_decide and sorry are not allowed (the kernel must decide concrete statements)" >&2
  exit 1
fi

step "axioms of the theorems"
axioms=$($lean_mem "$rss_kib" --vm-kib "$vm_kib" -- lake env lean Axioms.lean)
echo "$axioms"
# Lean's three standard axioms only: no proof here may trust Lean.ofReduceBool.
python3 -I ../../scripts/check-axioms.py check --count 93 <<<"$axioms"

step "negative controls of the types: a length plus a time, and a point plus a point, do not elaborate"
python3 "$tc" set "$rec" lean "$($lean_mem "$rss_kib" --vm-kib "$vm_kib" -- lake env lean --version | sed -n 's/^Lean (version \([0-9.]*\),.*/\1/p')"
# reject KEY FILE LINE TYPES: FILE must fail to elaborate with exactly one error, at LINE (the
# last declaration; the one before it, a sum or a difference that is well typed, elaborates), a
# failure to synthesize HAdd for TYPES.
reject() {
  local key="$1" file="$2" line="$3" types="$4" log="out/negative-$1.log" code
  set +e
  $lean_mem "$rss_kib" --vm-kib "$vm_kib" -- lake env lean "$file" > "$log" 2>&1
  code=$?
  set -e
  cat "$log"
  if [ "$code" -ne 1 ] || [ "$(grep -cE 'error(\([^)]*\))?:' "$log")" -ne 1 ] \
    || ! grep -qE "^$file:$line:[0-9]*: error(\(lean\.synthInstanceFailed\))?: failed to synthesize( instance of type class)?\$" "$log" \
    || ! grep -qF "HAdd $types" "$log"; then
    echo "$file: expected exit code 1 and exactly one error, a missing HAdd $types at line $line (exit code $code)" >&2
    exit 1
  fi
  python3 "$tc" set "$rec" "negative.$key.errors" "$(grep -cE 'error(\([^)]*\))?:' "$log")"
  echo "$file: rejected at line $line, as expected"
}
reject dimensions negative/AddDimensions.lean 12 '(Quantity Dim.L) (Quantity Dim.T)'
reject points negative/AddPoints.lean 13 '(Point Dim.Θ) (Point Dim.Θ)'

step "code generation (rust, wesl, vectors, manifest)"
lake exe generate rust > out/dimensioned_quantities.rs
lake exe generate wesl > out/dimensioned_quantities.wesl
lake exe generate vectors > out/vectors.txt
lake exe generate manifest > out/manifest.json
for f in out/dimensioned_quantities.rs out/dimensioned_quantities.wesl out/vectors.txt out/manifest.json; do
  [ -s "$f" ] || { echo "generated file is empty: $f" >&2; exit 1; }
done
# The conversion is the arithmetic that the checked factor prescribes.
grep -qF 'let lambda_um: f32 = (wavelength_nm) / (1000.);' out/dimensioned_quantities.rs || { echo "out/dimensioned_quantities.rs: no conversion by 1 / 1000" >&2; exit 1; }
grep -qF 'let lambda_um: f32 = (wavelength_nm) / (1000.);' out/dimensioned_quantities.wesl || { echo "out/dimensioned_quantities.wesl: no conversion by 1 / 1000" >&2; exit 1; }

step "the generator refuses each rejected model, for both targets, with the checker's reason"
# refuse MODEL REASON: `generate rust MODEL` and `generate wesl MODEL` must exit with code 1,
# write nothing to standard output and report REASON.
rejected=0
refuse() {
  local model="$1" reason="$2" target code
  for target in rust wesl; do
    set +e
    lake exe generate "$target" "$model" > "out/refused-$model.$target" 2> "out/refused-$model.$target.log"
    code=$?
    set -e
    if [ "$code" -ne 1 ] || [ -s "out/refused-$model.$target" ] \
      || ! grep -qF "$model: rejected by the unit checker: $reason" "out/refused-$model.$target.log"; then
      cat "out/refused-$model.$target.log" >&2
      echo "generate $target $model: expected exit code 1, no output and the reason: $reason (exit code $code)" >&2
      exit 1
    fi
  done
  rejected=$((rejected + 1))
  echo "$model: $(cat "out/refused-$model.rust.log")"
}
refuse missing-conversion 'unit mismatch'
refuse wrong-factor 'wrong factor'
refuse add-um-nm 'unit mismatch'
refuse conv-across-dims 'dimension mismatch: found {"time": 1}, expected {"length": 1}'
refuse add-length-time 'dimension mismatch: found {"length": 1}, expected {"time": 1}'
[ "$rejected" -eq 5 ] || { echo "expected 5 rejected models, ran $rejected" >&2; exit 1; }
python3 "$tc" set "$rec" rejected.count "$rejected"
# The accepted model, named, gives the same code as the default.
lake exe generate rust rayleigh | cmp - out/dimensioned_quantities.rs
lake exe generate wesl rayleigh | cmp - out/dimensioned_quantities.wesl

step "the units are in the manifest and in the comments of the emitted files, and not in the emitted functions"
python3 - out/manifest.json out/dimensioned_quantities.rs out/dimensioned_quantities.wesl <<'PY'
import json, re, sys
manifest, rust, wesl = sys.argv[1:]
units = json.load(open(manifest))["units"]
want = {
    "params": [{"name": "wavelength_nm", "unit": "nm", "dimension": {"length": 1}, "scale": "10^-9"}],
    "decls": [{"name": "lambda_um", "unit": "um", "dimension": {"length": 1}, "scale": "10^-6"}],
    "result": {"unit": "1/km", "dimension": {"length": -1}, "scale": "10^-3"},
}
got = {k: units.get(k) for k in want}
if got != want:
    sys.exit(f"the member units of the manifest is {got}, expected {want}")
lines = [
    'parameter wavelength_nm: nm (dimension {"length": 1}, scale 10^-9)',
    'declaration lambda_um: um (dimension {"length": 1}, scale 10^-6)',
    'result: 1/km (dimension {"length": -1}, scale 10^-3)',
]
for path, lead in ((rust, "//!"), (wesl, "//")):
    text = open(path).read().splitlines()
    comments = [l for l in text if l.startswith("//")]
    code = [l for l in text if l.strip() and not l.startswith("//")]
    for l in lines:
        if f"{lead}   {l}" not in comments:
            sys.exit(f"{path}: no comment line: {l}")
    # Outside the comments: no dimension, no scale, and no unit name other than the suffixes of
    # the two identifiers.
    body = "\n".join(code).replace("wavelength_nm", "").replace("lambda_um", "")
    found = re.findall(r"dimension|scale|10\^|\b(?:nm|um|km)\b|_(?:nm|um|km)\b", body)
    if found or len(code) != 5:
        sys.exit(f"{path}: units outside the comments, or an unexpected body: {found}, {len(code)} lines")
print("units: 1 parameter, 1 declaration and the result in the manifest and in both files; none in the functions")
PY

step "every theorem named by a proven claim is listed in Axioms.lean"
python3 - out/manifest.json Axioms.lean <<'PY'
import json, re, sys
manifest, axioms = sys.argv[1:]
listed = set(re.findall(r"^#print axioms (\S+)$", open(axioms).read(), re.M))
missing, named = [], 0
for c in json.load(open(manifest))["claims"]:
    if c["status"] != "proven":
        continue
    for name in re.findall(r"((?:Dimensioned|FixedPoint|Evidentc)\.[A-Za-z0-9_.?]+?)(?=[,; )]|$)", c["evidence"]):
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
bash "$checker" rust out out/dimensioned_quantities.rs
python3 "$tc" set "$rec" rustc "$(rustc --version | cut -d' ' -f2)"
python3 "$tc" set "$rec" host "$(uname -m) $(uname -s)"

step "naga validates the emitted WESL as WGSL (printed from the WGSL AST; shared checker)"
bash "$checker" wgsl out/dimensioned_quantities.wesl
python3 "$tc" set "$rec" naga-cli "$(naga --version)"

step "generate check: the proven claims are met; f32_numeric_error, which is not proven, is not"
lake exe generate check dimension_group=proven,exact_rational_scalar=proven,quantity_operations=proven,scale_conversion_exact=proven,rounded_conversion_error=proven,word_conversion_scope=proven,checker_rejects_mismatch=proven,denotation_independent_of_base_units=proven,erasure_sound_rust=proven,erasure_sound_wesl=proven,candidate_rayleigh_rust=proven,candidate_rayleigh_wesl=proven,negative_controls=proven,affine_units=proven
set +e
lake exe generate check erasure_sound_rust=proven,erasure_sound_wesl=proven,f32_numeric_error=proven > out/check_unmet.log 2>&1
rc=$?
set -e
cat out/check_unmet.log
if [ "$rc" -ne 1 ] || ! grep -qF 'f32_numeric_error: required proven, actual unknown' out/check_unmet.log \
  || [ "$(grep -c '^  [a-z_0-9]*: required' out/check_unmet.log || true)" -ne 1 ]; then
  echo "generate check did not report exactly f32_numeric_error as unmet with exit code 1 (exit code $rc)" >&2
  exit 1
fi
echo "generate check: f32_numeric_error unmet (exit code 1), as expected"

step "the emitted Rust against the vectors"
rustc --edition=2021 -Dwarnings -O vectors_cpu.rs --extern dimensioned_quantities=out/libdimensioned_quantities.rlib -o out/vectors_cpu
./out/vectors_cpu out/vectors.txt | tee out/vectors_cpu.log
python3 "$tc" grab "$rec" vectors.count out/vectors_cpu.log '^vectors: ([0-9]+) input vectors'
python3 "$tc" grab "$rec" vectors.mismatches out/vectors_cpu.log '^vectors: [0-9]+ input vectors, ([0-9]+) mismatches$'
python3 "$tc" grab-all "$rec" vectors.agree. out/vectors_cpu.log \
  '^(?P<key>binary32 vectors): (?P<compared>[0-9]+) results compared, (?P<nan>[0-9]+) both NaN \((?P<nan_differ>[0-9]+) of them with different bits\), (?P<mismatched>[0-9]+) mismatched$'

step "the equality of scripts/f32_results.rs: a value against a NaN fails"
# The comparison identifies NaNs and nothing else. A copy of the vectors with the expected
# result of the first line changed to the quiet NaN must fail with exactly one mismatch; a
# lowering that turned a value into a NaN gives the same pair with the operands exchanged, and
# the equality is symmetric. No expected result is a NaN (checked here), so the converse
# controls (a NaN for another NaN passes, a NaN changed to a value fails) cannot be made from
# these vectors; vectors_cpu.rs runs the self-test of scripts/f32_results.rs, which checks both
# on boundary patterns, before it compares anything.
grep -q '^binary32 vectors: [0-9]* results compared, 0 both NaN' out/vectors_cpu.log \
  || { echo "an expected result is a NaN: add the controls for it" >&2; exit 1; }
awk 'NR == 1 { $2 = 2143289344 } { print }' out/vectors.txt > out/vectors_value_to_nan.txt
cmp -s out/vectors.txt out/vectors_value_to_nan.txt && { echo "the control changed nothing" >&2; exit 1; }
set +e
./out/vectors_cpu out/vectors_value_to_nan.txt > out/vectors_cpu_value_to_nan.log 2>&1
rc=$?
set -e
grep '^binary32 vectors: ' out/vectors_cpu_value_to_nan.log
[ "$rc" -eq 1 ] || { echo "vectors_cpu on value_to_nan: exit code $rc, expected 1" >&2; exit 1; }
grep -qE '^binary32 vectors: [0-9]+ results compared, 0 both NaN \(0 of them with different bits\), 1 mismatched$' \
  out/vectors_cpu_value_to_nan.log \
  || { echo "value_to_nan: expected exactly one mismatch and no NaN pair" >&2; exit 1; }
echo "a value changed to a NaN fails with one mismatch"

step "negative control: three mutated copies of the emitted Rust each fail vectors_cpu.rs"
# mutate NAME FROM TO: a copy of the emitted Rust with the fixed text FROM, which must occur
# exactly once, replaced by TO, which must compile and make vectors_cpu exit with 1 with
# mismatches.
mutants=0
mutate() {
  local name="$1" dir="out/mutants/$1" code
  mkdir -p "$dir"
  python3 - "$2" "$3" out/dimensioned_quantities.rs "$dir/dimensioned_quantities.rs" <<'PY'
import sys
old, new, src, dst = sys.argv[1:]
text = open(src).read()
if text.count(old) != 1:
    sys.exit(f"the text to mutate does not occur exactly once: {old}")
open(dst, "w").write(text.replace(old, new))
PY
  rustc --edition=2021 --crate-type lib -Dwarnings --crate-name dimensioned_quantities "$dir/dimensioned_quantities.rs" -o "$dir/libdimensioned_quantities.rlib"
  rustc --edition=2021 -Dwarnings -O vectors_cpu.rs --extern dimensioned_quantities="$dir/libdimensioned_quantities.rlib" -o "$dir/vectors_cpu"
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
# The unit mistakes that the checker rejects in a model, made in the code instead.
mutate factor '(wavelength_nm) / (1000.)' '(wavelength_nm) / (100.)'
mutate direction '(wavelength_nm) / (1000.)' '(wavelength_nm) * (1000.)'
mutate constant '(0.00124062)' '(0.00124063)'
[ "$mutants" -eq 3 ] || { echo "expected 3 mutants, ran $mutants" >&2; exit 1; }
python3 "$tc" set "$rec" mutants.count "$mutants"

step "tested claims: the manifest states what the checks above observed"
python3 "$tc" verify "$rec" tested-claims.txt out/manifest.json
# Teeth: the manifest with a wrong count of the vectors must fail.
n=$(sed -n 's/^vectors: \([0-9]*\) input vectors.*/\1/p' out/vectors_cpu.log)
python3 "$tc" teeth "$rec" tested-claims.txt out/manifest.json cpu_matches_vectors \
  "on the $n input vectors" "on the $((n + 1)) input vectors"
# and with a wrong count of the results compared under bit equality up to NaN.
m=$(sed -n 's/^binary32 vectors: \([0-9]*\) results compared.*/\1/p' out/vectors_cpu.log)
python3 "$tc" teeth "$rec" tested-claims.txt out/manifest.json cpu_matches_vectors \
  "of the $m results compared" "of the $((m + 1)) results compared"

current=""
echo "All dimensioned-quantities checks passed."
