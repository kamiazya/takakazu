#!/usr/bin/env bash
# Run the checks of the realization-relations experiment.
# Exit code 0 means every check passed. On the first failure, print which check failed
# and exit with a nonzero code.
#
# This experiment emits no Rust and no WESL, so no step compiles or validates target code.
#
# Steps: evident-std and the shared evidentc library each on its own; the proofs, the concrete
# instances and the negative controls, which are theorems decided by the kernel, and the
# generator (Lean core, evidentc, experiments/overflow-policy and experiments/conversions, no
# mathlib, every Lean process under a bound of 3 GiB of resident memory); no mathlib import and
# no native_decide; axioms of the theorems (none may trust Lean.ofReduceBool), and every
# theorem that a proven claim of the manifest names must be among them; the examples and the
# manifest, with the lines of the double rounding counterexample; the examples against Python
# (check_examples.py), and three examples with a wrong value, which must each fail it with
# exactly one mismatch, at the added line; the search of the proven claims for the name of a
# tool (check_tool_names.py), and a manifest with such a name added to a proven claim, which
# must be reported; the
# requirement checker (the proven claims met; the end-to-end claim, which is assumed, unmet).
# Last, tested claims: the manifest must state what these checks observe
# (out/tested-claims.json), by scripts/tested-claims.py verify with the rules in
# tested-claims.txt; a copy with a wrong count must fail that verification.
#
# Usage: bash experiments/realization-relations/check.sh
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

for tool in lake python3; do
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

step "lake build (checks the proofs, the concrete instances and the negative controls), every process under $((rss_kib / 1048576)) GiB of resident memory"
$lean_mem "$rss_kib" --vm-kib "$vm_kib" -- lake build

step "no mathlib import and no native_decide in the sources"
if grep -rn '^import Mathlib' RealizationRelations RealizationRelations.lean Main.lean; then
  echo "mathlib is not allowed in this package" >&2
  exit 1
fi
if grep -rn "native_decide" RealizationRelations RealizationRelations.lean Main.lean; then
  echo "native_decide is not allowed (the kernel must decide concrete statements)" >&2
  exit 1
fi

step "axioms of the theorems"
axioms=$($lean_mem "$rss_kib" --vm-kib "$vm_kib" -- lake env lean Axioms.lean)
echo "$axioms"
# No proof here may trust the compiler (Lean.ofReduceBool).
python3 -I ../../scripts/check-axioms.py check --count 78 <<<"$axioms"

step "examples and manifest"
lake exe generate examples > out/examples.txt
lake exe generate manifest > out/manifest.json
for f in out/examples.txt out/manifest.json; do
  [ -s "$f" ] || { echo "generated file is empty: $f" >&2; exit 1; }
done
# The lines of the theorem double_rounding: 5 to a multiple of 4, then of 8, and directly.
for line in 'rne 2 5 = 4' 'rne_rne 2 3 5 = 0' 'rne 3 5 = 8'; do
  grep -qxF "$line" out/examples.txt || { echo "out/examples.txt: no line: $line" >&2; exit 1; }
done

step "every theorem named by a proven claim is listed in Axioms.lean"
python3 - out/manifest.json Axioms.lean <<'PY'
import json, re, sys
manifest, axioms = sys.argv[1:]
listed = set(re.findall(r"^#print axioms (\S+)$", open(axioms, encoding="utf-8").read(), re.M))
missing, named = [], 0
for c in json.load(open(manifest, encoding="utf-8"))["claims"]:
    if c["status"] != "proven":
        continue
    for name in re.findall(
        r"((?:RealizationRelations|Conversions|OverflowPolicy|Evident|EvidentStd|Evidentc)\.[A-Za-z0-9_.'?₁₂]+?)(?=[,; )]|$)",
        c["evidence"],
    ):
        named += 1
        if name not in listed:
            missing.append(name)
if missing or named == 0:
    sys.exit(f"theorems named by proven claims but not in Axioms.lean: {missing} (named: {named})")
print(f"theorems named by proven claims, all in Axioms.lean: {named}")
PY

step "the examples against Python's round on fractions (check_examples.py)"
python3 check_examples.py out/examples.txt | tee out/check_examples.log
python3 "$tc" grab "$rec" python.count out/check_examples.log '^Lean examples compared with Python: ([0-9]+), [0-9]+ mismatches$'
python3 "$tc" grab "$rec" python.mismatches out/check_examples.log '^Lean examples compared with Python: [0-9]+, ([0-9]+) mismatches$'

step "negative control: check_examples.py rejects a double rounding with the value of the direct one, a tie rounded away from zero and a truncation that rounds up"
# One more line of the examples, each with a wrong value: the double rounding of 5 given as
# the direct rounding 8 (it is 0); the tie 4 between 0 and 8 rounded to 8 (it is 0, the even
# multiple); and 7 truncated to a multiple of 4 given as 8 (it is 4). check_examples.py must
# exit with 1 and report exactly one mismatch, at the number of the added line.
planted=$(($(wc -l < out/examples.txt) + 1))
controls=0
while IFS= read -r line; do
  { cat out/examples.txt; echo "$line"; } > out/examples_control.txt
  set +e
  python3 check_examples.py out/examples_control.txt > out/check_examples_control.log 2>&1
  rc=$?
  set -e
  if [ "$rc" -ne 1 ] || ! grep -qE '^Lean examples compared with Python: [0-9]+, 1 mismatches$' out/check_examples_control.log \
    || ! grep -q "^line $planted: " out/check_examples_control.log; then
    cat out/check_examples_control.log >&2
    echo "check_examples.py did not report exactly one mismatch, at line $planted (exit code $rc): $line" >&2
    exit 1
  fi
  echo "check_examples.py: one mismatch at line $planted (exit code 1), as expected: $line"
  controls=$((controls + 1))
done <<'LINES'
rne_rne 2 3 5 = 8
rne 3 4 = 8
trunc 2 7 = 8
LINES
[ "$controls" -eq 3 ] || { echo "expected 3 controls of the examples, ran $controls" >&2; exit 1; }

step "no claim of status proven names a tool; a proven claim changed to name one is reported"
python3 check_tool_names.py out/manifest.json | tee out/scan.log
python3 "$tc" grab "$rec" scan.proven out/scan.log '^proven claims: ([0-9]+), naming a tool: 0$'
# The control: the scope of the third link with the name of a compiler added.
python3 check_tool_names.py --control out/manifest.json link_ir_to_target_ast out/manifest_control.json
set +e
python3 check_tool_names.py out/manifest_control.json > out/scan_control.log 2>&1
rc=$?
set -e
cat out/scan_control.log
if [ "$rc" -ne 1 ] || ! grep -qx 'names a tool: link_ir_to_target_ast' out/scan_control.log \
  || [ "$(grep -c '^names a tool: ' out/scan_control.log)" -ne 1 ]; then
  echo "the search did not report exactly link_ir_to_target_ast in the changed manifest (exit code $rc)" >&2
  exit 1
fi
echo "the search reports the changed claim (exit code 1), as expected"

step "generate check: the proven claims are met; the end-to-end claim, which is assumed, is not"
lake exe generate check one_machine_type_several_domains=proven,relation_not_function=proven,one_domain_two_representations=proven,wrong_readings_rejected=proven,exact_realizations_compose=proven,validity_condition_needed=proven,rounded_obligations_compose=proven,double_rounding=proven,checked_obligations_compose=proven,status_of_a_chain=proven,link_domain_to_representation=proven,link_representation_to_ir=proven,link_ir_to_target_ast=proven
set +e
lake exe generate check link_ir_to_target_ast=proven,target_execution_realizes_domain=proven,link_target_ast_to_tool=tested > out/check_unmet.log 2>&1
rc=$?
set -e
cat out/check_unmet.log
if [ "$rc" -ne 1 ] || ! grep -qF 'target_execution_realizes_domain: required proven, actual assumed' out/check_unmet.log \
  || ! grep -qF 'link_target_ast_to_tool: required tested, actual assumed' out/check_unmet.log \
  || [ "$(grep -c '^  [a-z_0-9]*: required' out/check_unmet.log || true)" -ne 2 ]; then
  echo "generate check did not report exactly the end-to-end claim and the fourth link as unmet with exit code 1 (exit code $rc)" >&2
  exit 1
fi
echo "generate check: the end-to-end claim and the fourth link unmet (exit code 1), as expected"

step "tested claims: the manifest states what the checks above observed"
python3 "$tc" verify "$rec" tested-claims.txt out/manifest.json
# Teeth: the manifest with a wrong count of the example lines must fail.
n=$(sed -n 's/^Lean examples compared with Python: \([0-9]*\), .*/\1/p' out/check_examples.log)
python3 "$tc" teeth "$rec" tested-claims.txt out/manifest.json rounding_models_match_python \
  "on $n example lines" "on $((n + 1)) example lines"

current=""
echo "All realization-relations checks passed."
