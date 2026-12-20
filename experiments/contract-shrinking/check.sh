#!/usr/bin/env bash
# Run the checks of the contract-shrinking experiment.
# Exit code 0 means every check passed. On the first failure, print which check failed
# and exit with a nonzero code.
#
# Steps: the self-test of the shared checker of emitted code (scripts/check-generated.sh);
# evident-std and the shared evidentc library each on its own; the dependency boundary of the
# core (ContractShrinking/Shrink.lean and Runs.lean import nothing outside Lean core and each
# other; sample imports of the shared library and of the instance must be refused); the
# proofs, the fixed examples and the negative controls (decided by the kernel) and the
# generator (Lean core, evidentc, experiments/bounded-u32 and experiments/contract-vacuity, no
# mathlib, every Lean process under a bound of 3 GiB of resident memory); no native_decide;
# axioms of the theorems (none may trust Lean.ofReduceBool), and every theorem that a proven
# claim of the manifest names must be among them; code generation (rust, vectors, manifest);
# the claim records of the manifest against the committed claims.pin (scripts/claims-pin.py; a
# copy without a refuted claim must fail);
# the vectors against Python's int (check_vectors.py), and six vectors with a wrong outcome,
# which must each fail it with exactly one mismatch, at the added line; rustc on the emitted
# Rust (through the shared checker); the requirement checker (the proven claims met;
# not_covered, which is not proven, unmet); the Rust harness shrink_cpu.rs (the shrinker
# ported by hand, on the emitted function of the mutant) against the vectors, with the
# identity of the target and the build that this script records: the SHA-256 of the emitted
# Rust file and the rustc version and options; the reports of the harness, as whole lines,
# against the vectors and that identity (check_vectors.py reports), which must fail on every
# report for a file with another content and for another build, and on one report when its
# shrunk input is changed; the sample report of the README against the output; and seven
# mutated copies (six of the harness, one of the emitted function), which must each make
# the harness fail with mismatches in exactly the expected modes.
# Last, tested claims: the manifest must state what these checks observe (tool versions,
# counts; out/tested-claims.json), by scripts/tested-claims.py verify with the rules in
# tested-claims.txt; a copy with a wrong count must fail that verification.
#
# No WESL is emitted and there is no GPU run of this experiment.
#
# Usage: bash experiments/contract-shrinking/check.sh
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

# naga is required by the self-test of the shared checker, which fails with exit code 127 if
# it or rustc is missing.
for tool in lake python3 rustc sha256sum; do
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

step "dependency boundary of the core: Shrink.lean and Runs.lean import Lean core and each other only"
# The generic shrinker and the rule of agreeing runs do not depend on a generator, on the
# shared library or on the instance.
allowed_import='^import[[:space:]]+(Init|Std|ContractShrinking\.(Shrink|Runs))([[:space:]]|$)'
imports=$(cat ContractShrinking/Shrink.lean ContractShrinking/Runs.lean | grep -E '^import[[:space:]]' || true)
unexpected=$(echo "$imports" | grep -Ev "$allowed_import" || true)
if [ -n "$unexpected" ]; then
  echo "imports of the core outside Lean core and the core: $unexpected" >&2
  exit 1
fi
[ "$imports" = "import ContractShrinking.Shrink" ] || { echo "expected the one import of Runs.lean, got: $imports" >&2; exit 1; }
# The pattern must refuse the shared library, the contracts, the instance and mathlib.
for sample in "import Evidentc" "import ContractVacuity.Spec" "import ContractShrinking.Kernel" "import ContractShrinking.Contract" "import BoundedU32.Kernel" "import Mathlib.Logic.Basic"; do
  if echo "$sample" | grep -Eq "$allowed_import"; then
    echo "the import pattern accepts $sample" >&2
    exit 1
  fi
done

step "lake build (checks the proofs, the fixed examples and the negative controls), every process under $((rss_kib / 1048576)) GiB of resident memory"
$lean_mem "$rss_kib" --vm-kib "$vm_kib" -- lake build

step "no native_decide in the sources"
if grep -rn "native_decide" ContractShrinking ContractShrinking.lean Main.lean; then
  echo "native_decide is not allowed (the kernel must decide concrete statements)" >&2
  exit 1
fi

step "axioms of the theorems"
axioms=$($lean_mem "$rss_kib" --vm-kib "$vm_kib" -- lake env lean Axioms.lean)
echo "$axioms"
# No proof here may trust the compiler (Lean.ofReduceBool).
python3 -I ../../scripts/check-axioms.py check --count 64 <<<"$axioms"

step "code generation (rust, vectors, manifest)"
lake exe generate rust > out/contract_shrinking.rs
lake exe generate vectors > out/vectors.txt
lake exe generate manifest > out/manifest.json
for f in out/contract_shrinking.rs out/vectors.txt out/manifest.json; do
  [ -s "$f" ] || { echo "generated file is empty: $f" >&2; exit 1; }
done
# The planted fault: the divisor of the value is bound + 1, with 0 replaced by 1.
fault='r % (if bound.wrapping_add(1u32) == 0u32 { 1u32 } else { bound.wrapping_add(1u32) })'
[ "$(grep -cF "$fault" out/contract_shrinking.rs)" -eq 1 ] || { echo "out/contract_shrinking.rs: the planted fault is not there once" >&2; exit 1; }
# The outcomes of the theorems shrinkInput_11_5, fuel_exhausted, shrinkInput_deadbeff,
# failsOnly_leaves_domain, preOnly_loses_violation, fading_not_persisting, alternating_flaky,
# alternating_one_run, parity_rejects_flaky_candidate and shrink_exact_6_5, an input outside
# the precondition and one that does not fail.
while IFS= read -r line; do
  grep -qxF "$line" out/vectors.txt || { echo "out/vectors.txt: missing: $line" >&2; exit 1; }
done <<'LINES'
checked 11 5 16 1 = shrunk 2 2 3 local-minimum 1 1 1
checked 11 5 2 1 = shrunk 5 2 2 fuel-exhausted 1 1 1
checked 3735928575 255 3735928830 1 = shrunk 29186941 1 14 local-minimum 1 1 1
fails-only 11 5 16 1 = shrunk 0 0 3 local-minimum 1 0 1
pre-only 11 5 16 1 = shrunk 0 1 3 local-minimum 1 1 0
fading 11 5 16 3 = shrunk 2 2 3 local-minimum 3 1 1
alternating 11 5 16 2 = flaky
alternating 11 5 16 1 = shrunk 2 2 3 local-minimum 1 1 1
parity 11 5 16 2 = shrunk 5 1 3 local-minimum 2 1 1
exact 6 5 11 1 = shrunk 2 2 3 local-minimum 1 1 1
checked 5 0 5 1 = outside-domain
checked 4 5 9 1 = not-reproduced
LINES

step "claims pin: the claim records of the manifest equal the committed claims.pin (scripts/claims-pin.py); a negative control"
pin="$PWD/../../scripts/claims-pin.py"
python3 -I "$pin" verify claims.pin out/manifest.json
# Teeth, on copies. The pin names a manifest by its path, so the control runs in out/claims-pin,
# with a copy of the committed pin and the changed manifest under the same relative path. The
# unchanged copy must pass there, so that the control fails for its change only.
rm -rf out/claims-pin
mkdir -p out/claims-pin/out
cp claims.pin out/claims-pin/claims.pin
cp out/manifest.json out/claims-pin/out/manifest.json
(cd out/claims-pin && python3 -I "$pin" verify claims.pin out/manifest.json) > /dev/null
# One of the refuted claims removed from the manifest.
python3 -I - out/manifest.json out/claims-pin/out/manifest.json shrunk_is_globally_minimal <<'PY'
import json, sys
source, copy, claim = sys.argv[1:]
manifest = json.load(open(source))
kept = [c for c in manifest["claims"] if c["claim"] != claim]
removed = [c for c in manifest["claims"] if c["claim"] == claim]
if [c["status"] for c in removed] != ["refuted"]:
    sys.exit(f"{claim} is not exactly one refuted claim of {source}")
manifest["claims"] = kept
json.dump(manifest, open(copy, "w"))
PY
set +e
(cd out/claims-pin && python3 -I "$pin" verify claims.pin out/manifest.json) > out/claims-pin-refuted-removed.log 2>&1
rc=$?
set -e
if [ "$rc" -ne 1 ] || ! grep -qF $'!! refuted record removed: manifest=out/manifest.json\tclaim=shrunk_is_globally_minimal' out/claims-pin-refuted-removed.log; then
  cat out/claims-pin-refuted-removed.log >&2
  echo "claims-pin.py did not report the removed refuted record with exit code 1 (exit code $rc)" >&2
  exit 1
fi
echo "claims-pin.py rejects a manifest without a refuted claim"

step "every theorem named by a proven or refuted claim is listed in Axioms.lean"
python3 - out/manifest.json Axioms.lean <<'PY'
import json, re, sys
manifest, axioms = sys.argv[1:]
listed = set(re.findall(r"^#print axioms (\S+)$", open(axioms).read(), re.M))
missing, named = [], 0
for c in json.load(open(manifest))["claims"]:
    if c["status"] not in ("proven", "refuted"):
        continue
    for name in re.findall(r"((?:ContractShrinking|Evidentc)\.[A-Za-z0-9_.'?]+?)(?=[,; )]|$)", c["evidence"]):
        named += 1
        if name not in listed:
            missing.append(name)
if missing or named == 0:
    sys.exit(f"theorems named by proven or refuted claims but not in Axioms.lean: {missing} (named: {named})")
print(f"theorems named by proven or refuted claims, all in Axioms.lean: {named}")
PY

step "the vectors against Python's int (check_vectors.py)"
python3 check_vectors.py vectors out/vectors.txt | tee out/check_vectors.log
python3 "$tc" grab "$rec" python.count out/check_vectors.log "^Lean vectors compared with Python's int: ([0-9]+), [0-9]+ mismatches\$"
python3 "$tc" grab "$rec" python.mismatches out/check_vectors.log "^Lean vectors compared with Python's int: [0-9]+, ([0-9]+) mismatches\$"

step "negative control: check_vectors.py rejects a result outside the precondition, a result without the violation, a result that is not a local minimum, a flaky input reported as shrunk, a flaky candidate taken and a search without the predecessor candidate"
# One more line of the vectors, each with a wrong outcome: the checked shrinker returning the
# result of the shrinker that ignores the precondition, (0, 0); returning the result of the
# one that ignores the violation, (0, 1); stopping at (5, 2) with `local-minimum` although
# (2, 2) is an accepted candidate; an input whose two runs disagree reported as shrunk; the
# result of a shrinker that takes a candidate whose runs disagree, (2, 2) from (5, 2) under
# the oracle of the mode parity; and the result of a shrinker whose candidates lack the
# predecessor, which makes no step from (6, 5) in the second problem.
# check_vectors.py must exit with 1 and report exactly one mismatch, at the number of the
# added line.
planted=$(($(wc -l < out/vectors.txt) + 1))
controls=0
while IFS= read -r line; do
  { cat out/vectors.txt; echo "$line"; } > out/vectors_control.txt
  set +e
  python3 check_vectors.py vectors out/vectors_control.txt > out/check_vectors_control.log 2>&1
  rc=$?
  set -e
  if [ "$rc" -ne 1 ] || ! grep -qE "^Lean vectors compared with Python's int: [0-9]+, 1 mismatches\$" out/check_vectors_control.log \
    || ! grep -qF "line $planted: " out/check_vectors_control.log \
    || [ "$(grep -c '^line ' out/check_vectors_control.log)" -ne 1 ]; then
    cat out/check_vectors_control.log >&2
    echo "check_vectors.py did not report exactly one mismatch, at line $planted (exit code $rc): $line" >&2
    exit 1
  fi
  echo "check_vectors.py: one mismatch at line $planted (exit code 1), as expected: $line"
  controls=$((controls + 1))
done <<'LINES'
checked 11 5 16 1 = shrunk 0 0 3 local-minimum 1 0 1
checked 11 5 16 1 = shrunk 0 1 3 local-minimum 1 1 0
checked 11 5 16 1 = shrunk 5 2 2 local-minimum 1 1 1
alternating 11 5 16 2 = shrunk 2 2 3 local-minimum 2 1 1
parity 11 5 16 2 = shrunk 2 2 3 local-minimum 2 1 1
exact 6 5 11 1 = shrunk 6 5 0 local-minimum 1 1 1
LINES
[ "$controls" -eq 6 ] || { echo "expected 6 controls of the vectors, ran $controls" >&2; exit 1; }

step "rustc compiles the emitted Rust (printed from the Rust AST; shared checker, full library build)"
bash "$checker" rust out out/contract_shrinking.rs
python3 "$tc" set "$rec" rustc "$(rustc --version | cut -d' ' -f2)"
python3 "$tc" set "$rec" host "$(uname -m) $(uname -s)"

step "generate check: the proven claims are met; not_covered, which is not proven, is not"
lake exe generate check accepted_shrinks_stay_counterexamples=proven,search_order_and_local_minimality=proven,measure_bounds_the_search=proven,fuel_exhaustion_reported=proven,contract_counterexample=proven,agreeing_runs=proven,flaky_inputs_and_candidates=proven,instance_contract_and_mutant=proven,rust_subject_exact=proven
set +e
lake exe generate check accepted_shrinks_stay_counterexamples=proven,not_covered=proven > out/check_unmet.log 2>&1
rc=$?
set -e
cat out/check_unmet.log
if [ "$rc" -ne 1 ] || ! grep -qF 'not_covered: required proven, actual unknown' out/check_unmet.log \
  || [ "$(grep -c '^  [a-z_0-9]*: required' out/check_unmet.log || true)" -ne 1 ]; then
  echo "generate check did not report exactly not_covered as unmet with exit code 1 (exit code $rc)" >&2
  exit 1
fi
echo "generate check: not_covered unmet (exit code 1), as expected"

step "the Rust harness against the vectors, with the recorded identity of the target and the build"
# The adapter: this script gathers the identity. The target is the emitted Rust file of the
# subject, by its SHA-256; the build is the compiler and its options. The harness copies both
# into its reports; it does not verify them.
rustc_flags="--edition=2021 -O"
target="sha256:$(sha256sum out/contract_shrinking.rs | cut -d' ' -f1)"
build="$(rustc --version | cut -d' ' -f1,2) $rustc_flags"
# shellcheck disable=SC2086
rustc $rustc_flags -Dwarnings shrink_cpu.rs --extern contract_shrinking=out/libcontract_shrinking.rlib -o out/shrink_cpu
./out/shrink_cpu out/vectors.txt "$target" "$build" > out/shrink_cpu.log
grep -v '^report ' out/shrink_cpu.log
python3 "$tc" grab "$rec" cpu.vectors out/shrink_cpu.log '^vectors: ([0-9]+) lines, [0-9]+ mismatches$'
python3 "$tc" grab "$rec" cpu.vectors.mismatches out/shrink_cpu.log '^vectors: [0-9]+ lines, ([0-9]+) mismatches$'
# The report of the planted counterexample keeps the original beside the shrunk input.
planted_report="report original=(3735928575, 255) shrunk=(29186941, 1) steps=14 stop=local-minimum runs=1 target=$target build=$build"
grep -qxF "$planted_report" out/shrink_cpu.log || { echo "out/shrink_cpu.log: missing: $planted_report" >&2; exit 1; }
echo "$planted_report"

step "reports: every report of the harness is the report of its vector line, with the SHA-256 of the emitted Rust file and the build of this run"
python3 check_vectors.py reports out/shrink_cpu.log out/vectors.txt out/contract_shrinking.rs "$build" | tee out/reports.log
python3 "$tc" grab "$rec" identity.reports out/reports.log '^reports compared with the vectors and the identity of the run: ([0-9]+), 0 mismatches$'

step "the sample report of the README is the report of this run"
# The README shows the report of the planted counterexample, with the SHA-256 of the emitted
# Rust file: it must be a line of the README as it is a line of the output.
grep -qxF "$planted_report" README.md || { echo "README.md: the sample report is not: $planted_report" >&2; exit 1; }

step "negative control: the check of the reports fails for a file with another content and for another build (every report), and for one changed shrunk input (that report)"
# The same reports against a copy of the emitted file with one more line, and against the
# build string of another compiler: each must fail with every report mismatched. Then a copy
# of the log in which the shrunk input of the planted report is (29186941, 2): exactly one
# report must be mismatched.
reports=$(grep -c '^report ' out/shrink_cpu.log)
{ cat out/contract_shrinking.rs; echo "// changed"; } > out/contract_shrinking_changed.rs
python3 - out/shrink_cpu.log out/shrink_cpu_changed.log <<'PY'
import sys
src, dst = sys.argv[1:]
text = open(src).read()
old = "report original=(3735928575, 255) shrunk=(29186941, 1) "
if text.count(old) != 1:
    sys.exit(f"the planted report occurs {text.count(old)} times in {src}")
open(dst, "w").write(text.replace(old, old.replace("(29186941, 1)", "(29186941, 2)")))
PY
for control in "out/shrink_cpu.log|out/contract_shrinking_changed.rs|$build|$reports" \
    "out/shrink_cpu.log|out/contract_shrinking.rs|rustc 0.0.0 $rustc_flags|$reports" \
    "out/shrink_cpu_changed.log|out/contract_shrinking.rs|$build|1"; do
  IFS='|' read -r clog cfile cbuild cwant <<<"$control"
  set +e
  python3 check_vectors.py reports "$clog" out/vectors.txt "$cfile" "$cbuild" > out/reports_control.log 2>&1
  rc=$?
  set -e
  if [ "$rc" -ne 1 ] || ! grep -qxF "reports compared with the vectors and the identity of the run: $reports, $cwant mismatches" out/reports_control.log; then
    cat out/reports_control.log >&2
    echo "the check of the reports did not fail on $cwant of $reports reports for: $control (exit code $rc)" >&2
    exit 1
  fi
  echo "check of the reports: $cwant of $reports reports mismatched (exit code 1), as expected: $control"
done

step "negative control: seven mutated copies, six of the harness and one of the emitted function, fail on the vectors in exactly the expected modes"
# mutate NAME FILE FROM TO MODES: a copy of the harness (FILE = shrink_cpu.rs) or of the
# emitted Rust (FILE = out/contract_shrinking.rs) with the fixed text FROM, which must occur
# exactly once, replaced by TO; it must compile and make the harness exit with 1, with
# mismatches in the modes of MODES (separated by spaces) and in no other mode.
mutants=0
mutate() {
  local name="$1" file="$2" want="$5" dir="out/mutants/$1" code got
  mkdir -p "$dir"
  cp shrink_cpu.rs "$dir/shrink_cpu.rs"
  cp out/contract_shrinking.rs "$dir/contract_shrinking.rs"
  python3 - "$3" "$4" "$dir/$(basename "$file")" <<'PY'
import sys
old, new, path = sys.argv[1:]
text = open(path).read()
if text.count(old) != 1:
    sys.exit(f"the text to mutate occurs {text.count(old)} times in {path}: {old}")
open(path, "w").write(text.replace(old, new))
PY
  rustc --edition=2021 --crate-type lib -Dwarnings --crate-name contract_shrinking "$dir/contract_shrinking.rs" -o "$dir/libcontract_shrinking.rlib"
  # shellcheck disable=SC2086
  rustc $rustc_flags -Dwarnings "$dir/shrink_cpu.rs" --extern contract_shrinking="$dir/libcontract_shrinking.rlib" -o "$dir/shrink_cpu"
  set +e
  "$dir/shrink_cpu" out/vectors.txt "$target" "$build" > "$dir/log" 2>&1
  code=$?
  set -e
  got=$(sed -n 's/^mode \([a-z-]*\): [0-9]* vectors, [1-9][0-9]* mismatches$/\1/p' "$dir/log" | tr '\n' ' ' | sed 's/ $//')
  if [ "$code" != 1 ] || [ "$got" != "$want" ]; then
    grep -v '^report ' "$dir/log" >&2
    echo "mutant $name: exit code $code with mismatches in the modes '$got', expected 1 and '$want'" >&2
    exit 1
  fi
  mutants=$((mutants + 1))
  echo "mutant $name: mismatches in the modes: $got; $(grep '^vectors: ' "$dir/log")"
}
# The checked shrinker without the precondition.
mutate no-precondition shrink_cpu.rs '(MODES[mode] != "fails-only", MODES[mode] != "pre-only")' \
  '(MODES[mode] != "fails-only" && MODES[mode] != "checked", MODES[mode] != "pre-only")' "checked"
# The checked shrinker without the violation.
mutate no-violation shrink_cpu.rs '(MODES[mode] != "fails-only", MODES[mode] != "pre-only")' \
  '(MODES[mode] != "fails-only", MODES[mode] != "pre-only" && MODES[mode] != "checked")' "checked"
# The search order: the candidates of the bound before those of the candidate.
mutate bound-first shrink_cpu.rs \
  'let mut out: Vec<Input> = shrink_word(x.0).into_iter().map(|c| (c, x.1)).collect();
    out.extend(shrink_word(x.1).into_iter().map(|c| (x.0, c)));' \
  'let mut out: Vec<Input> = shrink_word(x.1).into_iter().map(|c| (x.0, c)).collect();
    out.extend(shrink_word(x.0).into_iter().map(|c| (c, x.1)));' \
  "checked fails-only constant fading alternating exact parity"
# The rule of agreeing runs reading run 0 only.
mutate one-run shrink_cpu.rs '(0..k).filter(|&run| oracle(mode, x, run)).count() as u64' \
  'if k != 0 && oracle(mode, x, 0) { k } else { 0 }' "fading alternating parity"
# The subject without the planted fault: the divisor of bounded_u32_try.
mutate no-fault out/contract_shrinking.rs "$fault" 'r % (if bound == 0u32 { 1u32 } else { bound })' \
  "checked fails-only constant fading alternating exact parity"
# The rule of agreeing runs accepting a candidate whose runs disagree.
mutate accept-flaky shrink_cpu.rs 'verdict(mode, k, x) == Verdict::Reproduced)' \
  'verdict(mode, k, x) != Verdict::NotReproduced)' "parity"
# The candidates of a word without its predecessor. No mismatch in the six modes of the
# first problem with oracles that agree on every input: there the vectors do not observe the
# predecessor candidate.
mutate no-predecessor shrink_cpu.rs '[0, w >> 1, w.wrapping_sub(1)]' '[0, w >> 1]' "exact parity"
[ "$mutants" -eq 7 ] || { echo "expected 7 mutants, ran $mutants" >&2; exit 1; }
python3 "$tc" set "$rec" mutants.count "$mutants"

step "tested claims: the manifest states what the checks above observed"
python3 "$tc" verify "$rec" tested-claims.txt out/manifest.json
# Teeth: the manifest with a wrong count of the vectors must fail.
n=$(sed -n 's/^vectors: \([0-9]*\) lines.*/\1/p' out/shrink_cpu.log)
python3 "$tc" teeth "$rec" tested-claims.txt out/manifest.json cpu_matches_model \
  "equal the vectors on the $n vector lines" "equal the vectors on the $((n + 1)) vector lines"

current=""
echo "All contract-shrinking checks passed."
