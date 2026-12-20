#!/usr/bin/env bash
# Run the checks of the assumed-ops experiment.
# Exit code 0 means every check passed. On the first failure, print which check failed
# and exit with a nonzero code.
#
# Steps: evident-std and the shared evidentc library each on its own; the proofs of this package
# (Lean core, evident-std and evidentc, no mathlib); the library, the proofs and the axioms under
# a bound of 3 GiB of resident memory; no native_decide; the axioms of the theorems; generation
# (rust, rust-poly, wesl, vectors, manifest); rustc and naga on the
# emitted code (scripts/check-generated.sh); the Lean vectors against Python, with a negative
# control; the compiled channel against the vectors and the proven bound; Rust's f32::exp on every
# 4096th magnitude of the domain against 1 ULP, with the mutants M1 and M2 (control 1), the
# imported expf symbol and the C library's version; the f64 reference against Python's decimal
# module, with a negative control (control 3); the refusal of an assumed step by the requirement
# check and its positive control (control 4); and the tested claims, against what these checks
# observe and the committed records of run-rust-sweep.sh and run-gpu.sh, with a negative control.
# After the generation, the claim records of the manifest and the assumption table, the subject
# table, the range table and the requirements of the generator (generate assumptions, subjects,
# domains, requires) must equal the committed claims.pin, and the number of records of each claim
# id the committed claims.expect, which is written by hand (scripts/claims-pin.py), with seven
# negative controls on copies: an evidence replaced, the refuted record removed, a record removed
# with its pin regenerated, an entry of the assumption table, of the subject table and of the
# range table changed, and a requirement changed.
#
# The full sweep of H5 (run-rust-sweep.sh), the lavapipe run of H6 (run-gpu.sh) and the timing
# (run-timing.sh) are run by hand; this script verifies the claims against their records. The
# theorems of the bound layer (H3, H4), which need mathlib, are in assumed-ops-bound, moved to
# kamiazya/takakazu-retained (3c1be83), whose CI checks them.
#
# Usage: bash experiments/assumed-ops/check.sh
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

for tool in lake python3 rustc naga nm; do
  command -v "$tool" >/dev/null || { echo "FAIL: required tool not found: $tool" >&2; exit 127; }
done

mkdir -p out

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

step "lake build (checks the proofs), every process under $((rss_kib / 1048576)) GiB of resident memory"
$lean_mem "$rss_kib" --vm-kib "$vm_kib" -- lake build

step "no native_decide in the sources"
# Every Lean file of the experiment, also a module directory or a Main.lean added later.
if grep -rn "native_decide" --include='*.lean' --exclude-dir=.lake .; then
  echo "native_decide is not allowed (the kernel must decide concrete statements)" >&2
  exit 1
fi

step "axioms of the theorems"
axioms=$($lean_mem "$rss_kib" --vm-kib "$vm_kib" -- lake env lean Axioms.lean)
echo "$axioms"
# --count is the number of `#print axioms` lines of Axioms.lean. No proof here may trust the
# compiler (Lean.ofReduceBool). 36: the moved theorems are printed under both names (AssumedOps.Names),
# and the 10 theorems of the calls of two arguments (AssumedOps.Binary).
python3 -I ../../scripts/check-axioms.py check --count 36 <<<"$axioms"

checker=../../scripts/check-generated.sh
# What the checks observe, for the tested claims of the manifest (scripts/tested-claims.py).
tc=../../scripts/tested-claims.py
rec=out/tested-claims.json
rm -f "$rec"
python3 "$tc" set "$rec" rustc "$(rustc --version | cut -d' ' -f2)"
python3 "$tc" set "$rec" host "$(uname -m) $(uname -s)"

step "code generation (rust, rust-poly, wesl, vectors, manifest)"
lake exe generate rust > out/assumed_ops.rs
lake exe generate rust-poly > out/assumed_ops_poly.rs
lake exe generate wesl > out/assumed_ops.wesl
lake exe generate vectors > out/vectors.txt
lake exe generate manifest > out/manifest.json
for f in out/assumed_ops.rs out/assumed_ops_poly.rs out/assumed_ops.wesl out/vectors.txt out/manifest.json; do
  [ -s "$f" ] || { echo "generated file is empty: $f" >&2; exit 1; }
done
# The assumed call is printed as the target's own exp.
grep -qF 'let ex: f32 = x.exp();' out/assumed_ops.rs || { echo "out/assumed_ops.rs does not call x.exp()" >&2; exit 1; }
grep -qF 'let ex: f32 = y.exp();' out/assumed_ops.rs || { echo "beer_lambert does not call y.exp()" >&2; exit 1; }
grep -qF 'let ex: f32 = exp(x);' out/assumed_ops.wesl || { echo "out/assumed_ops.wesl does not call exp(x)" >&2; exit 1; }
if grep -qF '.exp()' out/assumed_ops_poly.rs; then
  echo "out/assumed_ops_poly.rs calls f32::exp" >&2
  exit 1
fi

step "claims pin: the claim records, the assumption, subject and range tables and the requirements equal the committed claims.pin, the counts claims.expect (scripts/claims-pin.py); seven negative controls"
pin="$PWD/../../scripts/claims-pin.py"
# The requirements that the step "generate check" below asks; their lines are pinned.
met_spec=exp_polynomial_error_bound=proven
unmet_spec=channel_error_bound_rust=proven
# The script's own cases first (well under a second), so that a regression of it fails here.
python3 -I "$pin" self-test > /dev/null
lake exe generate assumptions > out/assumptions.txt
lake exe generate subjects > out/subjects.txt
lake exe generate domains > out/domains.txt
lake exe generate requires "$met_spec,$unmet_spec" > out/requires.txt
pin_args=(--table out/assumptions.txt --subjects out/subjects.txt --domains out/domains.txt
  --requires out/requires.txt --expect claims.expect out/manifest.json)
python3 -I "$pin" verify claims.pin "${pin_args[@]}"
# Teeth, on copies. The pin names a manifest by its path, so a control runs in out/claims-pin,
# with a copy of the committed pin and expectation and the changed files under the same relative
# paths. The unchanged copies must pass there, so that a control fails for its change only.
pin_copies() {
  rm -rf out/claims-pin
  mkdir -p out/claims-pin/out
  cp claims.pin claims.expect out/claims-pin/
  cp out/manifest.json out/assumptions.txt out/subjects.txt out/domains.txt out/requires.txt out/claims-pin/out/
}
pin_control() {
  local name="$1" want="$2" rc
  set +e
  (cd out/claims-pin && python3 -I "$pin" verify claims.pin "${pin_args[@]}") \
    > "out/claims-pin-$name.log" 2>&1
  rc=$?
  set -e
  if [ "$rc" -ne 1 ] || ! grep -qF "$want" "out/claims-pin-$name.log"; then
    cat "out/claims-pin-$name.log" >&2
    echo "claims-pin.py did not fail with '$want' (control $name, exit code $rc)" >&2
    exit 1
  fi
  echo "claims-pin.py rejects: $name"
}
pin_copies
(cd out/claims-pin && python3 -I "$pin" verify claims.pin "${pin_args[@]}") > /dev/null
# Without the claim $1, in the copies of the manifest and of the three tables.
pin_drop() {
  python3 -I - out/manifest.json out/claims-pin/out/manifest.json "$1" "$2" <<'PY'
import json, sys
source, copy, claim, status = sys.argv[1:]
manifest = json.load(open(source))
kept = [c for c in manifest["claims"] if c["claim"] != claim]
removed = [c for c in manifest["claims"] if c["claim"] == claim]
if [c["status"] for c in removed] != [status]:
    sys.exit(f"{claim} is not exactly one {status} claim of {source}")
manifest["claims"] = kept
json.dump(manifest, open(copy, "w"))
PY
  for t in assumptions subjects domains; do
    awk -F'\t' -v id="$1" '$1 != id' "out/$t.txt" > "out/claims-pin/out/$t.txt"
  done
}
# The evidence of program_checked without its first theorem.
sed 's/"evidence": "AssumedOps\.Channel\.program_checked, /"evidence": "/' out/manifest.json > out/claims-pin/out/manifest.json
cmp -s out/manifest.json out/claims-pin/out/manifest.json && { echo "the negative control did not change the manifest" >&2; exit 1; }
pin_control evidence-replaced $'claim=program_checked\tsubject=-\tdomain=-: evidence replaced'
# The refuted claim removed, from the manifest and from the tables.
pin_copies
pin_drop lavapipe_exp_within_wgsl_bound refuted
pin_control refuted-removed $'!! refuted record removed: manifest=out/manifest.json\tclaim=lavapipe_exp_within_wgsl_bound'
# A claim removed, from the manifest and the tables, and the pin regenerated without the
# expectation: the hand-written claims.expect still fails it.
pin_copies
pin_drop other_platforms unknown
(cd out/claims-pin && python3 -I "$pin" verify claims.pin --update "${pin_args[@]:0:8}" out/manifest.json) > /dev/null
pin_control removed-regenerated "claim other_platforms: 1 record(s) expected, 0 found"
# The first entry "none" of the table changed to "unknown".
pin_copies
awk -F'\t' -v OFS='\t' '!done && $2 == "none" { $2 = "unknown"; done = 1 } { print }' out/assumptions.txt > out/claims-pin/out/assumptions.txt
cmp -s out/assumptions.txt out/claims-pin/out/assumptions.txt && { echo "the negative control did not change the table" >&2; exit 1; }
pin_control table-entry-changed "table none -> unknown"
# The first entry of the subject table given a subject.
pin_copies
awk -F'\t' -v OFS='\t' 'NR == 1 { $2 = "subject"; $3 = "model" } { print }' out/subjects.txt > out/claims-pin/out/subjects.txt
cmp -s out/subjects.txt out/claims-pin/out/subjects.txt && { echo "the negative control did not change the subject table" >&2; exit 1; }
pin_control subject-changed "subject of claim=$(head -n 1 out/subjects.txt | cut -f1): - -> model"
# The first entry of the range table given the range of every input.
pin_copies
awk -F'\t' -v OFS='\t' 'NR == 1 { $2 = "range"; $3 = "[]" } { print }' out/domains.txt > out/claims-pin/out/domains.txt
cmp -s out/domains.txt out/claims-pin/out/domains.txt && { echo "the negative control did not change the range table" >&2; exit 1; }
pin_control range-changed "domain of claim=$(head -n 1 out/domains.txt | cut -f1): replaced"
# The first requirement asking tested instead of proven.
pin_copies
sed '1s/\trequired=proven\t/\trequired=tested\t/' out/requires.txt > out/claims-pin/out/requires.txt
cmp -s out/requires.txt out/claims-pin/out/requires.txt && { echo "the negative control did not change the requirements" >&2; exit 1; }
pin_control requirement-changed $'requirement removed: kind=require\tclaim=exp_polynomial_error_bound\trequired=proven'

step "every theorem named by a proven claim is listed in Axioms.lean, or in ../binary32-real/Axioms.lean, or is in the bound layer and its claim names takakazu-retained"
python3 - Axioms.lean ../binary32-real/Axioms.lean out/manifest.json <<'PY'
import json, re, sys
axioms, b32_axioms, manifest = sys.argv[1:]
def listed(path):
    return set(re.findall(r"^#print axioms (\S+)$", open(path).read(), re.M))
here, b32 = listed(axioms), listed(b32_axioms)
# The bound layer (AssumedOps.Bound, mathlib) was moved to kamiazya/takakazu-retained, whose CI
# builds it and prints its axioms in the source tree it was moved from. A claim naming one of
# its theorems must name that repository and commit.
retained = "proven in kamiazya/takakazu-retained at 3c1be83050ec17cca25cb949b26e66677c30db98, path assumed-ops-bound"
missing, named = [], {"here": 0, "binary32-real": 0, "assumed-ops-bound": 0}
for c in json.load(open(manifest))["claims"]:
    if c["status"] != "proven":
        continue
    for name in re.findall(r"\b((?:AssumedOps|Binary32Real)\.[A-Za-z0-9_.?]+?)(?=[,; )`]|$)", c["evidence"]):
        if name.startswith("AssumedOps.Bound."):
            named["assumed-ops-bound"] += 1
            if retained not in c["evidence"]:
                missing.append(f"{name} ({c['claim']} does not name takakazu-retained)")
            continue
        where, names = ("binary32-real", b32) if name.startswith("Binary32Real.") else ("here", here)
        if any(n.startswith(name + ".") for n in names):
            continue
        named[where] += 1
        if name not in names:
            missing.append(f"{name} ({where})")
if missing or 0 in named.values():
    sys.exit(f"theorems named by proven claims but not where they should be listed: {missing} (named: {named})")
print(f"theorems named by proven claims: {named['here']} in Axioms.lean, {named['binary32-real']} in ../binary32-real/Axioms.lean, {named['assumed-ops-bound']} in takakazu-retained")
PY

step "rustc compiles the emitted Rust (printed from the Rust AST; shared checker, full library build)"
bash "$checker" rust out out/assumed_ops.rs out/assumed_ops_poly.rs

step "naga validates the emitted WESL as WGSL (printed from the WGSL AST; shared checker)"
bash "$checker" wgsl out/assumed_ops.wesl
python3 "$tc" set "$rec" naga-cli "$(naga --version | cut -d' ' -f2)"

step "Lean vectors of the channel's arithmetic against a Python implementation"
python3 -I check_vectors.py out/vectors.txt | tee out/check_vectors.log
python3 "$tc" grab "$rec" python.lines out/check_vectors.log '^Lean vectors equal to the Python implementation: ([0-9]+) lines'
python3 "$tc" grab "$rec" python.mismatches out/check_vectors.log ', ([0-9]+) mismatches$'
# Teeth: y of line 7 moved by one unit in the last place must be rejected.
awk 'NR == 7 { $5 = $5 + 1 } { print }' out/vectors.txt > out/vectors_teeth.txt
cmp -s out/vectors.txt out/vectors_teeth.txt && { echo "the negative control did not change the vectors" >&2; exit 1; }
if python3 -I check_vectors.py out/vectors_teeth.txt > out/check_vectors_teeth.log 2>&1; then
  echo "check_vectors.py accepted a changed y" >&2
  exit 1
fi
grep -q '^mismatch: line 7,' out/check_vectors_teeth.log \
  || { cat out/check_vectors_teeth.log >&2; echo "check_vectors.py failed for another reason" >&2; exit 1; }
echo "check_vectors.py rejects a y one unit in the last place off"

step "the compiled channel against the Lean vectors (bit equality up to NaN) and the proven bound"
bash "$checker" harness vectors_cpu.rs -o out/vectors_cpu --extern assumed_ops=out/libassumed_ops.rlib
./out/vectors_cpu out/vectors.txt | tee out/vectors_cpu.log
python3 "$tc" grab-all "$rec" agree. out/vectors_cpu.log \
  '^(?P<key>vectors): (?P<compared>[0-9]+) results compared, (?P<nan>[0-9]+) both NaN \((?P<nan_differ>[0-9]+) of them with different bits\), (?P<mismatched>[0-9]+) mismatched$'
python3 "$tc" grab-all "$rec" "" out/vectors_cpu.log \
  '^(?P<key>domain): (?P<lines>[0-9]+) lines in the model.s domain, (?P<outside>[0-9]+) outside 21u, largest error (?P<max_u>[0-9.]+) u$'

step "Rust's f32::exp on every 4096th magnitude of the domain against 1 ULP; M1 and M2 (control 1)"
bash "$checker" harness sweep_cpu.rs -o out/sweep_cpu --extern assumed_ops=out/libassumed_ops.rlib
sym=$(nm -D out/sweep_cpu | awk '$1 == "U" && $2 ~ /^expf@/ { print $2 }')
[ -n "$sym" ] || { echo "out/sweep_cpu does not import expf" >&2; exit 1; }
python3 "$tc" set "$rec" expf "$sym"
./out/sweep_cpu 4096 native out/undecided.txt | tee out/sweep.log
python3 "$tc" grab "$rec" libc out/sweep.log '^libc: (glibc [0-9.]+)$'
for m in m1 m2; do
  set +e
  ./out/sweep_cpu 4096 "$m" > "out/sweep_$m.log"
  code=$?
  set -e
  grep "^$m stride" "out/sweep_$m.log"
  [ "$code" = 1 ] || { echo "control 1 ($m): exit code $code, expected 1" >&2; exit 1; }
  cat "out/sweep_$m.log" >> out/sweep.log
done
python3 "$tc" grab-all "$rec" sample. out/sweep.log \
  '^(?P<key>native|m1|m2) stride 4096: (?P<items>[0-9]+) inputs, (?P<outside>[0-9]+) outside the bound, (?P<undecided>[0-9]+) undecided, [0-9]+ outside the relative form, [0-9]+ not the nearest f32, largest error (?P<max_ulp>[0-9.]+) ULP'
echo "M1 and M2 detected"

step "the f64 reference against Python's decimal module (60 digits), and the undecided inputs (control 3)"
./out/sweep_cpu reference out/reference.txt
python3 -I check_reference.py out/reference.txt out/undecided.txt | tee out/reference.log
python3 "$tc" grab "$rec" reference.inputs out/reference.log '^reference: ([0-9]+) inputs, largest'
python3 "$tc" grab "$rec" reference.max out/reference.log 'largest difference ([0-9.]+) \(relative'
# Teeth: the reference of line 1000 changed by 2^-40 relative (2^12 units of the f64 significand).
awk 'NR == 1000 { $2 = $2 + 4096 } { print }' out/reference.txt > out/reference_teeth.txt
if python3 -I check_reference.py out/reference_teeth.txt > out/reference_teeth.log 2>&1; then
  echo "check_reference.py accepted a reference 2^-40 off" >&2
  exit 1
fi
grep -q '^mismatch: line 1000,' out/reference_teeth.log \
  || { cat out/reference_teeth.log >&2; echo "check_reference.py failed for another reason" >&2; exit 1; }
echo "check_reference.py rejects a reference 2^-40 off"

step "generate check: the native channel's bound is refused as proven; the polynomial's is met (control 4)"
lake exe generate check "$met_spec"
set +e
lake exe generate check "$unmet_spec" > out/check_unmet.log 2>&1
rc=$?
set -e
cat out/check_unmet.log
if [ "$rc" -ne 1 ] || ! grep -qF 'channel_error_bound_rust: required proven, actual assumed' out/check_unmet.log \
  || [ "$(grep -c '^  [a-z_0-9]*: required' out/check_unmet.log || true)" -ne 1 ]; then
  echo "generate check did not report exactly channel_error_bound_rust as unmet with exit code 1 (exit code $rc)" >&2
  exit 1
fi
for a in rust_exp_within_bound rust_f32_is_ieee_binary32 target_semantics_faithful; do
  grep -qF "\"$a\"" <(python3 -I -c '
import json, sys
m = json.load(open(sys.argv[1]))
print(json.dumps([c for c in m["claims"] if c["claim"] == "channel_error_bound_rust"][0]["assumptions"]))' out/manifest.json) \
    || { echo "channel_error_bound_rust does not carry the assumption $a" >&2; exit 1; }
done
echo "generate check: channel_error_bound_rust unmet (exit code 1), as expected"

step "tested claims: the manifest states what the checks above and the records of the hand runs observed"
python3 "$tc" verify "$rec" tested-claims.txt out/manifest.json
# Teeth: the manifest with a wrong count of the sample sweep must fail.
n=$(sed -n 's/^native stride 4096: \([0-9]*\) inputs.*/\1/p' out/sweep.log)
python3 "$tc" teeth "$rec" tested-claims.txt out/manifest.json rust_exp_sample \
  "$n inputs, 0 outside" "$((n + 1)) inputs, 0 outside"
# Teeth on a committed record: the refuted claim with one input fewer outside the WGSL bound.
python3 "$tc" teeth "$rec" tested-claims.txt out/manifest.json lavapipe_exp_within_wgsl_bound \
  "both signs) 322, and" "both signs) 321, and"

current=""
echo "All assumed-ops checks passed."
