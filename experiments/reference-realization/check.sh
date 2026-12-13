#!/usr/bin/env bash
# Run the checks of the reference-realization experiment.
# Exit code 0 means every check passed. On the first failure, print which check failed
# and exit with a nonzero code.
#
# Steps: evident-std and the shared evidentc library each on its own; the independence of the
# reference evaluator (ReferenceRealization/Enclosure.lean imports nothing, so Lean core only;
# ReferenceRealization/Compare.lean, the only module that meets the binary32 program, imports
# the evaluator and Evidentc.Ir.Exp only) and the absence of any use of it from crates/ and
# experiments/exp-f32 (no runtime dependency of the production kernel); the mathlib build
# cache; the evaluator, the comparison and the generator, every Lean process under a bound of
# 3 GiB of resident memory; the proofs (ReferenceRealization/Proof, with mathlib), every Lean
# process under 6 GiB; axioms of the theorems (none may trust Lean.ofReduceBool), and every
# theorem that a proven claim of the manifest names must be among them; the manifest and the
# requirement checker (the proven claims met, the sampled agreement not proven); the
# comparison of the binary32 program of experiments/exp-f32 with the reference enclosures on
# the stated sample (`generate compare`), which must find every result within the proven bound;
# two negative controls of that comparison (a result moved by one unit in the last place must
# change that input's error bracket to a disjoint one, and a result moved 12 units away from
# e^x at the input with the largest error must be refuted); with --exhaustive, the same
# comparison with every input of the binade [1, 2) added. The negative control of the enclosure
# itself is a theorem (ReferenceRealization/Proof/Controls.lean), checked by the build. Last,
# tested claims: the manifest must state what these checks observe (out/tested-claims.json),
# by scripts/tested-claims.py verify with the rules in tested-claims.txt; a copy with a wrong
# count must fail that verification.
#
# Usage: bash experiments/reference-realization/check.sh [--exhaustive]
set -euo pipefail

exhaustive=0
case "${1:-}" in
  "") ;;
  --exhaustive) exhaustive=1 ;;
  *) echo "usage: check.sh [--exhaustive]" >&2; exit 2 ;;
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

step "independence: the evaluator imports nothing; the comparison imports the evaluator and the program only"
if grep -nE '^\s*import\b' ReferenceRealization/Enclosure.lean; then
  echo "ReferenceRealization/Enclosure.lean must import nothing (Lean core only)" >&2
  exit 1
fi
imports=$(grep -E '^\s*import\b' ReferenceRealization/Compare.lean | sort | tr '\n' ' ')
if [ "$imports" != "import Evidentc.Ir.Exp import ReferenceRealization.Enclosure " ]; then
  echo "ReferenceRealization/Compare.lean imports something else: $imports" >&2
  exit 1
fi
# The evaluator uses no floating-point type, operation or literal: outside comments, no Float,
# Float32, toFloat, ofScientific or decimal literal.
python3 - ReferenceRealization/Enclosure.lean <<'PY'
import re, sys
code = open(sys.argv[1]).read()
code = re.sub(r"/-.*?-/", "", code, flags=re.S)
code = re.sub(r"--[^\n]*", "", code)
hits = re.findall(r"\bFloat(?:32|64)?\b|toFloat|ofScientific|\b[0-9]+\.[0-9]+|\b[0-9]+[eE][-+]?[0-9]+\b", code)
if hits:
    sys.exit(f"ReferenceRealization/Enclosure.lean uses floating point outside comments: {hits}")
print("ReferenceRealization/Enclosure.lean: no floating-point type, operation or literal outside comments")
PY
python3 "$tc" set "$rec" independence.imports "none"
# No production code may use the reference: nothing under crates/ or experiments/exp-f32
# names this experiment or its package.
uses=$(grep -rlE 'ReferenceRealization|reference_realization|reference-realization' \
  ../../crates ../exp-f32 --exclude-dir=.lake --exclude-dir=out || true)
if [ -n "$uses" ]; then
  echo "production code or the target experiment uses the reference: $uses" >&2
  exit 1
fi
python3 "$tc" set "$rec" independence.uses "0"
echo "the evaluator imports nothing; crates/ and experiments/exp-f32 do not use it"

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
# mathlib gets twice the bound of one without it, as under the former bounds of virtual memory
# (where it failed to create its threads under 5 GiB). The bound of virtual memory only stops a
# runaway allocation between two readings.
rss_core_kib=3145728
rss_mathlib_kib=6291456
vm_kib=67108864
lean_mem="python3 -I $PWD/../../scripts/lean-mem.py"
step "the evaluator, the comparison and the generator (no mathlib), every process under $((rss_core_kib / 1048576)) GiB of resident memory"
$lean_mem "$rss_core_kib" --vm-kib "$vm_kib" -- lake build ReferenceRealization.Enclosure ReferenceRealization.Compare generate

step "lake build (checks the proofs), every process under $((rss_mathlib_kib / 1048576)) GiB of resident memory"
$lean_mem "$rss_mathlib_kib" --vm-kib "$vm_kib" -- lake build

step "axioms of the theorems"
axioms=$($lean_mem "$rss_mathlib_kib" --vm-kib "$vm_kib" -- lake env lean Axioms.lean)
echo "$axioms"
# No proof here may trust the compiler (Lean.ofReduceBool).
python3 -I ../../scripts/check-axioms.py check --count 13 <<<"$axioms"

step "manifest, and every theorem named by a proven claim is listed in Axioms.lean"
lake exe generate manifest > out/manifest.json
[ -s out/manifest.json ] || { echo "generated file is empty: out/manifest.json" >&2; exit 1; }
# The generator does not import the proofs (it would compile mathlib), so the names in the
# manifest are checked here: every ReferenceRealization.<name> in the evidence of a proven
# claim must have an axiom report.
python3 - out/manifest.json Axioms.lean <<'PY'
import json, re, sys
manifest, axioms = sys.argv[1:]
listed = set(re.findall(r"^#print axioms (\S+)$", open(axioms).read(), re.M))
missing, named = [], 0
for c in json.load(open(manifest))["claims"]:
    if c["status"] != "proven":
        continue
    for name in re.findall(r"(ReferenceRealization\.[A-Za-z0-9_.]+?)(?=[,; )]|$)", c["evidence"]):
        named += 1
        if name not in listed:
            missing.append(name)
if missing or named == 0:
    sys.exit(f"theorems named by proven claims but not in Axioms.lean: {missing} (named: {named})")
print(f"theorems named by proven claims, all in Axioms.lean: {named}")
PY

step "generate check: the proven claims are met; the sampled agreement is not proven"
lake exe generate check reference_enclosure_sound=proven,reference_reading=proven,comparison_sound=proven,negative_controls=proven,sampled_agreement=tested
set +e
lake exe generate check sampled_agreement=proven > out/check_unmet.log 2>&1
rc=$?
set -e
cat out/check_unmet.log
if [ "$rc" -ne 1 ] || ! grep -qF 'sampled_agreement: required proven, actual tested' out/check_unmet.log; then
  echo "generate check did not report sampled_agreement as unmet with exit code 1 (exit code $rc)" >&2
  exit 1
fi

# summary LOG PREFIX: record the summary lines of `generate compare` under PREFIX.
summary() {
  python3 "$tc" grab "$rec" "$2.boundary" "$1" '^# inputs: ([0-9]+) boundary, [0-9]+ pseudo-random, [0-9]+ of'
  python3 "$tc" grab "$rec" "$2.random" "$1" '^# inputs: [0-9]+ boundary, ([0-9]+) pseudo-random, [0-9]+ of'
  python3 "$tc" grab "$rec" "$2.swept" "$1" '^# inputs: [0-9]+ boundary, [0-9]+ pseudo-random, ([0-9]+) of'
  python3 "$tc" grab-all "$rec" "$2." "$1" '^# (?P<key>measured): (?P<n>[0-9]+) of (?P<of>[0-9]+)$'
  python3 "$tc" grab-all "$rec" "$2." "$1" '^# proven (?P<key>bound) 6u: (?P<confirmed>[0-9]+) confirmed, (?P<refuted>[0-9]+) refuted, (?P<undecided>[0-9]+) undecided$'
  python3 "$tc" grab-all "$rec" "$2." "$1" '^# (?P<key>relative) error: largest between (?P<low>[0-9.]+) u and (?P<up>[0-9.]+) u, at x = (?P<at>0x[0-9a-f]+) \((?P<side>above|below|inside) e\^x\)$'
  python3 "$tc" grab-all "$rec" "$2." "$1" '^# error in (?P<key>ulps) of the result: largest between (?P<low>[0-9.]+) and (?P<up>[0-9.]+)$'
  python3 "$tc" grab "$rec" "$2.resolution" "$1" '^# enclosure width: below 2\^-([0-9]+) ulp'
}

step "the binary32 program against the reference enclosures on the sample"
lake exe generate compare > out/compare.txt
tail -n 6 out/compare.txt
summary out/compare.txt compare

step "negative control: a result one unit in the last place off changes that input's error bracket"
# x = 1.0 (0x3F800000); the result moved up by one unit in the last place.
lake exe generate compare --perturb 1065353216 1 > out/compare_ulp.txt
python3 - out/compare.txt out/compare_ulp.txt <<'PY'
import sys
from fractions import Fraction as F
a = [l.split() for l in open(sys.argv[1]) if not l.startswith("#")]
b = [l.split() for l in open(sys.argv[2]) if not l.startswith("#")]
diff = [(p, q) for p, q in zip(a, b) if p != q]
if len(a) != len(b) or len(diff) != 1 or diff[0][0][0] != "0x3f800000":
    sys.exit(f"expected exactly the line of x = 0x3f800000 to change, got {len(diff)} changed lines")
(x, z, lo, up), (_, z2, lo2, up2) = diff[0]
# The bracket must move by one ulp, within 1 %: disjoint from the old one, and neither more nor
# less (a wrong ulp(z), half or double, would move it by 2 or 0.5).
shift_lo, shift_up = F(lo2) - F(lo), F(up2) - F(up)
if int(z2, 16) != int(z, 16) + 1 or not F(lo2) > F(up) \
        or not all(F(99, 100) <= s <= F(101, 100) for s in (shift_lo, shift_up)):
    sys.exit(f"the perturbed bracket [{lo2}, {up2}] is not [{lo}, {up}] moved by one ulp")
print(f"x = {x}: result {z} -> {z2}, signed error bracket [{lo}, {up}] -> [{lo2}, {up2}], disjoint")
PY
python3 "$tc" set "$rec" control.ulp "disjoint"

step "negative control: a result 12 units in the last place farther from e^x is refuted by the bound"
at=$(sed -n 's/^# relative error: .* at x = \(0x[0-9a-f]*\) ([a-z]* e^x)$/\1/p' out/compare.txt)
side=$(sed -n 's/^# relative error: .* at x = 0x[0-9a-f]* (\([a-z]*\) e^x)$/\1/p' out/compare.txt)
case "$side" in
  above) delta=12 ;;
  below) delta=-12 ;;
  *) echo "the result with the largest error lies $side the enclosure; no direction is away from e^x" >&2; exit 1 ;;
esac
total=$(sed -n 's/^# measured: [0-9]* of \([0-9]*\)$/\1/p' out/compare.txt)
set +e
lake exe generate compare --perturb "$((at))" "$delta" > out/compare_bound.txt
rc=$?
set -e
tail -n 6 out/compare_bound.txt
if [ "$rc" -ne 1 ] || ! grep -qxF "# proven bound 6u: $((total - 1)) confirmed, 1 refuted, 0 undecided" out/compare_bound.txt; then
  echo "the result moved by $delta units at x = $at was not refuted (exit code $rc)" >&2
  exit 1
fi
python3 "$tc" set "$rec" control.bound "1 refuted"
echo "x = $at: the result moved by $delta units in the last place is refuted (exit code 1)"

step "negative control: the edge of the bound at the input with the largest error, against Python"
# The result moved by d = 0..16 units away from e^x: the comparison must confirm every d below
# some D >= 1 and refute every d from D on, and agree on each d with |z - e^x| <= 6 u e^x computed
# independently with e^x to 60 digits (Python's decimal module).
lake exe generate edge "$((at))" > out/edge.txt
python3 - out/edge.txt "$((at))" <<'PY'
import struct, sys
from decimal import Decimal, getcontext
getcontext().prec = 60
lines = [l.split() for l in open(sys.argv[1]) if not l.startswith("#")]
def value(bits):
    return Decimal(struct.unpack("<f", struct.pack("<I", bits))[0])
x = value(int(sys.argv[2]))
e = x.exp()
bound = 6 * e / Decimal(2 ** 24)
verdicts = []
for d, bits, within, outside in lines:
    err = abs(value(int(bits)) - e)
    if abs(err - bound) < bound * Decimal(10) ** -30:
        sys.exit(f"d = {d}: too close to the bound for 60 digits")
    py_within = err <= bound
    if (within, outside) != (str(py_within).lower(), str(not py_within).lower()):
        sys.exit(f"d = {d}: the comparison says within={within} outside={outside}, Python {py_within}")
    verdicts.append(py_within)
if len(verdicts) != 17:
    sys.exit(f"expected 17 displacements, got {len(verdicts)}")
D = verdicts.index(False) if False in verdicts else None
if D is None or D < 1 or any(verdicts[D:]) or not all(verdicts[:D]):
    sys.exit(f"no edge D >= 1 with every d < D confirmed and every d >= D refuted: {verdicts}")
print(f"edge: {D - 1} units confirmed, {D} units refuted, as Python computes")
PY
python3 "$tc" set "$rec" control.edge "agrees"

if [ "$exhaustive" = 1 ]; then
  step "the binary32 program against the reference on the sample and every input of the binade [1, 2)"
  # Without MALLOC_ARENA_MAX=2, which is set above for the memory bounds of the Lean builds: no
  # bound applies to this step, and its tasks allocate big integers on every core, which two
  # arenas make them wait for. Measured twice each, alternately, on a 4-core x86_64 Linux
  # machine shared with other builds: 787 s and 1062 s of wall time with the variable (199 s
  # and 657 s of system time), 397 s and 309 s without it (8 s and 4 s); the same output, and a
  # peak resident memory of 160 to 166 MiB, either way.
  env -u MALLOC_ARENA_MAX lake exe generate compare --sweep > out/compare_sweep.txt
  tail -n 6 out/compare_sweep.txt
  summary out/compare_sweep.txt sweep
fi

step "tested claims: the manifest states what the checks above observed"
python3 "$tc" verify "$rec" tested-claims.txt out/manifest.json
# Teeth: the manifest with a wrong count of the pseudo-random inputs must fail.
n=$(python3 -c 'import json,sys; print(json.load(open(sys.argv[1]))["compare.random"])' "$rec")
python3 "$tc" teeth "$rec" tested-claims.txt out/manifest.json sampled_agreement \
  "and $n pseudo-random inputs" "and $((n + 1)) pseudo-random inputs"

current=""
echo "All reference-realization checks passed."
