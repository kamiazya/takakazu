#!/usr/bin/env bash
# Run the checks of the lsi-witness experiment.
# Exit code 0 means every check passed. On the first failure, print which check failed
# and exit with a nonzero code.
#
# Steps: evident-std and the shared evidentc library each on its own; the proofs, the
# controls decided by the kernel and the generator (Lean core, evidentc and
# experiments/ntt-convolution, which requires experiments/modular-arithmetic; every Lean process
# under a bound of 3 GiB of resident memory); no native_decide; the axioms of the theorems (none
# may trust Lean.ofReduceBool), and every theorem that a proven claim of the manifest names must
# be among them. Then: the vectors, counts and manifest of the generator; the verdicts against
# an oracle on Python integers that shares nothing with the generator (check_vectors.py: its own
# evaluator, the double-loop cyclic convolution, pow-based transforms, and random sampling of
# the unknown verdicts), whose counts must equal the generator's; a copy of the vectors with one
# impulse response changed, which must fail with exactly that line reported; the vectors of
# three mutated checkers, each of which must make the oracle fail. Last, tested claims: the
# manifest must state what these checks observed (out/tested-claims.json), by
# scripts/tested-claims.py verify with the rules in tested-claims.txt; a copy with a wrong
# count must fail that verification.
#
# Nothing is emitted as Rust or WGSL, so no rustc or naga step runs.
#
# Usage: bash experiments/lsi-witness/check.sh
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

step "lake build (checks the proofs and the controls, builds the generator), every process under $((rss_kib / 1048576)) GiB of resident memory"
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
# compiler (Lean.ofReduceBool).
python3 -I ../../scripts/check-axioms.py check --count 47 <<<"$axioms"

step "generation (vectors, stats, manifest)"
lake exe generate vectors > out/vectors.txt
lake exe generate stats > out/stats.txt
lake exe generate manifest > out/manifest.json
for f in out/vectors.txt out/stats.txt out/manifest.json; do
  [ -s "$f" ] || { echo "generated file is empty: $f" >&2; exit 1; }
done
python3 -c 'import json, sys; json.load(open(sys.argv[1]))' out/manifest.json
cat out/stats.txt

step "every theorem named by a proven claim is listed in Axioms.lean"
python3 - out/manifest.json Axioms.lean <<'PY'
import json, re, sys
manifest, axioms = sys.argv[1:]
listed = set(re.findall(r"^#print axioms (\S+)$", open(axioms).read(), re.M))
missing, named = [], 0
for c in json.load(open(manifest))["claims"]:
    if c["status"] != "proven":
        continue
    for name in re.findall(r"((?:LsiWitness|NttConvolution)\.[A-Za-z0-9_.?]+?)(?=[,; )]|$)", c["evidence"]):
        named += 1
        if name not in listed:
            missing.append(name)
if missing or named == 0:
    sys.exit(f"theorems named by proven claims but not in Axioms.lean: {missing} (named: {named})")
print(f"theorems named by proven claims, all in Axioms.lean: {named}")
PY

step "the verdicts against the oracle on Python integers (own evaluator, double-loop convolution, pow-based transforms)"
python3 -I check_vectors.py out/vectors.txt | tee out/oracle.log
python3 "$tc" grab "$rec" oracle.total out/oracle.log '^oracle: ([0-9]+) operators,'
for kind in lsi notLinear notShiftInvariant unknown; do
  python3 "$tc" grab "$rec" "oracle.$kind" out/oracle.log "^oracle: [0-9]+ operators, .*\\b$kind ([0-9]+)(,|\$)"
done
python3 "$tc" grab "$rec" oracle.fragment out/oracle.log '^oracle fragment: ([0-9]+) operators'
python3 "$tc" grab "$rec" oracle.route out/oracle.log '^oracle transform route: ([0-9]+) lsi verdicts'
python3 "$tc" grab "$rec" oracle.unknown-refuted out/oracle.log '^oracle unknown: [0-9]+, refuted by sampling ([0-9]+),'
python3 "$tc" grab "$rec" oracle.unknown-open out/oracle.log '^oracle unknown: [0-9]+, refuted by sampling [0-9]+, not refuted ([0-9]+)$'
python3 "$tc" grab "$rec" oracle.failed out/oracle.log '^oracle: ([0-9]+) failed lines$'
# The oracle's counts of the verdicts are the generator's.
gen=$(sed -n 's/^verdicts: \(.*\)$/\1/p' out/stats.txt)
grep -qF "unknown" <<<"$gen" && grep -qF ", $gen" out/oracle.log \
  || { echo "the oracle's counts differ from the generator's: $gen" >&2; exit 1; }

step "negative control: the oracle rejects a copy of the vectors with one impulse response changed, and reports exactly that line"
line=$(python3 - out/vectors.txt out/vectors_changed.txt <<'PY'
import sys
src, dst = sys.argv[1:]
lines = open(src).read().split("\n")
for i, l in enumerate(lines):
    head, op, verdict = l.split("|")
    toks = verdict.split()
    if toks[0] == "lsi" and head.split()[1].startswith("random-"):
        m = int(head.split()[3])
        toks[2] = str((int(toks[2]) + 1) % m)
        lines[i] = "|".join([head, op, " " + " ".join(toks)])
        open(dst, "w").write("\n".join(lines))
        print(i + 1)
        break
else:
    sys.exit("no lsi verdict to change")
PY
)
set +e
python3 -I check_vectors.py out/vectors_changed.txt > out/oracle_changed.log 2>&1
code=$?
set -e
if [ "$code" -ne 1 ] || [ "$(grep -c '^line ' out/oracle_changed.log)" -ne 1 ] \
  || ! grep -q "^line $line: lsi: " out/oracle_changed.log \
  || ! grep -q '^oracle: 1 failed lines$' out/oracle_changed.log; then
  cat out/oracle_changed.log >&2
  echo "oracle control: exit code $code, expected 1 with exactly line $line reported" >&2
  exit 1
fi
echo "oracle control: $(grep '^line ' out/oracle_changed.log)"

step "negative control: the vectors of each mutated checker make the oracle fail"
mutants=0
for mu in drop-const zshift-cyclic unchecked-witness; do
  lake exe generate vectors --mutant "$mu" > "out/vectors_$mu.txt"
  set +e
  python3 -I check_vectors.py "out/vectors_$mu.txt" > "out/oracle_$mu.log" 2>&1
  code=$?
  set -e
  failed=$(sed -n 's/^oracle: \([0-9]*\) failed lines$/\1/p' "out/oracle_$mu.log")
  if [ "$code" -ne 1 ] || ! [[ "$failed" =~ ^[1-9][0-9]*$ ]]; then
    tail -5 "out/oracle_$mu.log" >&2
    echo "mutant $mu: exit code $code, expected 1 with failed lines" >&2
    exit 1
  fi
  mutants=$((mutants + 1))
  echo "mutant $mu: $failed failed lines, first: $(grep -m1 '^line ' "out/oracle_$mu.log")"
done
[ "$mutants" -eq 3 ] || { echo "expected 3 mutants, ran $mutants" >&2; exit 1; }
python3 "$tc" set "$rec" mutants.count "$mutants"

step "tested claims: the manifest states what the checks above observed"
python3 "$tc" verify "$rec" tested-claims.txt out/manifest.json
# Teeth: the manifest with a wrong count of the operators must fail.
total=$(sed -n 's/^oracle: \([0-9]*\) operators,.*/\1/p' out/oracle.log)
python3 "$tc" teeth "$rec" tested-claims.txt out/manifest.json oracle_matches_vectors \
  "on the $total operators" "on the $((total + 1)) operators"

current=""
echo "All lsi-witness checks passed."
