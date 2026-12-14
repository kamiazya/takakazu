#!/usr/bin/env bash
# Run the checks of the semiring-lfp experiment.
# Exit code 0 means every check passed. On the first failure, print which check failed
# and exit with a nonzero code.
#
# Steps: evident-std and the shared evidentc library each on its own; the proofs and the
# generator (Lean core, evidentc, experiments/semiring-graph with experiments/certifying-bfs, and
# experiments/reachability-lfp; no mathlib; every Lean process under a bound of 3 GiB of resident
# memory); no native_decide; the axioms of the theorems. Then: the vectors, counts and manifest
# of the generator (one pass); the Python oracle on every line; a copy of the vectors with one
# entry flipped must fail it on that line. Last, tested claims: the manifest must state what
# these checks observed, and a copy with a wrong count must fail.
#
# Usage: bash experiments/semiring-lfp/check.sh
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

step "lake build (checks the proofs, builds the generator), every process under $((rss_kib / 1048576)) GiB of resident memory"
$lean_mem "$rss_kib" --vm-kib "$vm_kib" -- lake build

step "no native_decide in the sources"
if grep -rn "native_decide" --include='*.lean' --exclude-dir=.lake .; then
  echo "native_decide is not allowed (the kernel must decide concrete statements)" >&2
  exit 1
fi

step "axioms of the theorems"
axioms=$($lean_mem "$rss_kib" --vm-kib "$vm_kib" -- lake env lean Axioms.lean)
echo "$axioms"
# --count is the number of `#print axioms` lines of Axioms.lean. No proof here may trust the
# compiler (Lean.ofReduceBool).
python3 -I ../../scripts/check-axioms.py check --count 14 <<<"$axioms"

step "generation (vectors, stats, manifest, in one pass)"
lake exe generate out out
for f in out/vectors.txt out/stats.txt out/manifest.json; do
  [ -s "$f" ] || { echo "generated file is empty: $f" >&2; exit 1; }
done
python3 -c 'import json, sys; json.load(open(sys.argv[1]))' out/manifest.json
cat out/stats.txt
python3 "$tc" grab "$rec" lean.lines out/stats.txt '^lines: ([0-9]+)$'
python3 "$tc" grab "$rec" lean.agree out/stats.txt '^agree: ([0-9]+) of'
python3 "$tc" grab "$rec" lean.trues out/stats.txt '^true entries: ([0-9]+)$'
python3 "$tc" grab "$rec" lean.at-n out/stats.txt '^lines with v = n: ([0-9]+)$'
python3 "$tc" grab "$rec" lean.direct out/stats.txt '^direct: ([0-9]+)$'
lines=$(sed -n 's/^lines: \([0-9]*\)$/\1/p' out/stats.txt)
grep -q "^agree: $lines of $lines$" out/stats.txt \
  || { echo "the two evaluations differ on some line" >&2; exit 1; }

step "Python oracle: every line"
python3 -I check_vectors.py out/vectors.txt | tee out/check_vectors.log
python3 "$tc" grab "$rec" py.lines out/check_vectors.log '^lines: ([0-9]+)$'
python3 "$tc" grab "$rec" py.mismatched out/check_vectors.log '^mismatched lines: ([0-9]+)$'
# The oracle's own counts are recorded under the Lean keys: a different value fails.
python3 "$tc" grab "$rec" lean.lines out/check_vectors.log '^lines: ([0-9]+)$'
python3 "$tc" grab "$rec" lean.trues out/check_vectors.log '^true entries: ([0-9]+)$'
python3 "$tc" grab "$rec" lean.at-n out/check_vectors.log '^lines with v = n: ([0-9]+)$'

step "negative control: a copy of the vectors with one entry flipped fails the oracle on that line"
# The atmost entry of the first line with v = n and n >= 2.
awk '!done && $1 == "vec" && $4 >= 2 && $7 == $4 { sub(/atmost=0/, "atmost=1"); n = NR; done = 1 }
     { print }
     END { print n > "out/vectors-flipped.line" }' out/vectors.txt > out/vectors-flipped.txt
if cmp -s out/vectors.txt out/vectors-flipped.txt; then
  echo "the copy of the vectors is not changed" >&2; exit 1
fi
set +e
python3 -I check_vectors.py out/vectors-flipped.txt > out/vectors-flipped.log 2>&1
copy_status=$?
set -e
[ "$copy_status" = 1 ] || { echo "the flipped copy passed the oracle (exit $copy_status)" >&2; exit 1; }
flipped=$(cat out/vectors-flipped.line)
grep -q '^mismatched lines: 1$' out/vectors-flipped.log && grep -q "^line $flipped: " out/vectors-flipped.log \
  || { cat out/vectors-flipped.log >&2; echo "the flipped copy failed for another reason" >&2; exit 1; }
grep -m1 '^line ' out/vectors-flipped.log

step "tested claims: the manifest states what the checks above observed"
python3 "$tc" verify "$rec" tested-claims.txt out/manifest.json
python3 "$tc" teeth "$rec" tested-claims.txt out/manifest.json lean_vectors \
  "on $lines lines" "on $((lines - 1)) lines"

current=""
echo "All semiring-lfp checks passed."
