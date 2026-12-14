#!/usr/bin/env bash
# Run the checks of the finite-graphs experiment.
# Exit code 0 means every check passed. On the first failure, print which check failed
# and exit with a nonzero code.
#
# Steps: evident-std and the shared evidentc library each on its own; the proofs and the
# generator (Lean core, evidentc, experiments/certifying-bfs and experiments/semiring-graph, no
# mathlib, every Lean process under a bound of 3 GiB of resident memory); the boundary of the
# package (no mathlib in its manifest, no `import Mathlib`, nothing `noncomputable`); no
# native_decide; the axioms of the theorems (none may trust Lean.ofReduceBool); the vectors and
# the manifest (`lake exe generate`); the independent Python oracle on the vectors
# (check_vectors.py) and its negative control (a copy with one field changed must give exactly
# one mismatch); last, the tested claims of the manifest against what these checks observed
# (scripts/tested-claims.py verify), and a copy of the manifest with a wrong count must fail.
#
# Usage: bash experiments/finite-graphs/check.sh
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

step "the boundary: no mathlib, no import of Mathlib, nothing noncomputable"
if grep -q '"mathlib"' lake-manifest.json; then
  echo "lake-manifest.json requires mathlib; the executable model must not" >&2
  exit 1
fi
# A declaration or section marked noncomputable starts its line with the keyword (after
# modifiers); the word in a comment does not.
if grep -rnE "^import Mathlib|^[[:space:]]*((private|protected|@\[[^]]*\])[[:space:]]+)*noncomputable[[:space:]]" \
    --include='*.lean' --exclude-dir=.lake .; then
  echo "the executable model must not import mathlib or define anything noncomputable" >&2
  exit 1
fi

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
python3 -I ../../scripts/check-axioms.py check --count 85 <<<"$axioms"

step "vectors and manifest (lake exe generate)"
lake exe generate vectors > out/vectors.txt
lake exe generate manifest > out/manifest.json
for f in out/vectors.txt out/manifest.json; do
  [ -s "$f" ] || { echo "generated file is empty: $f" >&2; exit 1; }
done
python3 -c 'import json, sys; json.load(open(sys.argv[1]))' out/manifest.json
v=out/vectors.txt
for key in raw raw-valid families simple umulti relabel lines; do
  python3 "$tc" grab "$rec" "lean.$key" "$v" "^summary $key ([0-9]+)\$"
done

step "the Python oracle on the vectors (check_vectors.py)"
python3 -I check_vectors.py "$v" | tee out/check_vectors.log
python3 "$tc" grab "$rec" py.lines out/check_vectors.log '^vector lines checked against Python: ([0-9]+)$'
python3 "$tc" grab "$rec" py.fields out/check_vectors.log '^fields compared: ([0-9]+)$'
python3 "$tc" grab "$rec" py.pairs out/check_vectors.log '^pairs compared between BFS and walk enumeration: ([0-9]+)$'
python3 "$tc" grab "$rec" py.mismatches out/check_vectors.log '^mismatches ([0-9]+)$'

step "the oracle has teeth: a copy of the vectors with one field changed gives exactly one mismatch"
# The first adjacency digit of the first valid raw input with a vertex, flipped.
awk 'done == 0 && $1 == "d" && $3 >= 1 && / valid=1 / { for (i = 1; i <= NF; i++) if ($i ~ /^adj=/) { c = substr($i, 5, 1); $i = "adj=" (1 - c) substr($i, 6); break }; done = 1 } { print }' \
  "$v" > out/vectors-changed.txt
if cmp -s "$v" out/vectors-changed.txt; then
  echo "the copy of the vectors is not changed" >&2
  exit 1
fi
if python3 -I check_vectors.py out/vectors-changed.txt > out/check_vectors-changed.log; then
  echo "check_vectors.py accepted the vectors with a changed field" >&2
  exit 1
fi
grep -q '^mismatches 1$' out/check_vectors-changed.log || {
  cat out/check_vectors-changed.log >&2
  echo "expected exactly one mismatch" >&2
  exit 1
}
grep -m1 '^line ' out/check_vectors-changed.log
python3 "$tc" set "$rec" teeth.mismatches 1

step "tested claims: the manifest states what the checks above observed"
python3 "$tc" verify "$rec" tested-claims.txt out/manifest.json
# Teeth: the manifest with a wrong count of the vector lines that Python checked must fail.
n=$(python3 -c 'import json,sys; print(json.load(open(sys.argv[1]))["py.lines"])' "$rec")
python3 "$tc" teeth "$rec" tested-claims.txt out/manifest.json python_oracle \
  "on the $n vector lines" "on the $((n + 1)) vector lines"

current=""
echo "All finite-graphs checks passed."
