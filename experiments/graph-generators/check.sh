#!/usr/bin/env bash
# Run the checks of the graph-generators experiment.
# Exit code 0 means every check passed. On the first failure, print which check failed
# and exit with a nonzero code.
#
# Steps: evident-std and the shared evidentc library each on its own; the proofs (Lean core
# for the library, evidentc for the generator's manifest, no mathlib, every Lean process under
# a bound of 3 GiB of resident memory); no native_decide; the axioms of the theorems (none may
# trust Lean.ofReduceBool); the vectors and the manifest (`lake exe generate`); the
# independent Python oracle on the vectors (check_vectors.py) and its negative control (a copy
# with one class bit changed must give exactly one mismatch); the negative controls of the
# generators (each mutated generator must give graphs outside its family) and of the coverage
# counter (without one dimension it must report fewer classes); the classifier on graph lines
# made from the vectors; the consistency of the committed record of the coverage of the
# certifying-bfs graphs (measured by hand with measure-bfs-coverage.sh, not here); last, the
# tested claims of the manifest against what these checks observed and that record
# (scripts/tested-claims.py verify), and a copy of the manifest with a wrong count must fail.
#
# Usage: bash experiments/graph-generators/check.sh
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
# compiler (Lean.ofReduceBool).
python3 -I ../../scripts/check-axioms.py check --count 54 <<<"$axioms"

step "vectors and manifest (lake exe generate)"
lake exe generate vectors > out/vectors.txt
lake exe generate manifest > out/manifest.json
for f in out/vectors.txt out/manifest.json; do
  [ -s "$f" ] || { echo "generated file is empty: $f" >&2; exit 1; }
done
v=out/vectors.txt
for key in valid class-directed nothing unsatisfied classes-witnessed distinct-classes \
    distinct-classes-without-repeated malformed malformed-accepted shrunk; do
  python3 "$tc" grab "$rec" "lean.$key" "$v" "^summary $key ([0-9]+)\$"
done
for m in connected-drop-last-tree-edge dag-drawn-order; do
  python3 "$tc" grab "$rec" "lean.mutant.$m.total" "$v" "^summary mutant $m ([0-9]+) [0-9]+\$"
  python3 "$tc" grab "$rec" "lean.mutant.$m.rejected" "$v" "^summary mutant $m [0-9]+ ([0-9]+)\$"
done
python3 "$tc" grab "$rec" lean.removals "$v" '^summary edge-removals ([0-9]+) [0-9]+$'
python3 "$tc" grab "$rec" lean.disconnecting "$v" '^summary edge-removals [0-9]+ ([0-9]+)$'
for name in all connected disconnected acyclic cyclic self-loop repeated isolated tree-like; do
  python3 "$tc" grab "$rec" "enum.$name" "$v" "^enum $name ([0-9]+)\$"
done
python3 "$tc" set "$rec" shrink.to2 "$(grep -c -- '-> 2 ' "$v")"
python3 "$tc" set "$rec" shrink.to3 "$(grep -c -- '-> 3 ' "$v")"

step "the Python oracle on the vectors (check_vectors.py)"
python3 -I check_vectors.py "$v" | tee out/check_vectors.log
python3 "$tc" grab "$rec" python.lines out/check_vectors.log '^vector lines checked against Python: ([0-9]+)$'
python3 "$tc" grab "$rec" python.mismatches out/check_vectors.log '^mismatches ([0-9]+)$'
python3 "$tc" grab "$rec" python.classes out/check_vectors.log '^distinct classes of the valid graphs: ([0-9]+),'

step "the oracle has teeth: a copy of the vectors with one class bit changed gives exactly one mismatch"
# The connectivity bit of the first valid graph, flipped.
awk 'done == 0 && $1 == "valid" { for (i = 1; i <= NF; i++) if ($i == "class") { $(i + 2) = 1 - $(i + 2); break }; done = 1 } { print }' \
  "$v" > out/vectors-flipped.txt
if python3 -I check_vectors.py out/vectors-flipped.txt > out/check_vectors-flipped.log; then
  echo "check_vectors.py accepted the vectors with a changed class bit" >&2
  exit 1
fi
grep -q '^mismatches 1$' out/check_vectors-flipped.log || {
  cat out/check_vectors-flipped.log >&2
  echo "expected exactly one mismatch" >&2
  exit 1
}
python3 "$tc" set "$rec" teeth.mismatches 1

step "negative controls: the mutated generators leave their family, the reduced counter reports fewer classes"
for m in connected-drop-last-tree-edge dag-drawn-order; do
  rejected=$(sed -n "s/^summary mutant $m [0-9]* //p" "$v")
  [ "$rejected" -gt 0 ] || { echo "the control $m gave no graph outside its family" >&2; exit 1; }
done
full=$(sed -n 's/^summary distinct-classes //p' "$v")
reduced=$(sed -n 's/^summary distinct-classes-without-repeated //p' "$v")
[ "$reduced" -lt "$full" ] || { echo "the counter without a dimension reports $reduced classes, not fewer than $full" >&2; exit 1; }

step "the classifier on graph lines made from the vectors"
# One graph line per valid or malformed vector line, named by its line number.
awk '$1 == "valid" || $1 == "malformed" { line = "graph " NR; for (i = ($1 == "valid" ? 5 : 4); i <= NF && $i != "class"; i++) line = line " " $i; print line }' \
  "$v" > out/classify-input.txt
lake exe generate classify out/classify-input.txt > out/classify.txt
grep -q "^summary malformed $(sed -n 's/^summary malformed //p' "$v")\$" out/classify.txt
grep -q "^summary classes-covered $(sed -n 's/^summary classes-covered //p' "$v")\$" out/classify.txt
# Every class the classifier prints for a valid graph is the class of its vector line.
awk '$1 == "valid" { c = ""; for (i = 1; i <= NF; i++) if ($i == "class") { c = $(i+1) " " $(i+2) " " $(i+3) " " $(i+4) " " $(i+5) " " $(i+6) }; print "class " NR " 1 " c }' \
  "$v" > out/classify-expected.txt
grep '^class [0-9]* 1 ' out/classify.txt | diff - out/classify-expected.txt

step "the committed record of the coverage of the certifying-bfs graphs is consistent"
python3 -I coverage_record.py check records/certifying-bfs.json

step "tested claims: the manifest states what the checks above and the record observed"
python3 "$tc" verify "$rec" tested-claims.txt out/manifest.json
# Teeth: the manifest with a wrong count of the vector lines that Python checked must fail.
n=$(python3 -c 'import json,sys; print(json.load(open(sys.argv[1]))["python.lines"])' "$rec")
python3 "$tc" teeth "$rec" tested-claims.txt out/manifest.json python_oracle \
  "on the $n vector lines" "on the $((n + 1)) vector lines"

current=""
echo "All graph-generators checks passed."
