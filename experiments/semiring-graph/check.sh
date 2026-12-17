#!/usr/bin/env bash
# Run the checks of the semiring-graph experiment.
# Exit code 0 means every check passed. On the first failure, print which check failed
# and exit with a nonzero code.
#
# Steps: evident-std and the shared evidentc library each on its own; the proofs and the
# generator (Lean core, evidentc and experiments/certifying-bfs, no mathlib, every Lean process
# under a bound of 3 GiB of resident memory); no native_decide; the axioms of the theorems. Then:
# the vectors, counts and manifest of the generator (one pass); the Python oracle on every field
# of every case; copies of the vectors with one entry changed and with one inf made finite must
# fail it; the hand-written Rust realizations and the BFS and checker of certifying-bfs against
# the Lean rows, with 0 mismatches; each Rust variant with one fault must differ somewhere; a
# small run of the timing program (bench.rs, no time threshold). Last, tested claims: the
# manifest must state what these checks observed and the committed record of measure.sh
# (records/timing.json), and copies with a wrong count and a wrong time must fail. The times
# themselves are measured by hand (measure.sh), not here.
#
# Usage: bash experiments/semiring-graph/check.sh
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

for tool in lake python3 rustc; do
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
python3 -I ../../scripts/check-axioms.py check --count 60 <<<"$axioms"

step "generation (vectors, stats, manifest, in one pass)"
lake exe generate out out
for f in out/vectors.txt out/stats.txt out/manifest.json; do
  [ -s "$f" ] || { echo "generated file is empty: $f" >&2; exit 1; }
done
python3 -c 'import json, sys; json.load(open(sys.argv[1]))' out/manifest.json
cat out/stats.txt
for k in cases vertices edges; do
  python3 "$tc" grab "$rec" "lean.$k" out/stats.txt "^$k: ([0-9]+)$"
done
python3 "$tc" grab "$rec" lean.small out/stats.txt '^cases with n <= 4 and k <= 4: ([0-9]+)$'
python3 "$tc" grab "$rec" lean.agree out/stats.txt '^coo, csr equal to exact and jacobi equal to atmost: ([0-9]+) of'
python3 "$tc" grab "$rec" lean.accepted out/stats.txt '^bfs certificates accepted: ([0-9]+) of'
python3 "$tc" grab "$rec" lean.satdiff out/stats.txt '^sat entries decoding to another value than atmost: ([0-9]+) of'
python3 "$tc" grab "$rec" lean.entries out/stats.txt '^sat entries decoding to another value than atmost: [0-9]+ of ([0-9]+)$'
python3 "$tc" grab "$rec" lean.wrapdiff out/stats.txt '^wrap entries decoding to another value than atmost: ([0-9]+) of'
python3 "$tc" grab "$rec" lean.inplace-equal out/stats.txt '^inplace equal to atmost at k = n - 1: ([0-9]+) of'
python3 "$tc" grab "$rec" lean.inplace-full out/stats.txt '^inplace equal to atmost at k = n - 1: [0-9]+ of ([0-9]+)$'
cases=$(sed -n 's/^cases: \([0-9]*\)$/\1/p' out/stats.txt)
grep -q "^coo, csr equal to exact and jacobi equal to atmost: $cases of $cases$" out/stats.txt \
  || { echo "a sparse or traversal row differs from the dense one" >&2; exit 1; }
grep -q "^bfs certificates accepted: $cases of $cases$" out/stats.txt \
  || { echo "the Lean checker rejected a certificate of the Lean BFS" >&2; exit 1; }

step "Python oracle: every field of every case"
python3 -I check_vectors.py out/vectors.txt | tee out/check_vectors.log
python3 "$tc" grab "$rec" py.cases out/check_vectors.log '^cases: ([0-9]+)$'
python3 "$tc" grab "$rec" py.mismatched out/check_vectors.log '^mismatched fields: ([0-9]+)$'
# The oracle's own counts are recorded under the Lean keys: a different value fails.
python3 "$tc" grab "$rec" lean.small out/check_vectors.log '^cases enumerated by walks \(n <= 4, k <= 4\): ([0-9]+)$'
python3 "$tc" grab "$rec" lean.satdiff out/check_vectors.log '^sat entries decoding to another value than atmost: ([0-9]+) of'
python3 "$tc" grab "$rec" lean.wrapdiff out/check_vectors.log '^wrap entries decoding to another value than atmost: ([0-9]+) of'
python3 "$tc" grab "$rec" lean.inplace-equal out/check_vectors.log '^inplace equal to atmost at k = n - 1: ([0-9]+) of'
python3 "$tc" grab "$rec" py.cases out/check_vectors.log '^counts compared with the formulas: ([0-9]+) cases'
python3 "$tc" grab "$rec" lean.small out/check_vectors.log '^counts compared with the formulas: [0-9]+ cases, dense and matrix-power counts on ([0-9]+)$'

step "negative controls: copies of the vectors with one entry changed fail the oracle"
# The first finite exact entry of the first case with n >= 2, plus one; and the first inf entry
# of an atmost row made 0.
awk '!done && $1 == "case" && $4 >= 2 && match($0, / exact=[0-9]+/) {
       v = substr($0, RSTART + 7, RLENGTH - 7); $0 = substr($0, 1, RSTART + 6) (v + 1) substr($0, RSTART + RLENGTH); done = 1 }
     { print }' out/vectors.txt > out/vectors-changed.txt
awk '!done && $1 == "case" && match($0, / atmost=inf/) {
       $0 = substr($0, 1, RSTART + 7) "0" substr($0, RSTART + RLENGTH); done = 1 }
     { print }' out/vectors.txt > out/vectors-inf.txt
for copy in changed inf; do
  if cmp -s out/vectors.txt "out/vectors-$copy.txt"; then
    echo "the copy $copy of the vectors is not changed" >&2; exit 1
  fi
  set +e
  python3 -I check_vectors.py "out/vectors-$copy.txt" > "out/vectors-$copy.log" 2>&1
  copy_status=$?
  set -e
  [ "$copy_status" = 1 ] || { echo "the copy $copy passed the oracle (exit $copy_status)" >&2; exit 1; }
  grep -q '^mismatched fields: 1$' "out/vectors-$copy.log" \
    || { cat "out/vectors-$copy.log" >&2; echo "the copy $copy failed for another reason" >&2; exit 1; }
  grep -m1 '^line ' "out/vectors-$copy.log"
done

step "the hand-written Rust realizations and the BFS of certifying-bfs against the Lean rows"
# The libraries are built with overflow checks as well as the harness: a plain function of a
# library built with -O alone has none, whatever the harness is built with.
rustc --edition=2021 --crate-type lib -Dwarnings -O -C overflow-checks=on ../certifying-bfs/bfs_cert.rs -o out/libbfs_cert.rlib
rustc --edition=2021 --crate-type lib -Dwarnings -O -C overflow-checks=on semiring_graph.rs -o out/libsemiring_graph.rlib
bash ../../scripts/check-generated.sh harness vectors_cpu.rs -o out/vectors_cpu \
  --extern bfs_cert=out/libbfs_cert.rlib --extern semiring_graph=out/libsemiring_graph.rlib
python3 "$tc" set "$rec" rustc "$(rustc --version | cut -d' ' -f2)"
python3 "$tc" set "$rec" host "$(uname -m) $(uname -s)"
./out/vectors_cpu out/vectors.txt | tee out/vectors_cpu.log
python3 "$tc" grab "$rec" rust.cases out/vectors_cpu.log '^cases: ([0-9]+), mismatched cases: [0-9]+$'
python3 "$tc" grab "$rec" rust.mismatched out/vectors_cpu.log '^cases: [0-9]+, mismatched cases: ([0-9]+)$'

step "negative controls: each Rust variant with one fault differs from the Lean rows somewhere"
rm -f out/mutants.log
for m in csr-rowptr-shift sat-no-overflow-test jacobi-in-place; do
  ./out/vectors_cpu out/vectors.txt --mutant "$m" | tee -a out/mutants.log
done
python3 "$tc" grab-all "$rec" mutant. out/mutants.log \
  '^mutant (?P<key>[a-z-]+): differs in (?P<cases>[1-9][0-9]*) of [0-9]+ cases$'

step "the timing program runs on a small graph (no time threshold; times: measure.sh)"
rustc --edition=2021 -Dwarnings -C opt-level=3 bench.rs --extern bfs_cert=out/libbfs_cert.rlib \
  --extern semiring_graph=out/libsemiring_graph.rlib -o out/bench
./out/bench 3 --small > out/bench-small.json
python3 -c 'import json, sys; json.load(open(sys.argv[1]))' out/bench-small.json
echo "the timing program ran on n = 64 and its five results agreed"

step "tested claims: the manifest states what the checks above and records/timing.json observed"
python3 "$tc" verify "$rec" tested-claims.txt out/manifest.json
python3 "$tc" teeth "$rec" tested-claims.txt out/manifest.json rust_agrees \
  "(0 mismatched)" "(1 mismatched)"
python3 "$tc" teeth "$rec" tested-claims.txt out/manifest.json lean_vectors \
  "on $cases cases" "on $((cases - 1)) cases"
dense=$(python3 -c 'import json; print(json.load(open("records/timing.json"))["minplus_dense.median"])')
python3 "$tc" teeth "$rec" tested-claims.txt out/manifest.json timing_t2 \
  "median $dense," "median 0.01,"

current=""
echo "All semiring-graph checks passed."
