#!/usr/bin/env bash
# Run the checks of the certifying-bfs experiment.
# Exit code 0 means every check passed. On the first failure, print which check failed
# and exit with a nonzero code.
#
# Steps: evident-std and the shared evidentc library each on its own; the proofs and the
# generator (Lean core and evidentc, no mathlib, every Lean process under a bound of 3 GiB of
# resident memory); no native_decide; the axioms of the theorems (none may trust
# Lean.ofReduceBool). Then: the vectors, counts and manifest of the generator; the Python oracle
# (its own BFS and hashlib) on the honest certificates and the digests; the hand-written Rust
# checker and BFS (bfs_cert.rs, vectors_cpu.rs) against the Lean verdicts, with 0 mismatches and
# every control rejected; the binding digest of the example graph equal in Lean, Python and Rust;
# a copy of the vectors with one verdict flipped must fail; each variant of the Rust checker with
# one condition left out must be detected; a small run of the timing program (bench.rs, no time
# threshold). Last, tested claims: the manifest must state what these checks observed and the
# committed record of measure.py (records/timing.json), and copies with a wrong count and a wrong
# time must fail. The times themselves are measured by hand (measure.py), not here.
#
# Usage: bash experiments/certifying-bfs/check.sh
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
python3 -I ../../scripts/check-axioms.py check --count 27 <<<"$axioms"

step "generation (vectors, stats, manifest)"
lake exe generate vectors > out/vectors.txt
lake exe generate stats > out/stats.txt
lake exe generate manifest > out/manifest.json
for f in out/vectors.txt out/stats.txt out/manifest.json; do
  [ -s "$f" ] || { echo "generated file is empty: $f" >&2; exit 1; }
done
python3 -c 'import json, sys; json.load(open(sys.argv[1]))' out/manifest.json
cat out/stats.txt
for k in graphs vertices edges self-loops; do
  python3 "$tc" grab "$rec" "lean.$k" out/stats.txt "^$k: ([0-9]+)$"
done
python3 "$tc" grab "$rec" lean.repeated out/stats.txt '^repeated edges: ([0-9]+)$'
python3 "$tc" grab "$rec" lean.reached out/stats.txt '^reached vertices: ([0-9]+)$'
python3 "$tc" grab "$rec" lean.unreached out/stats.txt '^unreached vertices: ([0-9]+)$'
python3 "$tc" grab "$rec" lean.honest-accepted out/stats.txt '^honest accepted: ([0-9]+) of [0-9]+$'
python3 "$tc" grab "$rec" lean.honest out/stats.txt '^honest accepted: [0-9]+ of ([0-9]+)$'
python3 "$tc" grab "$rec" lean.empty-rejected out/stats.txt '^empty graph rejected: ([0-9]+)$'
python3 "$tc" grab-all "$rec" lean. out/stats.txt \
  '^control (?P<key>[a-z-]+): rejected (?P<rejected>[0-9]+) of (?P<total>[0-9]+) \(structure alone accepted (?P<core>[0-9]+)\)$'
# Every honest certificate accepted, and every control rejected wherever it applies.
honest=$(sed -n 's/^honest accepted: \([0-9]*\) of \([0-9]*\)$/\1 \2/p' out/stats.txt)
read -r acc tot <<<"$honest"
[ "$acc" = "$tot" ] || { echo "the Lean checker rejected an honest certificate" >&2; exit 1; }
if grep -E '^control ' out/stats.txt | grep -vE '^control [a-z-]+: rejected ([0-9]+) of \1 '; then
  echo "a control was accepted by the Lean checker" >&2; exit 1
fi

step "Python oracle: its own BFS and hashlib against the honest certificates and the digests"
python3 -I check_vectors.py out/vectors.txt | tee out/check_vectors.log
python3 "$tc" grab "$rec" py.honest out/check_vectors.log '^honest certificates equal to the Python oracle: ([0-9]+)$'
python3 "$tc" grab "$rec" py.cases out/check_vectors.log '^cases whose digest .*: ([0-9]+)$'

step "the hand-written Rust checker and BFS against the Lean verdicts"
rustc --edition=2021 --crate-type lib -Dwarnings -O bfs_cert.rs -o out/libbfs_cert.rlib
rustc --edition=2021 -Dwarnings -O vectors_cpu.rs --extern bfs_cert=out/libbfs_cert.rlib -o out/vectors_cpu
python3 "$tc" set "$rec" rustc "$(rustc --version | cut -d' ' -f2)"
python3 "$tc" set "$rec" host "$(uname -m) $(uname -s)"
./out/vectors_cpu out/vectors.txt | tee out/vectors_cpu.log
python3 "$tc" grab "$rec" rust.cases out/vectors_cpu.log '^cases: ([0-9]+), mismatched verdicts: [0-9]+$'
python3 "$tc" grab "$rec" rust.mismatched out/vectors_cpu.log '^cases: [0-9]+, mismatched verdicts: ([0-9]+)$'
python3 "$tc" grab "$rec" rust.honest out/vectors_cpu.log '^honest graphs: ([0-9]+), '
python3 "$tc" grab-all "$rec" rust. out/vectors_cpu.log \
  '^control (?P<key>[a-z-]+): rejected (?P<rejected>[0-9]+) of (?P<total>[0-9]+)$'

step "the binding digest of the example graph: equal in Lean (#guard in Example.lean), Python and Rust"
lean_digest=$(sed -n 's/^#guard bindingDigest g 0 = "\([0-9a-f]*\)"$/\1/p' CertifyingBfs/Example.lean)
py_digest=$(sed -n 's/^binding digest of the example graph: //p' out/check_vectors.log)
rust_digest=$(sed -n 's/^binding digest of the example graph: //p' out/vectors_cpu.log)
[ -n "$lean_digest" ] && [ "$lean_digest" = "$py_digest" ] && [ "$py_digest" = "$rust_digest" ] \
  || { echo "digests differ: Lean '$lean_digest', Python '$py_digest', Rust '$rust_digest'" >&2; exit 1; }
echo "example digest $lean_digest in Lean, Python and Rust"

step "negative control: a copy of the vectors with one verdict flipped fails the comparison"
awk '!done && /^case [0-9]+ [a-z]+ honest 1 / { $5 = 0; done = 1 } { print }' out/vectors.txt > out/vectors-flipped.txt
if cmp -s out/vectors.txt out/vectors-flipped.txt; then
  echo "the flipped copy of the vectors is not changed" >&2; exit 1
fi
set +e
./out/vectors_cpu out/vectors-flipped.txt > out/vectors-flipped.log
flipped_status=$?
set -e
[ "$flipped_status" = 1 ] || { echo "the flipped vectors passed the comparison (exit $flipped_status)" >&2; exit 1; }
grep -q '^cases: [0-9]*, mismatched verdicts: 1$' out/vectors-flipped.log \
  || { cat out/vectors-flipped.log >&2; echo "the flipped vectors failed for another reason" >&2; exit 1; }
echo "the vectors with one verdict flipped: rejected, 1 mismatched verdict"

step "negative controls: each variant of the Rust checker with one condition left out is detected"
rm -f out/mutants.log
for m in skip-parent-edge skip-edge-inequality skip-level skip-digest; do
  ./out/vectors_cpu out/vectors.txt --mutant "$m" | tee -a out/mutants.log
done
python3 "$tc" grab-all "$rec" mutant. out/mutants.log \
  '^mutant (?P<key>[a-z-]+): differs in (?P<cases>[0-9]+) of [0-9]+ cases$'

step "the timing program runs and accepts on small graphs (no time threshold; times: measure.py)"
rustc --edition=2021 -Dwarnings -O bench.rs --extern bfs_cert=out/libbfs_cert.rlib -o out/bench
./out/bench 1 --small > out/bench-small.log
[ "$(grep -c '^accepted ' out/bench-small.log)" = 4 ] \
  || { cat out/bench-small.log >&2; echo "the timing program did not accept every graph" >&2; exit 1; }
echo "4 timing graphs, 2^8 times smaller, accepted"

step "tested claims: the manifest states what the checks above and records/timing.json observed"
python3 "$tc" verify "$rec" tested-claims.txt out/manifest.json
python3 "$tc" teeth "$rec" tested-claims.txt out/manifest.json rust_checker_agrees \
  "(0 mismatched)" "(1 mismatched)"
shift_n=$(sed -n 's/^control shift: rejected \([0-9]*\) of.*/\1/p' out/vectors_cpu.log)
[[ "$shift_n" =~ ^[0-9]+$ ]] || { echo "no single count of the control shift: '$shift_n'" >&2; exit 1; }
python3 "$tc" teeth "$rec" tested-claims.txt out/manifest.json lean_vectors \
  "shift $shift_n of" "shift $((shift_n - 1)) of"
ratio=$(python3 -c 'import json; print(json.load(open("records/timing.json"))["dense.ratio_check"])')
python3 "$tc" teeth "$rec" tested-claims.txt out/manifest.json checker_cost_with_digest \
  "ratio $ratio;" "ratio 0.01;"

current=""
echo "All certifying-bfs checks passed."
