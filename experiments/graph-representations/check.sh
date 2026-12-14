#!/usr/bin/env bash
# Run the checks of the graph-representations experiment.
# Exit code 0 means every check passed. On the first failure, print which check failed
# and exit with a nonzero code.
#
# Steps: the self-test of the shared checker of emitted code (scripts/check-generated.sh);
# evident-std and the shared evidentc library each on its own; the proofs (Lean core, evidentc,
# certifying-bfs and graph-generators, no mathlib, every Lean process under a bound of 3 GiB of
# resident memory); no native_decide; the axioms of the theorems (none may trust
# Lean.ofReduceBool); code generation (rust, wesl, vectors, summary, manifest); the static cost
# of the emitted functions against the committed cost.json (scripts/cost-check.py, with its
# negative control) and its per-call counts against closed forms in n and m; rustc on the
# emitted Rust and naga on the emitted WESL (through the shared checker); the vectors against an
# independent Python oracle (check_vectors.py), with the control that a copy with one result
# changed fails it; the hand-written Rust of graph_repr.rs and the emitted functions on the
# vectors (vectors_cpu.rs), with the controls that the validator without its monotonicity test,
# and without its last-offset test, accepts malformed CSRs. Last, tested claims: the manifest
# must state what these checks observe (out/tested-claims.json) and the committed record of
# measure.sh (records/timing.json), by scripts/tested-claims.py verify with the rules in
# tested-claims.txt; a copy with a wrong count must fail that verification.
#
# Usage: bash experiments/graph-representations/check.sh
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

# rustc and naga are required too; the self-test of the shared checker, the first step,
# fails with exit code 127 if either is missing.
for tool in lake python3; do
  command -v "$tool" >/dev/null || { echo "FAIL: required tool not found: $tool" >&2; exit 127; }
done

checker=../../scripts/check-generated.sh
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

step "lake build (checks the proofs), every process under $((rss_kib / 1048576)) GiB of resident memory"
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
python3 -I ../../scripts/check-axioms.py check --count 170 <<<"$axioms"

step "code generation (rust, wesl, vectors, summary, manifest)"
lake exe generate rust > out/csr_kernels.rs
lake exe generate wesl > out/csr_kernels.wesl
lake exe generate vectors > out/vectors.txt
lake exe generate summary > out/summary.txt
lake exe generate manifest > out/manifest.json
for f in out/csr_kernels.rs out/csr_kernels.wesl out/vectors.txt out/summary.txt out/manifest.json; do
  [ -s "$f" ] || { echo "generated file is empty: $f" >&2; exit 1; }
done
cat out/summary.txt
grep -q "^malformed storage accepted by a Lean validator: 0$" out/summary.txt
grep -q "^valid storage rejected by a Lean validator: 0$" out/summary.txt
python3 "$tc" grab "$rec" lean.irb out/summary.txt '^IR builder edge lists: ([0-9]+),'
python3 "$tc" grab "$rec" lean.irb_agree out/summary.txt 'compiled Lean\): ([0-9]+)$'

step "static cost: the committed cost.json equals the generator's (scripts/cost-check.py), per-call counts in closed form"
lake exe generate cost > out/cost.json
python3 ../../scripts/cost-check.py cost.json out/cost.json out/manifest.json
python3 -I - out/cost.json > out/cost-forms.log <<'EOF'
import json, re, sys
cost = json.load(open(sys.argv[1]))
forms = {"csr_valid": lambda n, m: {"load": 2 * n + m + 2, "store": 1, "u32.add": n + m, "u32.lt": n + m,
                                    "u32.eq": 2, "select": n + m + 2},
         "csr_build": lambda n, m: {"load": 5 * m + 3 * n, "store": 3 * m + 2 * n, "u32.add": 8 * m + 6 * n}}
shapes, bad = set(), []
for target in ("rust", "wgsl"):
    for name, entry in cost[target].items():
        kind, n, m = re.fullmatch(r"(csr_valid|csr_build)_([0-9]+)_([0-9]+)", name).groups()
        shapes.add((int(n), int(m)))
        for op, want in forms[kind](int(n), int(m)).items():
            if entry["per_call"].get(op, 0) != want:
                bad.append(f"{target} {name} {op}: {entry['per_call'].get(op, 0)}, closed form {want}")
for b in bad:
    print(b, file=sys.stderr)
print(f"shapes: {len(shapes)}")
sys.exit(1 if bad else 0)
EOF
python3 "$tc" grab "$rec" cost.shapes out/cost-forms.log '^shapes: ([0-9]+)$'

step "rustc compiles the emitted Rust (printed from the Rust AST; shared checker, full library build)"
bash "$checker" rust out out/csr_kernels.rs

step "naga validates the emitted WESL as WGSL (printed from the WGSL AST; shared checker)"
bash "$checker" wgsl out/csr_kernels.wesl
python3 "$tc" set "$rec" naga-cli "$(naga --version)"

step "the vectors against the independent Python oracle"
python3 -I check_vectors.py out/vectors.txt | tee out/check_vectors.log
python3 "$tc" grab "$rec" py.vectors out/check_vectors.log '^vectors: ([0-9]+)$'
python3 "$tc" grab "$rec" py.mismatched out/check_vectors.log '^mismatched vectors: ([0-9]+)$'
python3 "$tc" grab "$rec" py.malformed out/check_vectors.log '^malformed storage: ([0-9]+), accepted: 0$'
python3 "$tc" grab "$rec" py.ir out/check_vectors.log '^IR vectors: ([0-9]+), mismatched: 0$'
python3 "$tc" grab "$rec" py.nodup out/check_vectors.log '^edge lists without repeated pairs: ([0-9]+)$'
python3 "$tc" grab "$rec" py.identity out/check_vectors.log '^CSR -> dense -> CSR the identity: ([0-9]+)$'

step "the oracle has teeth: the vectors with one CSR column changed fail check_vectors.py"
# The first column of the CSR of the first edge list of the family path64 is increased by one.
awk -F'|' 'BEGIN { OFS = "|"; done = 0 }
  !done && $1 == "el" && $2 == "path64" { split($6, c, " "); sub(/^[0-9]+/, c[1] + 1, $6); done = 1 }
  { print }' out/vectors.txt > out/vectors-changed.txt
if cmp -s out/vectors.txt out/vectors-changed.txt; then
  echo "the copy of the vectors is not changed" >&2
  exit 1
fi
if python3 -I check_vectors.py out/vectors-changed.txt > out/check_vectors-changed.log 2>&1; then
  cat out/check_vectors-changed.log >&2
  echo "check_vectors.py accepted the changed vectors" >&2
  exit 1
fi
grep -q "^mismatched vectors: 1$" out/check_vectors-changed.log

step "graph_repr.rs and the emitted functions on the vectors"
rustc --edition=2021 --crate-type lib -Dwarnings -O graph_repr.rs -o out/libgraph_repr.rlib
rustc --edition=2021 -Dwarnings -O vectors_cpu.rs --extern graph_repr=out/libgraph_repr.rlib \
  --extern csr_kernels=out/libcsr_kernels.rlib -o out/vectors_cpu
./out/vectors_cpu out/vectors.txt | tee out/vectors_cpu.log
python3 "$tc" grab "$rec" rust.vectors out/vectors_cpu.log '^vectors: ([0-9]+)$'
python3 "$tc" grab "$rec" rust.mismatched out/vectors_cpu.log '^mismatched vectors: ([0-9]+)$'
python3 "$tc" grab "$rec" rust.malformed out/vectors_cpu.log '^malformed storage: ([0-9]+), accepted: 0$'
python3 "$tc" grab "$rec" rust.skip_mono out/vectors_cpu.log '^validator without the monotonicity test accepts ([0-9]+) '
python3 "$tc" grab "$rec" rust.skip_last out/vectors_cpu.log '^validator without the last-offset test accepts ([0-9]+) '
python3 "$tc" grab "$rec" rust.irv out/vectors_cpu.log '^IR validator arrays: ([0-9]+), mismatched: 0$'
python3 "$tc" grab "$rec" rust.irb out/vectors_cpu.log '^IR builder edge lists: ([0-9]+), mismatched: [0-9]+$'
python3 "$tc" grab "$rec" rust.irb_bad out/vectors_cpu.log '^IR builder edge lists: [0-9]+, mismatched: ([0-9]+)$'

step "the controls of the validator detect: both counts above 0"
python3 -I - "$rec" <<'EOF'
import json, sys
r = json.load(open(sys.argv[1]))
bad = [k for k in ("rust.skip_mono", "rust.skip_last") if int(r[k]) <= 0]
for k in bad:
    print(f"control check failed: {k} is {r[k]}", file=sys.stderr)
sys.exit(1 if bad else 0)
EOF

step "tested claims: the manifest states what the checks above and the record of measure.sh observed"
python3 "$tc" verify "$rec" tested-claims.txt out/manifest.json
n=$(sed -n 's/^vectors: //p' out/vectors_cpu.log)
python3 "$tc" teeth "$rec" tested-claims.txt out/manifest.json cpu_matches_lean \
  "on the $n valid edge lists, the hand-written" "on the $((n + 1)) valid edge lists, the hand-written"

current=""
echo "All graph-representations checks passed."
