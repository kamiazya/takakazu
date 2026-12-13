#!/usr/bin/env bash
# Run the checks of the reachability-lfp experiment.
# Exit code 0 means every check passed. On the first failure, print which check failed
# and exit with a nonzero code.
#
# Steps: the self-test of the shared checker of emitted code (scripts/check-generated.sh);
# evident-std and the shared evidentc library each on its own; the proofs (Lean core and
# evidentc, no mathlib, every Lean process under a bound of 3 GiB of resident memory); no
# native_decide; the axioms of the theorems (none may trust Lean.ofReduceBool); code generation
# (rust, rust-control, wesl, vectors, manifest); the static cost of the emitted functions against
# the committed cost.json (scripts/cost-check.py, with its negative control); rustc on the
# emitted Rust and naga on the emitted WESL (through the shared checker); the vectors against a
# breadth-first search in Python (check_vectors.py), with the control that a copy with one bit of
# a least fixed point flipped fails it; the emitted Rust reach_lfp32 and the control
# reach_rounds31 on the vectors (vectors_cpu.rs); each control differs on at least one vector,
# and reach_rounds31 differs on as many vectors as have 32 vertices and a vertex at depth 31.
# Last, tested claims: the manifest must state what these checks observe (out/tested-claims.json)
# and the committed record of measure.sh (records/timing.json), by scripts/tested-claims.py
# verify with the rules in tested-claims.txt; a copy with a wrong count must fail that
# verification.
#
# Usage: bash experiments/reachability-lfp/check.sh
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
python3 -I ../../scripts/check-axioms.py check --count 62 <<<"$axioms"

step "code generation (rust, rust-control, wesl, vectors, manifest)"
lake exe generate rust > out/reach_lfp32.rs
lake exe generate rust-control > out/reach_rounds31.rs
lake exe generate wesl > out/reach_lfp32.wesl
lake exe generate vectors > out/vectors.txt
lake exe generate manifest > out/manifest.json
for f in out/reach_lfp32.rs out/reach_rounds31.rs out/reach_lfp32.wesl out/vectors.txt out/manifest.json; do
  [ -s "$f" ] || { echo "generated file is empty: $f" >&2; exit 1; }
done

step "static cost: the committed cost.json equals the generator's (scripts/cost-check.py)"
lake exe generate cost > out/cost.json
python3 ../../scripts/cost-check.py cost.json out/cost.json out/manifest.json

step "rustc compiles the emitted Rust (printed from the Rust AST; shared checker, full library build)"
bash "$checker" rust out out/reach_lfp32.rs out/reach_rounds31.rs

step "naga validates the emitted WESL as WGSL (printed from the WGSL AST; shared checker)"
bash "$checker" wgsl out/reach_lfp32.wesl
python3 "$tc" set "$rec" naga-cli "$(naga --version)"

step "the vectors against a breadth-first search in Python"
python3 -I check_vectors.py out/vectors.txt | tee out/check_vectors.log
python3 "$tc" grab "$rec" py.vectors out/check_vectors.log '^vectors: ([0-9]+)$'
python3 "$tc" grab "$rec" py.mismatched out/check_vectors.log '^mismatched vectors: ([0-9]+)$'
python3 "$tc" grab "$rec" py.short out/check_vectors.log '^iterate n - 1 differs from the least fixed point: ([0-9]+)$'
python3 "$tc" grab "$rec" py.depth31 out/check_vectors.log '^vectors of 32 vertices with a vertex at depth 31: ([0-9]+)$'
python3 "$tc" grab "$rec" py.nonmono out/check_vectors.log '^G iterated n times differs from the BFS: ([0-9]+)$'

step "the oracle has teeth: the vectors with one bit of a least fixed point flipped fail check_vectors.py"
# The least fixed point of the line of the path of 32 vertices, with its bit 31 cleared.
awk -F'|' 'BEGIN { OFS = "|"; done = 0 }
  !done && $1 == "path" && $2 == "32" { split($6, s, " "); $6 = (s[1] - 2147483648) " " s[2] " " s[3]; done = 1 }
  { print }' out/vectors.txt > out/vectors-flipped.txt
if cmp -s out/vectors.txt out/vectors-flipped.txt; then
  echo "the copy of the vectors is not changed" >&2
  exit 1
fi
if python3 -I check_vectors.py out/vectors-flipped.txt > out/check_vectors-flipped.log; then
  cat out/check_vectors-flipped.log >&2
  echo "check_vectors.py accepted the vectors with a flipped bit" >&2
  exit 1
fi
grep -q "^mismatched vectors: 1$" out/check_vectors-flipped.log

step "emitted Rust reach_lfp32 and the control reach_rounds31 on the vectors"
rustc --edition=2021 -Dwarnings -O vectors_cpu.rs --extern reach_lfp32=out/libreach_lfp32.rlib \
  --extern reach_rounds31=out/libreach_rounds31.rlib -o out/vectors_cpu
./out/vectors_cpu out/vectors.txt | tee out/vectors_cpu.log
python3 "$tc" grab "$rec" rust.vectors out/vectors_cpu.log '^vectors: ([0-9]+)$'
python3 "$tc" grab "$rec" rust.mismatched out/vectors_cpu.log '^reach_lfp32 mismatched vectors: ([0-9]+)$'
python3 "$tc" grab "$rec" rust.control out/vectors_cpu.log '^reach_rounds31 differs from the least fixed point: ([0-9]+) vectors \(0 with fewer than 32 vertices\)$'

step "the controls differ: py.short, py.nonmono and rust.control above 0, rust.control == py.depth31"
# Each control must differ on at least one vector (PREREGISTRATION.md, section 6).
python3 -I - "$rec" <<'EOF'
import json, sys
with open(sys.argv[1]) as f:
    r = json.load(f)
bad = [f"{k} is {r[k]}, not above 0" for k in ("py.short", "py.nonmono", "rust.control")
       if int(r[k]) <= 0]
if int(r["rust.control"]) != int(r["py.depth31"]):
    bad.append(f"rust.control is {r['rust.control']}, py.depth31 is {r['py.depth31']}")
for b in bad:
    print(f"control check failed: {b}", file=sys.stderr)
sys.exit(1 if bad else 0)
EOF

step "tested claims: the manifest states what the checks above and the record of measure.sh observed"
python3 "$tc" verify "$rec" tested-claims.txt out/manifest.json
# Teeth: the manifest with a wrong count of the vectors that vectors_cpu.rs matched must fail.
n=$(sed -n 's/^vectors: //p' out/vectors_cpu.log)
python3 "$tc" teeth "$rec" tested-claims.txt out/manifest.json cpu_matches_lean \
  "on the $n vectors" "on the $((n + 1)) vectors"

current=""
echo "All reachability-lfp checks passed."
