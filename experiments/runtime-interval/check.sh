#!/usr/bin/env bash
# Run the checks of the runtime-interval experiment.
# Exit code 0 means every check passed. On the first failure, print which check failed
# and exit with a nonzero code.
#
# Steps: evident-std and the shared evidentc library each on its own; the mathlib build cache;
# the definitions (RuntimeInterval.Defs, Lean core and evidentc only) and the generator
# executable, every Lean process under a bound of 3 GiB of resident memory; the proofs
# (RuntimeInterval.Proof.*, with mathlib and experiments/binary32-real), every Lean process
# under 6 GiB of resident memory (twice the first bound, as under the former bounds of virtual
# memory, where a Lean process that imports mathlib failed to create its threads under 5 GiB);
# axioms of the theorems (none may trust Lean.ofReduceBool), and every
# theorem that a proven claim of the manifest names must be among them; the vectors and the
# manifest; rustc on the hand-written Rust prototype (through the shared checker); the
# prototype against the vectors and the host's f64 arithmetic (vectors_cpu.rs); its negative
# control (five mutated copies of the prototype must each fail vectors_cpu.rs). The negative
# controls of the model are theorems (RuntimeInterval/Proof/Controls.lean), checked by the
# build. Last, tested claims: the manifest must state what these checks observe (tool
# versions, counts; out/tested-claims.json), by scripts/tested-claims.py verify with the rules
# in tested-claims.txt; a copy with a wrong count must fail that verification.
#
# Usage: bash experiments/runtime-interval/check.sh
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

checker=../../scripts/check-generated.sh
# What the checks observe, for the tested claims of the manifest (scripts/tested-claims.py).
tc=../../scripts/tested-claims.py
rec=out/tested-claims.json
mkdir -p out
rm -f "$rec"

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
# mathlib gets twice the bound of one without it, as under the former bounds of virtual memory.
# The bound of virtual memory only stops a runaway allocation between two readings.
rss_core_kib=3145728
rss_mathlib_kib=6291456
vm_kib=67108864
lean_mem="python3 -I $PWD/../../scripts/lean-mem.py"
step "the definitions and the generator (no mathlib), every process under $((rss_core_kib / 1048576)) GiB of resident memory"
$lean_mem "$rss_core_kib" --vm-kib "$vm_kib" -- lake build RuntimeInterval.Defs generate

step "lake build (checks the proofs), every process under $((rss_mathlib_kib / 1048576)) GiB of resident memory"
$lean_mem "$rss_mathlib_kib" --vm-kib "$vm_kib" -- lake build

step "axioms of the theorems"
axioms=$($lean_mem "$rss_mathlib_kib" --vm-kib "$vm_kib" -- lake env lean Axioms.lean)
echo "$axioms"
# Lean's three standard axioms only: no proof here may trust Lean.ofReduceBool.
python3 -I ../../scripts/check-axioms.py check --count 38 <<<"$axioms"

step "vectors and manifest"
lake exe generate vectors > out/vectors.txt
lake exe generate manifest > out/manifest.json
for f in out/vectors.txt out/manifest.json; do
  [ -s "$f" ] || { echo "generated file is empty: $f" >&2; exit 1; }
done
python3 "$tc" set "$rec" vectors.ops "$(grep -c '^op ' out/vectors.txt)"
python3 "$tc" set "$rec" vectors.refines "$(grep -c '^refine ' out/vectors.txt)"

step "every theorem named by a proven claim is listed in Axioms.lean"
# The generator does not import the proofs (it would compile mathlib), so the names in the
# manifest are checked here: every RuntimeInterval.<name> in the evidence of a proven claim,
# other than a definition marked "(definition)", must have an axiom report.
python3 - out/manifest.json Axioms.lean <<'PY'
import json, re, sys
manifest, axioms = sys.argv[1:]
listed = set(re.findall(r"^#print axioms (\S+)$", open(axioms).read(), re.M))
missing, named = [], 0
for c in json.load(open(manifest))["claims"]:
    if c["status"] != "proven":
        continue
    for name in re.findall(r"(RuntimeInterval\.[A-Za-z0-9_.]+?)(?=[,; )]|$)( \(definition\))?", c["evidence"]):
        if name[1]:
            continue
        named += 1
        if name[0] not in listed:
            missing.append(name[0])
if missing or named == 0:
    sys.exit(f"theorems named by proven claims but not in Axioms.lean: {missing} (named: {named})")
print(f"theorems named by proven claims, all in Axioms.lean: {named}")
PY

step "rustc compiles the Rust prototype (shared checker)"
bash "$checker" rust out prototype/runtime_interval.rs
python3 "$tc" set "$rec" rustc "$(rustc --version | cut -d' ' -f2)"
python3 "$tc" set "$rec" host "$(uname -m) $(uname -s)"

step "the Rust prototype against the vectors and the host's f64 arithmetic"
rustc --edition=2021 -Dwarnings -O vectors_cpu.rs --extern runtime_interval=out/libruntime_interval.rlib -o out/vectors_cpu
./out/vectors_cpu out/vectors.txt | tee out/vectors_cpu.log
python3 "$tc" grab "$rec" vectors_cpu.rs.ops out/vectors_cpu.log '^vectors: ([0-9]+) pairs of intervals, [0-9]+ refinements, [0-9]+ mismatched$'
python3 "$tc" grab "$rec" vectors_cpu.rs.refines out/vectors_cpu.log '^vectors: [0-9]+ pairs of intervals, ([0-9]+) refinements, [0-9]+ mismatched$'
python3 "$tc" grab "$rec" vectors_cpu.rs.mismatched out/vectors_cpu.log '^vectors: [0-9]+ pairs of intervals, [0-9]+ refinements, ([0-9]+) mismatched$'
python3 "$tc" grab "$rec" vectors_cpu.rs.products out/vectors_cpu.log '^products bracketed by down and up: ([0-9]+) pairs, [0-9]+ mismatched$'
python3 "$tc" grab "$rec" vectors_cpu.rs.products_bad out/vectors_cpu.log '^products bracketed by down and up: [0-9]+ pairs, ([0-9]+) mismatched$'
python3 "$tc" grab "$rec" vectors_cpu.rs.sums out/vectors_cpu.log '^sums bracketed by down and up: ([0-9]+) pairs, [0-9]+ mismatched$'
python3 "$tc" grab "$rec" vectors_cpu.rs.sums_bad out/vectors_cpu.log '^sums bracketed by down and up: [0-9]+ pairs, ([0-9]+) mismatched$'
python3 "$tc" grab-all "$rec" ref. out/vectors_cpu.log '^refinement (?P<key>[0-9]+_[0-9a-f]+_[0-9]+): (?P<text>(met|unmet) with [0-9]+ pieces and [0-9]+ of [0-9]+ left)$'

step "negative control: five mutated Rust prototypes each fail vectors_cpu.rs"
# mutate NAME FROM TO: a copy of the prototype with the fixed text FROM replaced by TO, which
# must compile and make vectors_cpu exit with 1.
mutants=0
mutate() {
  local name="$1" dir="out/mutants/$1" code
  mkdir -p "$dir"
  python3 - "$2" "$3" prototype/runtime_interval.rs "$dir/runtime_interval.rs" <<'PY'
import sys
old, new, src, dst = sys.argv[1:]
text = open(src).read()
if text.count(old) != 1:
    sys.exit(f"the text to mutate occurs {text.count(old)} times: {old}")
open(dst, "w").write(text.replace(old, new))
PY
  rustc --edition=2021 --crate-type lib -Dwarnings --crate-name runtime_interval "$dir/runtime_interval.rs" -o "$dir/libruntime_interval.rlib"
  rustc --edition=2021 -Dwarnings -O vectors_cpu.rs --extern runtime_interval="$dir/libruntime_interval.rlib" -o "$dir/vectors_cpu"
  set +e
  "$dir/vectors_cpu" out/vectors.txt > "$dir/log" 2>&1
  code=$?
  set -e
  if [ "$code" != 1 ]; then
    cat "$dir/log" >&2
    echo "mutant $name: exit code $code, expected 1" >&2
    exit 1
  fi
  mutants=$((mutants + 1))
  echo "mutant $name: $(grep -m1 -E 'mismatch' "$dir/log")"
}
mutate nearest-sum "if err < 0.0 {" "if err < 0.0 && s.is_nan() {"
mutate nearest-product "if (c as f64) > p {" "if (c as f64) > p && c.is_nan() {"
mutate divisor-zero-positive "(Sign::Pos, _) => DivResult::One" "(Sign::Pos, _) | (Sign::Zero, Sign::Pos) => DivResult::One"
mutate divisor-zero-zero "(Sign::Zero, Sign::Zero) => DivResult::Empty," "(Sign::Zero, Sign::Zero) => DivResult::One(Ival::Range(0.0, 0.0)),"
mutate met-without-budget "if pending.is_empty() {" "if pending.is_empty() || fuel == 0 {"
python3 "$tc" set "$rec" mutants.count "$mutants"

step "tested claims: the manifest states what the checks above observed"
python3 "$tc" verify "$rec" tested-claims.txt out/manifest.json
# Teeth: the manifest with a wrong count of the vectors that vectors_cpu.rs matched must fail.
n=$(sed -n 's/^vectors: \([0-9]*\) pairs of intervals.*/\1/p' out/vectors_cpu.log)
python3 "$tc" teeth "$rec" tested-claims.txt out/manifest.json prototype_matches_reference \
  "the vectors on the $n pairs of intervals" "the vectors on the $((n + 1)) pairs of intervals"

current=""
echo "All runtime-interval checks passed."
