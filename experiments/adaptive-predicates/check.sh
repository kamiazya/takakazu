#!/usr/bin/env bash
# Run the checks of the adaptive-predicates experiment.
# Exit code 0 means every check passed. On the first failure, print which check failed
# and exit with a nonzero code.
#
# Steps: evident-std and the shared evidentc library each on its own; the mathlib build cache;
# the definitions (AdaptivePredicates.Defs, Lean core and evidentc only) and the generator
# executable, every Lean process under a bound of 4 GiB of virtual memory; the proofs
# (AdaptivePredicates.Proof.*, with mathlib and experiments/binary32-real), every Lean process
# under 8 GiB of virtual memory (as experiments/runtime-interval); axioms of the theorems (none
# may trust Lean.ofReduceBool), and every theorem that a proven claim of the manifest names must
# be among them; the vectors and the manifest; rustc on the hand-written Rust prototype
# (through the shared checker); the prototype against the vectors, its filter against its exact
# stage on pseudo-random inputs, and the measured cost (vectors_cpu.rs), which must equal the
# committed cost.json (a copy with one count changed must not); its negative control (six
# mutated copies of the prototype must each fail vectors_cpu.rs). The negative controls of the
# model are theorems (AdaptivePredicates/Proof/Controls.lean), checked by the build. Last,
# tested claims: the manifest must state what these checks observe (tool versions, counts;
# out/tested-claims.json), by scripts/tested-claims.py verify with the rules in
# tested-claims.txt; a copy with a wrong count must fail that verification.
#
# Usage: bash experiments/adaptive-predicates/check.sh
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
# reserves address space, which counts against the bounds of ulimit -v below. Two arenas keep
# the reservation within the bounds without limiting the threads.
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

# The memory bounds of every Lean process (ulimit -v, in KiB).
mem_core_kib=4194304
mem_mathlib_kib=8388608
step "the definitions and the generator (no mathlib), every process under $((mem_core_kib / 1048576)) GiB of virtual memory"
(ulimit -v "$mem_core_kib" && lake build AdaptivePredicates.Defs generate)

step "lake build (checks the proofs), every process under $((mem_mathlib_kib / 1048576)) GiB of virtual memory"
(ulimit -v "$mem_mathlib_kib" && lake build)

step "no native_decide in the sources"
if grep -rn "native_decide" AdaptivePredicates AdaptivePredicates.lean Main.lean; then
  echo "native_decide is not allowed (the kernel must decide concrete statements)" >&2
  exit 1
fi

step "axioms of the theorems"
axioms=$(ulimit -v "$mem_mathlib_kib" && lake env lean Axioms.lean)
echo "$axioms"
if echo "$axioms" | grep -q sorryAx; then
  echo "a theorem depends on sorryAx" >&2
  exit 1
fi
allowed='propext|Classical.choice|Quot.sound'
unexpected=$(echo "$axioms" | sed -n 's/.*depends on axioms: \[\(.*\)\]/\1/p' | tr ',' '\n' | tr -d ' ' | grep -Ev "^($allowed)$" || true)
if [ -n "$unexpected" ]; then
  echo "unexpected axioms (no proof here may trust Lean.ofReduceBool): $unexpected" >&2
  exit 1
fi
reports=$(echo "$axioms" | grep -c -e 'depends on axioms' -e 'does not depend on any axioms' || true)
if [ "$reports" -ne 31 ]; then
  echo "expected axiom reports for 31 theorems, got $reports" >&2
  exit 1
fi

step "vectors and manifest"
lake exe generate vectors > out/vectors.txt
lake exe generate manifest > out/manifest.json
for f in out/vectors.txt out/manifest.json; do
  [ -s "$f" ] || { echo "generated file is empty: $f" >&2; exit 1; }
done
python3 "$tc" set "$rec" vectors.orients "$(grep -c '^orient ' out/vectors.txt)"
python3 "$tc" set "$rec" vectors.thresholds "$(grep -c '^threshold ' out/vectors.txt)"

step "every theorem named by a proven claim is listed in Axioms.lean"
# The generator does not import the proofs (it would compile mathlib), so the names in the
# manifest are checked here: every AdaptivePredicates.<name> in the evidence of a proven claim,
# other than a definition marked "(definition)", must have an axiom report.
python3 - out/manifest.json Axioms.lean <<'PY'
import json, re, sys
manifest, axioms = sys.argv[1:]
listed = set(re.findall(r"^#print axioms (\S+)$", open(axioms).read(), re.M))
missing, named = [], 0
for c in json.load(open(manifest))["claims"]:
    if c["status"] != "proven":
        continue
    for name in re.findall(r"(AdaptivePredicates\.[A-Za-z0-9_.]+?)(?=[,; )]|$)( \(definition\))?", c["evidence"]):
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
bash "$checker" rust out prototype/adaptive_predicates.rs
python3 "$tc" set "$rec" rustc "$(rustc --version | cut -d' ' -f2)"
python3 "$tc" set "$rec" host "$(uname -m) $(uname -s)"

step "the Rust prototype against the vectors, its filter against its exact stage, and the measured cost"
rustc --edition=2021 -Dwarnings -O vectors_cpu.rs --extern adaptive_predicates=out/libadaptive_predicates.rlib -o out/vectors_cpu
./out/vectors_cpu out/vectors.txt out/cost.json | tee out/vectors_cpu.log
python3 "$tc" grab "$rec" vectors_cpu.rs.orients out/vectors_cpu.log '^vectors: ([0-9]+) orientations, [0-9]+ thresholds, [0-9]+ mismatched$'
python3 "$tc" grab "$rec" vectors_cpu.rs.thresholds out/vectors_cpu.log '^vectors: [0-9]+ orientations, ([0-9]+) thresholds, [0-9]+ mismatched$'
python3 "$tc" grab "$rec" vectors_cpu.rs.mismatched out/vectors_cpu.log '^vectors: [0-9]+ orientations, [0-9]+ thresholds, ([0-9]+) mismatched$'
python3 "$tc" grab "$rec" random.inputs out/vectors_cpu.log '^random: ([0-9]+) nearly collinear inputs, [0-9]+ decided by the filter, [0-9]+ mismatched$'
python3 "$tc" grab "$rec" random.decided out/vectors_cpu.log '^random: [0-9]+ nearly collinear inputs, ([0-9]+) decided by the filter, [0-9]+ mismatched$'
python3 "$tc" grab "$rec" random.mismatched out/vectors_cpu.log '^random: [0-9]+ nearly collinear inputs, [0-9]+ decided by the filter, ([0-9]+) mismatched$'
python3 "$tc" grab-all "$rec" cost. out/vectors_cpu.log '^cost (?P<key>[a-z_]+): (?P<text>[0-9]+ inputs, [0-9]+ decided by the filter, [0-9]+ escalated to the exact stage, [0-9]+ undecided)$'
python3 "$tc" grab "$rec" exact.sub out/vectors_cpu.log '^exact call: ([0-9]+) limb subtractions, [0-9]+ limb products$'
python3 "$tc" grab "$rec" exact.mul out/vectors_cpu.log '^exact call: [0-9]+ limb subtractions, ([0-9]+) limb products$'

step "the measured cost equals the committed cost.json"
# same COMMITTED MEASURED: exit code 1 unless the two files have the same text.
same_cost() {
  python3 - "$1" "$2" <<'PY'
import difflib, sys
a, b = (open(p).read() for p in sys.argv[1:])
if a != b:
    sys.stdout.writelines(difflib.unified_diff(a.splitlines(True), b.splitlines(True), "committed", "measured"))
    sys.exit(1)
PY
}
same_cost cost.json out/cost.json
# Teeth: the committed cost with its first count of escalations increased by one must differ.
python3 - cost.json out/cost-teeth.json <<'PY'
import re, sys
text = open(sys.argv[1]).read()
new, n = re.subn(r'"escalated": ([0-9]+)', lambda m: f'"escalated": {int(m.group(1)) + 1}', text, count=1)
if n != 1:
    sys.exit("no escalation count to change")
open(sys.argv[2], "w").write(new)
PY
if same_cost out/cost-teeth.json out/cost.json > /dev/null; then
  echo "a cost.json with a changed count passed the comparison" >&2
  exit 1
fi
echo "a cost.json with a changed count is rejected"

step "negative control: six mutated Rust prototypes each fail vectors_cpu.rs"
# mutate NAME FROM TO: a copy of the prototype with the fixed text FROM replaced by TO, which
# must compile and make vectors_cpu exit with 1.
mutants=0
mutate() {
  local name="$1" dir="out/mutants/$1" code
  mkdir -p "$dir"
  python3 - "$2" "$3" prototype/adaptive_predicates.rs "$dir/adaptive_predicates.rs" <<'PY'
import sys
old, new, src, dst = sys.argv[1:]
text = open(src).read()
if text.count(old) != 1:
    sys.exit(f"the text to mutate occurs {text.count(old)} times: {old}")
open(dst, "w").write(text.replace(old, new))
PY
  rustc --edition=2021 --crate-type lib -Dwarnings --crate-name adaptive_predicates "$dir/adaptive_predicates.rs" -o "$dir/libadaptive_predicates.rlib"
  rustc --edition=2021 -Dwarnings -O vectors_cpu.rs --extern adaptive_predicates="$dir/libadaptive_predicates.rlib" -o "$dir/vectors_cpu"
  set +e
  "$dir/vectors_cpu" out/vectors.txt "$dir/cost.json" > "$dir/log" 2>&1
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
mutate small-coefficient "f32::from_bits(0x3480_0020)" "f32::from_bits(0x3380_0000)"
mutate exhausted-as-undecided "(Outcome::Exhausted, 1)" "(Outcome::Undecided, 1)"
mutate undecided-as-zero "(exact_sign(a, b, c, ops), 2)" "{ let _ = &ops; (Outcome::Zero, 2) }"
mutate borrow-dropped "borrow = (b1 | b2) as u64;" "borrow = (b1 & b2) as u64;"
mutate carry-dropped "carry = t >> 64;" "carry = t >> 65;"
mutate threshold-zero-pos "Outcome::Zero
        } else if d.is_sign_negative()" "Outcome::Pos
        } else if d.is_sign_negative()"
python3 "$tc" set "$rec" mutants.count "$mutants"

step "tested claims: the manifest states what the checks above observed"
python3 "$tc" verify "$rec" tested-claims.txt out/manifest.json
# Teeth: the manifest with a wrong count of the inputs that vectors_cpu.rs matched must fail.
n=$(sed -n 's/^vectors: \([0-9]*\) orientations.*/\1/p' out/vectors_cpu.log)
python3 "$tc" teeth "$rec" tested-claims.txt out/manifest.json prototype_matches_reference \
  "the vectors on the $n inputs of orient2d" "the vectors on the $((n + 1)) inputs of orient2d"

current=""
echo "All adaptive-predicates checks passed."
