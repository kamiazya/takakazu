#!/usr/bin/env bash
# Run the checks of the conversions experiment.
# Exit code 0 means every check passed. On the first failure, print which check failed
# and exit with a nonzero code.
#
# Steps: evident-std and the shared evidentc library each on its own; the proofs (Lean core,
# evidentc and experiments/overflow-policy, no mathlib), every Lean process under a bound of
# 4 GiB of virtual memory; no native_decide in the sources; axioms of the theorems (none may
# trust Lean.ofReduceBool), and every theorem that a proven claim of the manifest names must be
# among them; the vectors and the manifest; rustc on the hand-written Rust prototype (through
# the shared checker); the prototype against the vectors (vectors_cpu.rs); its negative control
# (nine mutated copies of the prototype must each fail vectors_cpu.rs); naga on the hand-written
# WGSL that experiments/gpu-conformance/run-conversions.sh runs. The negative controls of the
# model are theorems (Conversions/Examples.lean), checked by the build. Last, tested claims: the
# manifest must state what these checks observe (tool versions, counts; out/tested-claims.json)
# and the committed record of run-conversions.sh (records/conversions.json), by
# scripts/tested-claims.py verify with the rules in tested-claims.txt; a copy with a wrong count
# must fail that verification.
#
# Usage: bash experiments/conversions/check.sh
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
# reserves address space, which counts against the bound of ulimit -v below. Two arenas keep
# the reservation within the bound without limiting the threads.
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

for tool in lake python3 rustc naga; do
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

# The memory bound of every Lean process that builds this package: 4 GiB of virtual memory
# (ulimit -v, in KiB).
mem_kib=4194304
step "lake build (checks the proofs), every process under $((mem_kib / 1048576)) GiB of virtual memory"
(ulimit -v "$mem_kib" && lake build)

step "no native_decide in the sources"
if grep -rn "native_decide" Conversions Conversions.lean Main.lean; then
  echo "native_decide is not allowed (the kernel must decide concrete statements)" >&2
  exit 1
fi

step "axioms of the theorems"
axioms=$(ulimit -v "$mem_kib" && lake env lean Axioms.lean)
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
if [ "$reports" -ne 81 ]; then
  echo "expected axiom reports for 81 theorems, got $reports" >&2
  exit 1
fi

step "vectors and manifest"
lake exe generate vectors > out/vectors.txt
lake exe generate manifest > out/manifest.json
for f in out/vectors.txt out/manifest.json; do
  [ -s "$f" ] || { echo "generated file is empty: $f" >&2; exit 1; }
done
python3 "$tc" set "$rec" vectors.count "$(wc -l < out/vectors.txt | tr -d ' ')"

step "every theorem named by a proven claim is listed in Axioms.lean"
# Every Conversions.<name> in the evidence of a proven claim, other than a definition marked
# "(definition)" or "(definitions)", must have an axiom report.
python3 - out/manifest.json Axioms.lean <<'PY'
import json, re, sys
manifest, axioms = sys.argv[1:]
listed = set(re.findall(r"^#print axioms (\S+)$", open(axioms).read(), re.M))
missing, named = [], 0
for c in json.load(open(manifest))["claims"]:
    if c["status"] != "proven":
        continue
    for part in c["evidence"].split(";"):
        if "(definition" in part:
            continue
        for name in re.findall(r"(Conversions\.[A-Za-z0-9_.]+?)(?=[,; )]|$)", part):
            named += 1
            if name not in listed:
                missing.append(name)
if missing or named == 0:
    sys.exit(f"theorems named by proven claims but not in Axioms.lean: {missing} (named: {named})")
print(f"theorems named by proven claims, all in Axioms.lean: {named}")
PY

step "rustc compiles the Rust prototype (shared checker)"
bash "$checker" rust out prototype/conversions.rs
python3 "$tc" set "$rec" rustc "$(rustc --version | cut -d' ' -f2)"
python3 "$tc" set "$rec" host "$(uname -m) $(uname -s)"

step "naga validates the hand-written WGSL of the GPU run (shared checker)"
bash "$checker" wgsl prototype/conversions.wgsl
python3 "$tc" set "$rec" naga-cli "$(naga --version)"

step "the Rust prototype against the vectors"
rustc --edition=2021 -Dwarnings -O vectors_cpu.rs --extern conversions=out/libconversions.rlib -o out/vectors_cpu
./out/vectors_cpu out/vectors.txt | tee out/vectors_cpu.log
python3 "$tc" grab "$rec" vectors_cpu.rs.lines out/vectors_cpu.log '^vectors: ([0-9]+) lines, [0-9]+ functions, [0-9]+ mismatched$'
python3 "$tc" grab "$rec" vectors_cpu.rs.mismatched out/vectors_cpu.log '^vectors: [0-9]+ lines, [0-9]+ functions, ([0-9]+) mismatched$'

step "negative control: nine mutated Rust prototypes each fail vectors_cpu.rs"
# mutate NAME FROM TO: a copy of the prototype with the fixed text FROM replaced by TO, which
# must compile and make vectors_cpu exit with 1, with mismatched lines.
mutants=0
mutate() {
  local name="$1" dir="out/mutants/$1" code
  mkdir -p "$dir"
  python3 - "$2" "$3" prototype/conversions.rs "$dir/conversions.rs" <<'PY'
import sys
old, new, src, dst = sys.argv[1:]
text = open(src).read()
if text.count(old) != 1:
    sys.exit(f"the text to mutate occurs {text.count(old)} times: {old}")
open(dst, "w").write(text.replace(old, new))
PY
  rustc --edition=2021 --crate-type lib -Dwarnings --crate-name conversions "$dir/conversions.rs" -o "$dir/libconversions.rlib"
  rustc --edition=2021 -Dwarnings -O vectors_cpu.rs --extern conversions="$dir/libconversions.rlib" -o "$dir/vectors_cpu"
  set +e
  "$dir/vectors_cpu" out/vectors.txt > "$dir/log" 2>&1
  code=$?
  set -e
  if [ "$code" != 1 ] || ! grep -qE '^vectors: [0-9]+ lines, [0-9]+ functions, [1-9][0-9]* mismatched$' "$dir/log"; then
    cat "$dir/log" >&2
    echo "mutant $name: exit code $code, expected 1 with mismatched lines" >&2
    exit 1
  fi
  mutants=$((mutants + 1))
  echo "mutant $name: $(grep -m1 '^vectors:' "$dir/log")"
}
mutate as-through-i64 "f32::from_bits(w) as i32 as u32" "f32::from_bits(w) as i64 as i32 as u32"
mutate checked-bound "if x >= -2147483648.0 && x < 2147483648.0 {" "if x >= -2147483648.0 && x <= 2147483648.0 {"
mutate zero-extend-i16 "i32::from(w as u16 as i16) as u32" "i32::from(w as u16) as u32"
mutate saturate-by-mask "w.min(0xFFFF)" "w & 0xFFFF"
mutate toward-zero "(w as f32).to_bits()" \
  "{ let f = w as f32; if f as u64 > u64::from(w) { f.to_bits() - 1 } else { f.to_bits() } }"
mutate wgsl-as-rust "x.clamp(-2147483648.0, 2147483520.0)" "x.clamp(-2147483648.0, 2147483647.0)"
mutate floor-as-trunc "((w as i32) >> 16) as u32" "((w as i32) / 65536) as u32"
mutate bitcast-through-value "f32::from_bits(w).to_bits()" "(f32::from_bits(w) + 0.0).to_bits()"
mutate i32-as-u32 "(w as i32 as f32).to_bits()" "(w as f32).to_bits()"
python3 "$tc" set "$rec" mutants.count "$mutants"

step "tested claims: the manifest states what the checks above observed"
python3 "$tc" verify "$rec" tested-claims.txt out/manifest.json
# Teeth: the manifest with a wrong count of the lines that vectors_cpu.rs matched must fail.
n=$(sed -n 's/^vectors: \([0-9]*\) lines.*/\1/p' out/vectors_cpu.log)
python3 "$tc" teeth "$rec" tested-claims.txt out/manifest.json prototype_matches_vectors \
  "every one of the $n vector lines" "every one of the $((n + 1)) vector lines"

current=""
echo "All conversions checks passed."
