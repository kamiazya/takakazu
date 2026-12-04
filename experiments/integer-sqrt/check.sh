#!/usr/bin/env bash
# Run the checks of the integer-sqrt experiment.
# Exit code 0 means every check passed. On the first failure, print which check failed
# and exit with a nonzero code.
#
# Steps: the self-test of the shared checker of emitted code (scripts/check-generated.sh);
# evident-std and the shared evidentc library each on its own; the proofs, the negative controls
# (IntegerSqrt.Controls, decided by the kernel) and the generator (Lean core and evidentc only,
# every Lean process under a bound of 4 GiB of virtual memory); no native_decide; axioms of the
# theorems (none may trust Lean.ofReduceBool), and every theorem that a proven claim of the
# manifest names must be among them; code generation (rust, wesl, vectors, manifest; `generate
# vectors` fails unless every result of the programs equals the model); the static cost of the
# emitted functions against the committed cost.json (scripts/cost-check.py, with its negative
# control); rustc on the emitted Rust and naga on the emitted WESL (through the shared checker);
# the requirement checker (the proven claims met; gain_factor_bound, which is not proven,
# unmet); the emitted Rust against the vectors, with the floating-point shortcut computed on
# this CPU against the binary32 model (vectors_cpu.rs); and twelve mutated copies of the emitted
# Rust, each of which must make vectors_cpu.rs fail.
# Last, tested claims: the manifest must state what these checks observe (tool versions,
# counts; out/tested-claims.json), by scripts/tested-claims.py verify with the rules in
# tested-claims.txt; a copy with a wrong count must fail that verification.
#
# No GPU run is part of this experiment.
#
# Usage: bash experiments/integer-sqrt/check.sh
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

# naga is required too; the self-test of the shared checker fails with exit code 127 if it or
# rustc is missing.
for tool in lake python3 rustc; do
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

# The memory bound of every Lean process (ulimit -v, in KiB).
mem_kib=4194304
step "lake build of the shared evidentc library alone (repository root, no mathlib), every process under $((mem_kib / 1048576)) GiB of virtual memory"
(cd ../.. && ulimit -v "$mem_kib" && lake build)

step "lake build (checks the proofs and the negative controls), every process under $((mem_kib / 1048576)) GiB of virtual memory"
(ulimit -v "$mem_kib" && lake build)

step "no native_decide in the sources"
if grep -rn "native_decide" IntegerSqrt IntegerSqrt.lean Main.lean; then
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
if [ "$reports" -ne 58 ]; then
  echo "expected axiom reports for 58 theorems, got $reports" >&2
  exit 1
fi

step "code generation (rust, wesl, vectors, manifest)"
lake exe generate rust > out/integer_sqrt.rs
lake exe generate wesl > out/integer_sqrt.wesl
lake exe generate vectors > out/vectors.txt
lake exe generate manifest > out/manifest.json
for f in out/integer_sqrt.rs out/integer_sqrt.wesl out/vectors.txt out/manifest.json; do
  [ -s "$f" ] || { echo "generated file is empty: $f" >&2; exit 1; }
done
# The iteration count, the choice and the constants of the gain are printed as the model has
# them, and the boundary inputs are among the vectors.
[ "$(grep -cF 'for _k in 0..16u32 {' out/integer_sqrt.rs)" -eq 2 ] || { echo "out/integer_sqrt.rs: not two loops of 16 iterations" >&2; exit 1; }
grep -qF 'r = select(t, r, n < (t * t));' out/integer_sqrt.wesl || { echo "out/integer_sqrt.wesl: no select of the candidate" >&2; exit 1; }
grep -qF 'let n = ((g * g) * ((m / 2401u) + 29u)) / 7424u;' out/integer_sqrt.wesl || { echo "out/integer_sqrt.wesl: no radicand of the gain" >&2; exit 1; }
for line in 's 0 0 0' 's 1 1 1' 's 3 1 1' 's 4 2 2' 's 16785408 4096 4097' 's 4294836224 65534 65535' 's 4294836225 65535 65535' 's 4294967295 65535 65536'; do
  grep -qxF "$line" out/vectors.txt || { echo "out/vectors.txt: no line '$line'" >&2; exit 1; }
done

step "every theorem named by a proven claim is listed in Axioms.lean"
python3 - out/manifest.json Axioms.lean <<'PY'
import json, re, sys
manifest, axioms = sys.argv[1:]
listed = set(re.findall(r"^#print axioms (\S+)$", open(axioms).read(), re.M))
missing, named = [], 0
for c in json.load(open(manifest))["claims"]:
    if c["status"] != "proven":
        continue
    for name in re.findall(r"(IntegerSqrt\.[A-Za-z0-9_.]+?)(?=[,; )]|$)", c["evidence"]):
        named += 1
        if name not in listed:
            missing.append(name)
if missing or named == 0:
    sys.exit(f"theorems named by proven claims but not in Axioms.lean: {missing} (named: {named})")
print(f"theorems named by proven claims, all in Axioms.lean: {named}")
PY

step "static cost: the committed cost.json equals the generator's (scripts/cost-check.py)"
lake exe generate cost > out/cost.json
python3 ../../scripts/cost-check.py cost.json out/cost.json out/manifest.json

step "rustc compiles the emitted Rust (printed from the Rust AST; shared checker, full library build)"
bash "$checker" rust out out/integer_sqrt.rs
python3 "$tc" set "$rec" rustc "$(rustc --version | cut -d' ' -f2)"
python3 "$tc" set "$rec" host "$(uname -m) $(uname -s)"

step "naga validates the emitted WESL as WGSL (printed from the WGSL AST; shared checker)"
bash "$checker" wgsl out/integer_sqrt.wesl
python3 "$tc" set "$rec" naga-cli "$(naga --version)"

step "generate check: the proven claims are met; gain_factor_bound, which is not proven, is not"
lake exe generate check isqrt_model=proven,digit_recurrence=proven,isqrt_u32_exact=proven,variance_gain_model=proven,kernel_computes_gain=proven,rust_lowering_exact=proven,wgsl_lowering_exact=proven,negative_controls=proven
set +e
lake exe generate check isqrt_u32_exact=proven,gain_factor_bound=proven > out/check_unmet.log 2>&1
rc=$?
set -e
cat out/check_unmet.log
if [ "$rc" -ne 1 ] || ! grep -qF 'gain_factor_bound: required proven, actual unknown' out/check_unmet.log \
  || [ "$(grep -c '^  [a-z_0-9]*: required' out/check_unmet.log || true)" -ne 1 ]; then
  echo "generate check did not report exactly gain_factor_bound as unmet with exit code 1 (exit code $rc)" >&2
  exit 1
fi
echo "generate check: gain_factor_bound unmet (exit code 1), as expected"

step "the emitted Rust against the vectors, and the floating-point shortcut on this CPU against the binary32 model"
rustc --edition=2021 -Dwarnings -O vectors_cpu.rs --extern integer_sqrt=out/libinteger_sqrt.rlib -o out/vectors_cpu
./out/vectors_cpu out/vectors.txt | tee out/vectors_cpu.log
python3 "$tc" grab "$rec" vectors.isqrt out/vectors_cpu.log '^vectors: ([0-9]+) isqrt inputs'
python3 "$tc" grab "$rec" vectors.window out/vectors_cpu.log '^vectors: [0-9]+ isqrt inputs, ([0-9]+) window inputs'
python3 "$tc" grab "$rec" vectors.mismatches out/vectors_cpu.log ' window inputs, ([0-9]+) mismatches$'
python3 "$tc" grab "$rec" shortcut.wrong out/vectors_cpu.log '^shortcut: wrong on ([0-9]+) of '
python3 "$tc" grab "$rec" shortcut.differences out/vectors_cpu.log ' ([0-9]+) differences from the model$'
# The shortcut must be wrong somewhere, or the negative control shows nothing on this CPU.
if [ "$(sed -n 's/^shortcut: wrong on \([0-9]*\) of .*/\1/p' out/vectors_cpu.log)" -lt 2 ]; then
  echo "the floating-point shortcut was not wrong on the vectors" >&2
  exit 1
fi

step "negative control: twelve mutated copies of the emitted Rust each fail vectors_cpu.rs"
# mutate NAME FROM TO: a copy of the emitted Rust with every occurrence of the fixed text FROM
# replaced by TO, which must compile and make vectors_cpu exit with 1 with mismatches.
mutants=0
mutate() {
  local name="$1" dir="out/mutants/$1" code
  mkdir -p "$dir"
  python3 - "$2" "$3" out/integer_sqrt.rs "$dir/integer_sqrt.rs" <<'PY'
import sys
old, new, src, dst = sys.argv[1:]
text = open(src).read()
if text.count(old) == 0:
    sys.exit(f"the text to mutate does not occur: {old}")
open(dst, "w").write(text.replace(old, new))
PY
  rustc --edition=2021 --crate-type lib -Dwarnings --crate-name integer_sqrt "$dir/integer_sqrt.rs" -o "$dir/libinteger_sqrt.rlib"
  rustc --edition=2021 -Dwarnings -O vectors_cpu.rs --extern integer_sqrt="$dir/libinteger_sqrt.rlib" -o "$dir/vectors_cpu"
  set +e
  "$dir/vectors_cpu" out/vectors.txt > "$dir/log" 2>&1
  code=$?
  set -e
  if [ "$code" != 1 ] || ! grep -q '^vectors: .* [1-9][0-9]* mismatches$' "$dir/log"; then
    cat "$dir/log" >&2
    echo "mutant $name: exit code $code, expected 1 with mismatches" >&2
    exit 1
  fi
  mutants=$((mutants + 1))
  echo "mutant $name: $(grep -m1 '^vectors:' "$dir/log")"
}
mutate iterations 'for _k in 0..16u32 {' 'for _k in 0..15u32 {'
mutate start-bit 'let mut bit = 32768u32;' 'let mut bit = 16384u32;'
mutate bit-shift 'bit = bit >> 1u32;' 'bit = bit >> 2u32;'
mutate choice '{ r } else { t };' '{ t } else { r };'
mutate comparison 'if n < t.wrapping_mul(t)' 'if n <= t.wrapping_mul(t)'
mutate samples 'for i in 0..49u32 {' 'for i in 0..48u32 {'
mutate square 'q.wrapping_add(x.wrapping_mul(x))' 'q.wrapping_add(x)'
mutate borrow '^ 4294967295u32).wrapping_add(1u32)' '^ 4294967295u32).wrapping_add(0u32)'
mutate variance-divisor '(m / 2401u32)' '(m / 2400u32)'
mutate gain-divisor '/ 7424u32;' '/ 7425u32;'
mutate offset '.wrapping_add(29u32)' '.wrapping_add(28u32)'
mutate clamp '{ r } else { 8u32 };' '{ r } else { 9u32 };'
python3 "$tc" set "$rec" mutants.count "$mutants"

step "tested claims: the manifest states what the checks above observed"
python3 "$tc" verify "$rec" tested-claims.txt out/manifest.json
# Teeth: the manifest with a wrong count of the isqrt inputs must fail.
n=$(sed -n 's/^vectors: \([0-9]*\) isqrt inputs.*/\1/p' out/vectors_cpu.log)
python3 "$tc" teeth "$rec" tested-claims.txt out/manifest.json cpu_matches_vectors \
  "on the $n isqrt inputs" "on the $((n + 1)) isqrt inputs"

current=""
echo "All integer-sqrt checks passed."
