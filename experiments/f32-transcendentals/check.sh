#!/usr/bin/env bash
# Run the checks of the f32-transcendentals experiment.
# Exit code 0 means every check passed. On the first failure, print which check failed
# and exit with a nonzero code.
#
# Steps: the self-test of the shared checker of emitted code (scripts/check-generated.sh);
# evident-std and the shared evidentc library each on its own; the program of the natural
# logarithm, its lowerings and their proofs, and the generator (Lean core and evidentc only,
# every Lean process under a bound of 4 GiB of virtual memory); no native_decide; axioms of the
# theorems (none may trust Lean.ofReduceBool), and every theorem that a proven claim of the
# manifest names must be among them, or, for the error bound, which needs mathlib, among those
# of experiments/exp-f32/Axioms.lean, which that experiment's check.sh prints; code generation
# (log-rust, log-wesl, log-vectors, log-manifest) and the static cost of the emitted function
# against the committed log-cost.json (scripts/cost-check.py, with its negative control); rustc
# on the emitted Rust and naga on the emitted WESL (through the shared checker); the Lean
# vectors against a Python implementation with exact rational arithmetic and against ln x to 60
# digits (and a changed vector that it must reject); the emitted Rust against the Lean vectors
# (f32 results with bit equality up to NaN, scripts/f32_results.rs) and against the proven bound
# on every positive normal f32 value; and three mutated copies of the emitted Rust, each of
# which must leave the bound.
# Last, tested claims: the manifest must state what these checks observe (tool versions,
# counts; out/tested-claims.json), by scripts/tested-claims.py verify with the rules in
# tested-claims-log.txt; a copy with a wrong count must fail that verification.
#
# No GPU run is part of this experiment.
#
# Usage: bash experiments/f32-transcendentals/check.sh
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

step "lake build (checks the proofs and the #guard tests), every process under $((mem_kib / 1048576)) GiB of virtual memory"
(ulimit -v "$mem_kib" && lake build)

step "no native_decide in the sources"
if grep -rn "native_decide" F32Transcendentals F32Transcendentals.lean Main.lean; then
  echo "native_decide is not allowed (the kernel must decide concrete statements)" >&2
  exit 1
fi

step "axioms of the theorems"
axioms=$(ulimit -v "$mem_kib" && lake env lean Axioms.lean)
echo "$axioms"
# No proof here may trust the compiler (Lean.ofReduceBool).
python3 -I ../../scripts/check-axioms.py check --count 10 <<<"$axioms"

step "log: code generation (log-rust, log-wesl, log-vectors, log-manifest) and the static cost"
lake exe generate log-rust > out/log_f32.rs
lake exe generate log-wesl > out/log_f32.wesl
lake exe generate log-vectors > out/log_vectors.txt
lake exe generate log-manifest > out/log_manifest.json
for f in out/log_f32.rs out/log_f32.wesl out/log_vectors.txt out/log_manifest.json; do
  [ -s "$f" ] || { echo "generated file is empty: $f" >&2; exit 1; }
done
# The literals of the Python implementation are those of the emitted code.
for lit in 18446744073709551616. 9223372036854775808.0 1.41421356 0.3333333333333333 0.2 \
    0.14285714285714285 0.1111111111111111 0.693145751953125 0.0000014286068203094172; do
  grep -qF "($lit)" out/log_f32.rs || { echo "out/log_f32.rs lacks the literal $lit" >&2; exit 1; }
done
lake exe generate log-cost > out/log_cost.json
python3 ../../scripts/cost-check.py log-cost.json out/log_cost.json out/log_manifest.json

step "every theorem named by a proven claim is listed in Axioms.lean, or for the bound in ../exp-f32/Axioms.lean"
python3 - out/log_manifest.json Axioms.lean ../exp-f32/Axioms.lean <<'PY'
import json, re, sys
manifest, axioms, bound_axioms = sys.argv[1:]
def listed(path):
    return set(re.findall(r"^#print axioms (\S+)$", open(path).read(), re.M))
here, there = listed(axioms), listed(bound_axioms)
missing, named = [], {"here": 0, "exp-f32": 0}
for c in json.load(open(manifest))["claims"]:
    if c["status"] != "proven":
        continue
    for name in re.findall(r"\b((?:F32Transcendentals|Evidentc|ExpF32)\.[A-Za-z0-9_.?]+?)(?=[,; )]|$)", c["evidence"]):
        # The error bound needs mathlib: it is proven in experiments/exp-f32, whose check.sh
        # prints the axioms of its Axioms.lean.
        where, names = ("exp-f32", there) if name.startswith("ExpF32.") else ("here", here)
        named[where] += 1
        if name not in names:
            missing.append(f"{name} ({where})")
if missing or named["here"] == 0 or named["exp-f32"] == 0:
    sys.exit(f"theorems named by proven claims but not in the Axioms.lean that should list them: {missing} (named: {named})")
print(f"theorems named by proven claims: {named['here']} in Axioms.lean, {named['exp-f32']} in ../exp-f32/Axioms.lean")
PY

step "log: rustc compiles the emitted Rust, naga validates the emitted WESL (shared checker)"
bash "$checker" rust out out/log_f32.rs
bash "$checker" wgsl out/log_f32.wesl
python3 "$tc" set "$rec" naga-cli "$(naga --version)"

step "log: Lean vectors against a Python implementation with exact rational arithmetic, and against ln x"
python3 check_log_vectors.py out/log_vectors.txt | tee out/check_log_vectors.log
python3 "$tc" grab "$rec" check_log_vectors.py.count out/check_log_vectors.log '^Lean log vectors equal to .*: ([0-9]+)$'
python3 "$tc" grab "$rec" check_log_vectors.py.domain out/check_log_vectors.log '^positive normal vectors within .* \(60 digits\): ([0-9]+), largest'
# Teeth: the result for x = 2.0 (0x40000000, a line "1073741824 z") moved by one unit in the last
# place must be rejected.
awk '$1 == 1073741824 { $2 = $2 + 1 } { print }' out/log_vectors.txt > out/log_vectors_teeth.txt
cmp -s out/log_vectors.txt out/log_vectors_teeth.txt \
  && { echo "the negative control did not change the log vectors" >&2; exit 1; }
if python3 check_log_vectors.py out/log_vectors_teeth.txt > out/check_log_vectors_teeth.log 2>&1; then
  echo "check_log_vectors.py accepted a changed result" >&2
  exit 1
fi
grep -q '^mismatch: x=0x40000000' out/check_log_vectors_teeth.log \
  || { cat out/check_log_vectors_teeth.log >&2; echo "check_log_vectors.py failed for another reason" >&2; exit 1; }
echo "check_log_vectors.py rejects a result one unit in the last place off"

step "log: emitted Rust against the Lean vectors, and against the bound on every positive normal value"
rustc --edition=2021 -Dwarnings -O log_cpu.rs --extern log_f32=out/liblog_f32.rlib -o out/log_cpu
./out/log_cpu out/log_vectors.txt | tee out/log_cpu.log
python3 "$tc" grab "$rec" log_cpu.rs.count out/log_cpu.log '^log vectors matched by the compiled Rust log_f32: ([0-9]+)$'
python3 "$tc" grab-all "$rec" log_cpu.rs.agree. out/log_cpu.log \
  '^(?P<key>log vectors): (?P<compared>[0-9]+) results compared, (?P<nan>[0-9]+) both NaN \((?P<nan_differ>[0-9]+) of them with different bits\), (?P<mismatched>[0-9]+) mismatched$'
python3 "$tc" grab-all "$rec" log_cpu.rs. out/log_cpu.log \
  '^log (?P<key>bound): (?P<values>[0-9]+) positive normal values, (?P<outside>[0-9]+) outside 5.5u, largest relative error (?P<max_u>[0-9.]+) u at'

step "log: negative controls, each a copy of the emitted Rust with one change, must leave the bound"
# 1: the coefficient 1/5 as 1/4; 2: the increment of e at the level j = 1 as 2; 3: ln2Lo as 0.
log_mutant() {
  local name="$1" from="$2" to="$3"
  mkdir -p "out/log_$name"
  grep -qF "$from" out/log_f32.rs || { echo "log control $name: no '$from' in out/log_f32.rs" >&2; exit 1; }
  python3 -c 'import sys; t = open(sys.argv[1]).read(); open(sys.argv[2], "w").write(t.replace(sys.argv[3], sys.argv[4], 1))' \
    out/log_f32.rs "out/log_$name/log_f32.rs" "$from" "$to"
  rustc --edition=2021 --crate-type lib --crate-name log_f32 -O "out/log_$name/log_f32.rs" \
    -o "out/log_$name/liblog_f32.rlib"
  rustc --edition=2021 -Dwarnings -O log_cpu.rs --extern "log_f32=out/log_$name/liblog_f32.rlib" \
    -o "out/log_$name/log_cpu"
  set +e
  "./out/log_$name/log_cpu" --bound-only > "out/log_$name/log_cpu.log" 2>&1
  local rc=$?
  set -e
  tail -n 1 "out/log_$name/log_cpu.log"
  if [ "$rc" -ne 1 ] || ! grep -qE '^log bound: [0-9]+ positive normal values, [1-9][0-9]* outside' "out/log_$name/log_cpu.log"; then
    echo "log control $name: expected inputs outside the bound (exit code $rc)" >&2
    exit 1
  fi
}
log_mutant coeff '(0.2)' '(0.25)'
log_mutant step '(e6) + (1.0)' '(e6) + (2.0)'
log_mutant ln2lo '(0.0000014286068203094172)' '(0.0)'
echo "each negative control has inputs outside the bound"

step "log: tested claims: the manifest of log states what the checks above observed"
python3 "$tc" verify "$rec" tested-claims-log.txt out/log_manifest.json
n=$(sed -n 's/^log vectors matched by the compiled Rust log_f32: \([0-9]*\)$/\1/p' out/log_cpu.log)
python3 "$tc" teeth "$rec" tested-claims-log.txt out/log_manifest.json cpu_matches_reference \
  "the $n vector inputs" "the $((n + 1)) vector inputs"

current=""
echo "All f32-transcendentals checks passed."
