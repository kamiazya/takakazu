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
# which must leave the bound. Then the tested claims of log: its manifest must state what these
# checks observe (tool versions, counts; out/tested-claims.json), by scripts/tested-claims.py
# verify with the rules in tested-claims-log.txt; a copy with a wrong count must fail that
# verification.
# Then sin and cos (F32Transcendentals.SinCos; their bounds are ExpF32.SinCosBound in
# experiments/exp-f32): their code generation and the static cost against the committed
# sincos-cost.json, rustc and naga on the emitted code, the Lean vectors against a Python
# implementation with exact rational arithmetic and against sin x and cos x to 70 digits (and a
# changed vector that it must reject), the requirement checker on the proven claims, the emitted
# Rust against the Lean vectors and against the proven bound on every f32 value with
# |x| <= pi, the negative controls (two mutants that must leave the bound, and one, without the
# third part of the Cody-Waite split, that must give the same bits on every input of the
# domain, an equivalent mutant there), and their tested claims with the rules in
# tested-claims-sincos.txt, with a copy with a wrong count that must fail.
# Then the shading kernel sin(ln x) (F32Transcendentals.Rings; its bound is ExpF32.RingsBound in
# experiments/exp-f32): its code generation and the static cost against the committed
# rings-cost.json, rustc and naga on the emitted code, the Lean vectors against the Python
# implementations of log and sin composed and against sin(ln x) to 70 digits (and a changed
# vector that it must reject), the requirement checker on the proven claims, the emitted Rust
# against the Lean vectors and against the proven bound on every f32 value with
# 1/16 <= x <= 16, the negative controls (two mutants that must leave the bound), and its tested
# claims with the rules in tested-claims-rings.txt, with a copy with a wrong count that must fail.
# Then the two Gaussian bumps (F32Transcendentals.Bumps, two copies of the core's exponential
# spliced by Evidentc.Ir.Exp.decls; no error bound): its code generation and the static cost
# against the committed bumps-cost.json, rustc and naga on the emitted code, the requirement
# checker on the proven claims, the emitted Rust against the Lean vectors on the inputs where the
# IR program has a value (and a changed vector that it must reject), and its tested claims with the
# rules in tested-claims-bumps.txt, with a copy with a wrong count that must fail.
# Then the exponent of x read from its exponent field (F32Transcendentals.Bits, with the core's
# FExpr.exponentField): its code generation and the static cost against the committed
# bits-cost.json, rustc and naga on the emitted code, the emitted Rust against the Lean vectors
# and against floor(log2 |x|) on every finite f32 bit pattern, two negative controls (the right
# shift by 24 in the emitted Rust, and the bias 126) that must give other results, and its tested
# claims with the rules in tested-claims-bits.txt, with a copy with a wrong count that must fail.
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
python3 -I ../../scripts/check-axioms.py check --count 58 <<<"$axioms"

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

step "sin and cos: code generation (sincos-rust, sincos-wesl, sincos-vectors, sincos-manifest) and the static cost"
lake exe generate sincos-rust > out/sincos_f32.rs
lake exe generate sincos-wesl > out/sincos_f32.wesl
lake exe generate sincos-vectors > out/vectors_sincos.txt
lake exe generate sincos-manifest > out/sincos_manifest.json
for f in out/sincos_f32.rs out/sincos_f32.wesl out/vectors_sincos.txt out/sincos_manifest.json; do
  [ -s "$f" ] || { echo "generated file is empty: $f" >&2; exit 1; }
done
# The reduction truncates t, and the quadrant is chosen by comparisons of q.
grep -qF 'let ki: f32 = t.trunc();' out/sincos_f32.rs \
  || { echo "out/sincos_f32.rs does not truncate t" >&2; exit 1; }
grep -qF 'if (q) < (0.5) { s } else' out/sincos_f32.rs \
  || { echo "out/sincos_f32.rs does not choose sin by the quadrant" >&2; exit 1; }
# The literals of the Python implementation are those of the emitted code.
for lit in 0.6366197723675814 4.5 1.5707963705062866 0.00000004371138828673793 \
    0.0000000000000017151245100058819 0.16666666666666666 0.008333333333333333 \
    0.0001984126984126984 0.0000027557319223985893 0.041666666666666664 0.001388888888888889 \
    0.0000248015873015873 0.0000002755731922398589; do
  grep -qF "($lit)" out/sincos_f32.rs || { echo "out/sincos_f32.rs lacks the literal $lit" >&2; exit 1; }
  grep -qF "\"$lit\"" check_sincos.py || { echo "check_sincos.py lacks the literal $lit" >&2; exit 1; }
done

lake exe generate sincos-cost > out/sincos_cost.json
python3 ../../scripts/cost-check.py sincos-cost.json out/sincos_cost.json out/sincos_manifest.json

step "rings: code generation (rings-rust, rings-wesl, rings-vectors, rings-manifest) and the static cost"
lake exe generate rings-rust > out/rings_f32.rs
lake exe generate rings-wesl > out/rings_f32.wesl
lake exe generate rings-vectors > out/rings_vectors.txt
lake exe generate rings-manifest > out/rings_manifest.json
for f in out/rings_f32.rs out/rings_f32.wesl out/rings_vectors.txt out/rings_manifest.json; do
  [ -s "$f" ] || { echo "generated file is empty: $f" >&2; exit 1; }
done
# The kernel is the logarithm followed by sin on its result: the declaration lnx, read by the
# reduction of sin.
grep -qF 'let lnx: f32 = ((k) * (0.693145751953125)) + ((l) + ((k) * (0.0000014286068203094172)));' out/rings_f32.rs \
  || { echo "out/rings_f32.rs does not compute lnx as log_f32 does" >&2; exit 1; }
grep -qF 'let s_t: f32 = ((lnx) * (0.6366197723675814)) + (4.5);' out/rings_f32.rs \
  || { echo "out/rings_f32.rs does not reduce lnx as sin_f32 reduces x" >&2; exit 1; }
lake exe generate rings-cost > out/rings_cost.json
python3 ../../scripts/cost-check.py rings-cost.json out/rings_cost.json out/rings_manifest.json

step "bumps: code generation (bumps-rust, bumps-wesl, bumps-vectors, bumps-manifest) and the static cost"
lake exe generate bumps-rust > out/bumps_f32.rs
lake exe generate bumps-wesl > out/bumps_f32.wesl
lake exe generate bumps-vectors > out/bumps_vectors.txt
lake exe generate bumps-manifest > out/bumps_manifest.json
for f in out/bumps_f32.rs out/bumps_f32.wesl out/bumps_vectors.txt out/bumps_manifest.json; do
  [ -s "$f" ] || { echo "generated file is empty: $f" >&2; exit 1; }
done
# The two copies of the exponential, with their own prefixes, each reading its own argument.
for line in 'let ea_x: f32 = (0.0) - ((a) * (a));' 'let eb_x: f32 = (0.0) - ((b) * (b));' \
    'let ea_t: f32 = ((ea_x) * (1.4426950408889634)) + (127.5);' \
    'let eb_t: f32 = ((eb_x) * (1.4426950408889634)) + (127.5);'; do
  grep -qF "$line" out/bumps_f32.rs || { echo "out/bumps_f32.rs lacks: $line" >&2; exit 1; }
done
lake exe generate bumps-cost > out/bumps_cost.json
python3 ../../scripts/cost-check.py bumps-cost.json out/bumps_cost.json out/bumps_manifest.json

step "bits: code generation (bits-rust, bits-wesl, bits-vectors, bits-manifest) and the static cost"
lake exe generate bits-rust > out/exponent_f32.rs
lake exe generate bits-wesl > out/exponent_f32.wesl
lake exe generate bits-vectors > out/bits_vectors.txt
lake exe generate bits-manifest > out/bits_manifest.json
for f in out/exponent_f32.rs out/exponent_f32.wesl out/bits_vectors.txt out/bits_manifest.json; do
  [ -s "$f" ] || { echo "generated file is empty: $f" >&2; exit 1; }
done
# The exponent field is read from the bits of x, shifted right by 23 and masked to 8 bits.
grep -qF '(((x.to_bits() >> 23u32) & 255u32) as f32) - (127.)' out/exponent_f32.rs \
  || { echo "out/exponent_f32.rs does not read the exponent field of x" >&2; exit 1; }
grep -qF 'return (f32((bitcast<u32>(x) >> 23u) & 255u)) - (127.);' out/exponent_f32.wesl \
  || { echo "out/exponent_f32.wesl does not read the exponent field of x" >&2; exit 1; }
lake exe generate bits-cost > out/bits_cost.json
python3 ../../scripts/cost-check.py bits-cost.json out/bits_cost.json out/bits_manifest.json

step "every theorem named by a proven claim is listed in Axioms.lean, or for the bounds in ../exp-f32/Axioms.lean"
python3 - Axioms.lean ../exp-f32/Axioms.lean out/log_manifest.json out/sincos_manifest.json \
  out/rings_manifest.json out/bumps_manifest.json out/bits_manifest.json <<'PY'
import json, re, sys
axioms, bound_axioms, *manifests = sys.argv[1:]
def listed(path):
    return set(re.findall(r"^#print axioms (\S+)$", open(path).read(), re.M))
here, there = listed(axioms), listed(bound_axioms)
missing, named = [], {"here": 0, "exp-f32": 0}
for manifest in manifests:
    for c in json.load(open(manifest))["claims"]:
        if c["status"] != "proven":
            continue
        for name in re.findall(r"\b((?:F32Transcendentals|Evidentc|ExpF32)\.[A-Za-z0-9_.?]+?)(?=[,; )]|$)", c["evidence"]):
            # The error bounds need mathlib: they are proven in experiments/exp-f32, whose
            # check.sh prints the axioms of its Axioms.lean.
            where, names = ("exp-f32", there) if name.startswith("ExpF32.") else ("here", here)
            # A module named in the text (`module ExpF32.SinCosBound`) is not a theorem.
            if any(n.startswith(name + ".") for n in names):
                continue
            named[where] += 1
            if name not in names:
                missing.append(f"{manifest}: {name} ({where})")
if missing or named["here"] == 0 or named["exp-f32"] == 0:
    sys.exit(f"theorems named by proven claims but not in the Axioms.lean that should list them: {missing} (named: {named})")
print(f"theorems named by proven claims: {named['here']} in Axioms.lean, {named['exp-f32']} in ../exp-f32/Axioms.lean")
PY

step "sin and cos: rustc and naga on the emitted code (shared checker)"
bash "$checker" rust out out/sincos_f32.rs
bash "$checker" wgsl out/sincos_f32.wesl
python3 "$tc" set "$rec" naga-cli "$(naga --version)"

step "sin and cos: Lean vectors against a Python implementation, and against sin x, cos x to 70 digits"
python3 check_sincos.py out/vectors_sincos.txt | tee out/check_sincos.log
python3 "$tc" grab "$rec" check_sincos.py.count out/check_sincos.log '^Lean vectors equal to .*: ([0-9]+)$'
python3 "$tc" grab "$rec" check_sincos.py.domain out/check_sincos.log '^vectors with .* \(70 digits\): ([0-9]+), largest'
# Teeth: the vectors with sin(1.0) (a line "1065353216 s c") moved up by one unit in the last
# place must be rejected.
awk '$1 == 1065353216 { $2 = $2 + 1 } { print }' out/vectors_sincos.txt > out/vectors_sincos_teeth.txt
cmp -s out/vectors_sincos.txt out/vectors_sincos_teeth.txt \
  && { echo "the negative control did not change the vectors" >&2; exit 1; }
if python3 check_sincos.py out/vectors_sincos_teeth.txt > out/check_sincos_teeth.log 2>&1; then
  echo "check_sincos.py accepted a changed result" >&2
  exit 1
fi
grep -q '^mismatch: sin x=0x3f800000' out/check_sincos_teeth.log \
  || { cat out/check_sincos_teeth.log >&2; echo "check_sincos.py failed for another reason" >&2; exit 1; }
echo "check_sincos.py rejects a result one unit in the last place off"
lake exe generate sincos-check sincos_ir_value=proven,sincos_bounded_error=proven,sincos_rust_ast_denotes_program=proven

step "sin and cos: the emitted Rust against the Lean vectors, and the proven bound on every f32 with |x| <= pi"
rustc --edition=2021 -Dwarnings -O sincos_cpu.rs --extern sincos_f32=out/libsincos_f32.rlib -o out/sincos_cpu
./out/sincos_cpu vectors out/vectors_sincos.txt | tee out/sincos_cpu_vectors.log
python3 "$tc" grab "$rec" sincos_cpu.rs.count out/sincos_cpu_vectors.log '^vectors matched by the compiled Rust sin_f32 and cos_f32: ([0-9]+)$'
python3 "$tc" grab-all "$rec" sincos_cpu.rs.agree. out/sincos_cpu_vectors.log \
  '^(?P<key>sin vectors|cos vectors): (?P<compared>[0-9]+) results compared, (?P<nan>[0-9]+) both NaN \((?P<nan_differ>[0-9]+) of them with different bits\), (?P<mismatched>[0-9]+) mismatched$'
./out/sincos_cpu bound | tee out/sincos_cpu_bound.log
sincos_bound_re='^bound (?P<key>sin|cos): (?P<values>[0-9]+) values, (?P<outside>[0-9]+) outside 4\.2u \+ 2\^-40, largest relative error (?P<max_u>[0-9.]+) u, (?P<max_ulp>[0-9.]+) ULP$'
python3 "$tc" grab-all "$rec" sincos_cpu.rs.bound. out/sincos_cpu_bound.log "$sincos_bound_re"

step "sin and cos: negative controls, the mutants of F32Transcendentals.SinCosMutant"
# The quadrants exchanged, and the last coefficient of the sin polynomial dropped: each must
# leave the proven bound on some input (sincos_cpu.rs bound exits with 1).
for m in quadrant no-sin9; do
  mkdir -p "out/mutant-$m"
  lake exe generate sincos-mutant "$m" > "out/mutant-$m/sincos_f32.rs"
  bash "$checker" rust "out/mutant-$m" "out/mutant-$m/sincos_f32.rs"
  rustc --edition=2021 -Dwarnings -O sincos_cpu.rs --extern sincos_f32="out/mutant-$m/libsincos_f32.rlib" \
    -o "out/mutant-$m/sincos_cpu"
  set +e
  "./out/mutant-$m/sincos_cpu" bound > "out/mutant-$m/bound.log" 2>&1
  rc=$?
  set -e
  grep '^bound ' "out/mutant-$m/bound.log"
  [ "$rc" -eq 1 ] || { echo "the mutant $m was not caught (exit code $rc)" >&2; exit 1; }
  python3 "$tc" grab-all "$rec" "mutant.$m." "out/mutant-$m/bound.log" "$sincos_bound_re"
done
# Without the third part of the Cody-Waite split: predicted to give the same bits as the
# program on every input of the domain, an equivalent mutant there.
mkdir -p out/mutant-no-lo
lake exe generate sincos-mutant no-lo > out/mutant-no-lo/sincos_mutant.rs
bash "$checker" rust out/mutant-no-lo out/mutant-no-lo/sincos_mutant.rs
rustc --edition=2021 -Dwarnings -O sincos_same.rs --extern sincos_f32=out/libsincos_f32.rlib \
  --extern sincos_mutant=out/mutant-no-lo/libsincos_mutant.rlib -o out/sincos_same
./out/sincos_same | tee out/mutant-no-lo/same.log
python3 "$tc" grab-all "$rec" mutant.no-lo. out/mutant-no-lo/same.log \
  '^(?P<key>same sin|same cos): (?P<compared>[0-9]+) results compared, (?P<nan>[0-9]+) both NaN \((?P<nan_differ>[0-9]+) of them with different bits\), (?P<mismatched>[0-9]+) mismatched$'

step "sin and cos: tested claims: the manifest of sin and cos states what the checks above observed"
python3 "$tc" verify "$rec" tested-claims-sincos.txt out/sincos_manifest.json
# Teeth: the manifest with a wrong count of the inputs of [-pi, pi] measured for sin and cos.
n=$(sed -n 's/^bound sin: \([0-9]*\) values.*/\1/p' out/sincos_cpu_bound.log)
python3 "$tc" teeth "$rec" tested-claims-sincos.txt out/sincos_manifest.json sincos_cpu_within_bound \
  "the $n f32 values" "the $((n + 1)) f32 values"

step "rings: rustc and naga on the emitted code (shared checker)"
bash "$checker" rust out out/rings_f32.rs
bash "$checker" wgsl out/rings_f32.wesl
python3 "$tc" set "$rec" naga-cli "$(naga --version)"

step "rings: Lean vectors against a Python implementation, and against sin(ln x) to 70 digits"
python3 check_rings.py out/rings_vectors.txt | tee out/check_rings.log
python3 "$tc" grab "$rec" check_rings.py.count out/check_rings.log '^Lean rings vectors equal to .*: ([0-9]+)$'
python3 "$tc" grab "$rec" check_rings.py.range out/check_rings.log '^vectors with 1/16 .* \(70 digits\): ([0-9]+), largest'
python3 "$tc" grab "$rec" check_rings.py.max_u out/check_rings.log '^vectors with 1/16 .*, largest absolute error ([0-9.]+) u$'
# Teeth: the result for x = 2.0 (a line "1073741824 z") moved by one unit in the last place must
# be rejected.
awk '$1 == 1073741824 { $2 = $2 + 1 } { print }' out/rings_vectors.txt > out/rings_vectors_teeth.txt
cmp -s out/rings_vectors.txt out/rings_vectors_teeth.txt \
  && { echo "the negative control did not change the rings vectors" >&2; exit 1; }
if python3 check_rings.py out/rings_vectors_teeth.txt > out/check_rings_teeth.log 2>&1; then
  echo "check_rings.py accepted a changed result" >&2
  exit 1
fi
grep -q '^mismatch: x=0x40000000' out/check_rings_teeth.log \
  || { cat out/check_rings_teeth.log >&2; echo "check_rings.py failed for another reason" >&2; exit 1; }
echo "check_rings.py rejects a result one unit in the last place off"
lake exe generate rings-check rings_ir_value=proven,rings_bounded_error=proven,rings_rust_ast_denotes_program=proven

step "rings: the emitted Rust against the Lean vectors, and the proven bound on every f32 with 1/16 <= x <= 16"
rustc --edition=2021 -Dwarnings -O rings_cpu.rs --extern rings_f32=out/librings_f32.rlib -o out/rings_cpu
./out/rings_cpu vectors out/rings_vectors.txt | tee out/rings_cpu_vectors.log
python3 "$tc" grab "$rec" rings_cpu.rs.count out/rings_cpu_vectors.log '^vectors matched by the compiled Rust rings_f32: ([0-9]+)$'
python3 "$tc" grab-all "$rec" rings_cpu.rs.agree. out/rings_cpu_vectors.log \
  '^(?P<key>rings vectors): (?P<compared>[0-9]+) results compared, (?P<nan>[0-9]+) both NaN \((?P<nan_differ>[0-9]+) of them with different bits\), (?P<mismatched>[0-9]+) mismatched$'
./out/rings_cpu bound | tee out/rings_cpu_bound.log
rings_bound_re='^rings (?P<key>bound): (?P<values>[0-9]+) values, (?P<outside>[0-9]+) outside 4\.2u \+ 5\.5u \|ln x\| \+ 2\^-40, largest absolute error (?P<abs_u>[0-9.]+) u \(x=0x[0-9a-f]+\), (?P<ulp>[0-9.]+) ULP \(x=0x[0-9a-f]+\), largest relative error (?P<rel_u>[0-9.]+) u \(x=0x[0-9a-f]+\)$'
python3 "$tc" grab-all "$rec" rings_cpu.rs. out/rings_cpu_bound.log "$rings_bound_re"

step "rings: negative controls, the mutants of F32Transcendentals.RingsMutant"
# cos in place of sin, and the low part of ln 2 dropped: each must leave the proven bound on
# some input (rings_cpu.rs bound exits with 1).
for m in cos no-ln2lo; do
  mkdir -p "out/rings-mutant-$m"
  lake exe generate rings-mutant "$m" > "out/rings-mutant-$m/rings_f32.rs"
  bash "$checker" rust "out/rings-mutant-$m" "out/rings-mutant-$m/rings_f32.rs"
  rustc --edition=2021 -Dwarnings -O rings_cpu.rs --extern rings_f32="out/rings-mutant-$m/librings_f32.rlib" \
    -o "out/rings-mutant-$m/rings_cpu"
  set +e
  "./out/rings-mutant-$m/rings_cpu" bound > "out/rings-mutant-$m/bound.log" 2>&1
  rc=$?
  set -e
  grep '^rings bound' "out/rings-mutant-$m/bound.log"
  [ "$rc" -eq 1 ] || { echo "the mutant $m was not caught (exit code $rc)" >&2; exit 1; }
  python3 "$tc" grab-all "$rec" "mutant.$m." "out/rings-mutant-$m/bound.log" "$rings_bound_re"
done

step "rings: tested claims: the manifest of the kernel states what the checks above observed"
python3 "$tc" verify "$rec" tested-claims-rings.txt out/rings_manifest.json
# Teeth: the manifest with a wrong count of the inputs of the range.
n=$(sed -n 's/^rings bound: \([0-9]*\) values.*/\1/p' out/rings_cpu_bound.log)
python3 "$tc" teeth "$rec" tested-claims-rings.txt out/rings_manifest.json rings_cpu_within_bound \
  "the $n f32 values" "the $((n + 1)) f32 values"

step "bumps: rustc and naga on the emitted code (shared checker)"
bash "$checker" rust out out/bumps_f32.rs
bash "$checker" wgsl out/bumps_f32.wesl
python3 "$tc" set "$rec" naga-cli "$(naga --version)"
lake exe generate bumps-check bumps_ir_value=proven,bumps_rust_ast_denotes_program=proven,bumps_wgsl_ast_denotes_program=proven

step "bumps: the emitted Rust against the Lean vectors, on the inputs where the IR program has a value"
rustc --edition=2021 -Dwarnings -O bumps_cpu.rs --extern bumps_f32=out/libbumps_f32.rlib -o out/bumps_cpu
./out/bumps_cpu out/bumps_vectors.txt | tee out/bumps_cpu.log
python3 "$tc" grab "$rec" bumps_cpu.rs.count out/bumps_cpu.log '^vectors matched by the compiled Rust bumps_f32: ([0-9]+) '
python3 "$tc" grab "$rec" bumps_cpu.rs.none out/bumps_cpu.log '^vectors matched by the compiled Rust bumps_f32: [0-9]+ \(([0-9]+) without a value skipped\)$'
python3 "$tc" grab-all "$rec" bumps_cpu.rs.agree. out/bumps_cpu.log \
  '^(?P<key>bumps vectors): (?P<compared>[0-9]+) results compared, (?P<nan>[0-9]+) both NaN \((?P<nan_differ>[0-9]+) of them with different bits\), (?P<mismatched>[0-9]+) mismatched$'
# Teeth: the result for (a, b) = (0, 0) (a line "0 0 z") moved by one unit in the last place must
# be rejected.
awk '$1 == 0 && $2 == 0 { $3 = $3 + 1 } { print }' out/bumps_vectors.txt > out/bumps_vectors_teeth.txt
cmp -s out/bumps_vectors.txt out/bumps_vectors_teeth.txt \
  && { echo "the negative control did not change the bumps vectors" >&2; exit 1; }
if ./out/bumps_cpu out/bumps_vectors_teeth.txt > out/bumps_cpu_teeth.log 2>&1; then
  echo "bumps_cpu.rs accepted a changed result" >&2
  exit 1
fi
grep -q '^mismatch: a=0x00000000 b=0x00000000' out/bumps_cpu_teeth.log \
  || { cat out/bumps_cpu_teeth.log >&2; echo "bumps_cpu.rs failed for another reason" >&2; exit 1; }
echo "bumps_cpu.rs rejects a result one unit in the last place off"

step "bumps: tested claims: the manifest of the kernel states what the checks above observed"
python3 "$tc" verify "$rec" tested-claims-bumps.txt out/bumps_manifest.json
# Teeth: the manifest with a wrong count of the vectors with a value.
n=$(sed -n 's/^vectors matched by the compiled Rust bumps_f32: \([0-9]*\) .*/\1/p' out/bumps_cpu.log)
python3 "$tc" teeth "$rec" tested-claims-bumps.txt out/bumps_manifest.json bumps_cpu_matches_reference \
  "on the $n vector inputs" "on the $((n + 1)) vector inputs"

step "bits: rustc and naga on the emitted code (shared checker)"
bash "$checker" rust out out/exponent_f32.rs
bash "$checker" wgsl out/exponent_f32.wesl
python3 "$tc" set "$rec" naga-cli "$(naga --version)"

step "bits: the emitted Rust against the Lean vectors, and against floor(log2 |x|) on every finite f32"
rustc --edition=2021 -Dwarnings -O bits_cpu.rs --extern exponent_f32=out/libexponent_f32.rlib -o out/bits_cpu
./out/bits_cpu vectors out/bits_vectors.txt | tee out/bits_cpu_vectors.log
python3 "$tc" grab-all "$rec" bits_cpu.rs.agree. out/bits_cpu_vectors.log \
  '^(?P<key>bits vectors): (?P<compared>[0-9]+) results compared, (?P<nan>[0-9]+) both NaN \((?P<nan_differ>[0-9]+) of them with different bits\), (?P<mismatched>[0-9]+) mismatched$'
python3 "$tc" grab "$rec" bits_cpu.rs.without out/bits_cpu_vectors.log '^bits vectors without an IR value: ([0-9]+)$'
./out/bits_cpu exponent | tee out/bits_cpu_exponent.log
bits_exponent_re='^(?P<key>exponent): (?P<values>[0-9]+) finite values: (?P<normal>[0-9]+) normal, (?P<low>[0-9]+) zero or subnormal; (?P<mismatched>[0-9]+) mismatched; (?P<high>[0-9]+) infinite or NaN, (?P<high128>[0-9]+) of them 128$'
python3 "$tc" grab-all "$rec" bits_cpu.rs. out/bits_cpu_exponent.log "$bits_exponent_re"

for m in shift bias; do
  step "bits: negative control, the mutant $m, must give other results"
  mkdir -p "out/bits-mutant-$m"
  lake exe generate bits-mutant "$m" > "out/bits-mutant-$m/exponent_f32.rs"
  case "$m" in
    shift) want='>> 24u32' ;;
    bias) want='- (126.)' ;;
  esac
  grep -qF -e "$want" "out/bits-mutant-$m/exponent_f32.rs" \
    || { echo "the mutant $m lacks: $want" >&2; exit 1; }
  bash "$checker" rust "out/bits-mutant-$m" "out/bits-mutant-$m/exponent_f32.rs"
  rustc --edition=2021 -Dwarnings -O bits_cpu.rs --extern "exponent_f32=out/bits-mutant-$m/libexponent_f32.rlib" \
    -o "out/bits-mutant-$m/bits_cpu"
  set +e
  "./out/bits-mutant-$m/bits_cpu" exponent > "out/bits-mutant-$m/exponent.log" 2>&1
  rc=$?
  set -e
  cat "out/bits-mutant-$m/exponent.log"
  [ "$rc" -eq 1 ] || { echo "the mutant $m was not caught (exit code $rc)" >&2; exit 1; }
  python3 "$tc" grab-all "$rec" "mutant.$m." "out/bits-mutant-$m/exponent.log" "$bits_exponent_re"
done

step "bits: tested claims: the manifest of the exponent states what the checks above observed"
python3 "$tc" verify "$rec" tested-claims-bits.txt out/bits_manifest.json
# Teeth: the manifest with a wrong count of the finite bit patterns.
n=$(sed -n 's/^exponent: \([0-9]*\) finite values.*/\1/p' out/bits_cpu_exponent.log)
python3 "$tc" teeth "$rec" tested-claims-bits.txt out/bits_manifest.json bits_cpu_exponent \
  "every one of the $n finite f32 bit patterns" "every one of the $((n + 1)) finite f32 bit patterns"

current=""
echo "All f32-transcendentals checks passed."
