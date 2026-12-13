#!/usr/bin/env bash
# Run the checks of the decimal experiment.
# Exit code 0 means every check passed. On the first failure, print which check failed
# and exit with a nonzero code.
#
# Steps: the self-test of the shared checker of emitted code (scripts/check-generated.sh);
# evident-std and the shared evidentc library each on its own; the proofs, the concrete
# instances (Decimal.Examples, decided by the kernel) and the generator (Lean core, evidentc,
# experiments/fixed-point and experiments/overflow-policy, no mathlib, every Lean process under
# a bound of 3 GiB of resident memory); no native_decide; axioms of the theorems (none may trust
# Lean.ofReduceBool), and every theorem that a proven claim of the manifest names must be among
# them; code generation (rust, wesl, vectors, manifest; `generate vectors` fails unless every
# result of every program equals the decimal model); the vectors against Python's decimal
# module (check_vectors.py); the static cost of the emitted functions against the committed
# cost.json (scripts/cost-check.py, with its negative control); rustc on the emitted Rust and
# naga on the emitted WESL (through the shared checker); the requirement checker (the proven
# claims met; mul_rescale_programs_all_arguments, which is not proven, unmet); the emitted Rust
# against the vectors and against a reference in wider integers on pseudo-random inputs
# (vectors_cpu.rs); and seven mutated copies of the emitted Rust, which must each make
# vectors_cpu.rs fail on the vectors.
# Last, tested claims: the manifest must state what these checks observe (tool versions,
# counts; out/tested-claims.json), by scripts/tested-claims.py verify with the rules in
# tested-claims.txt; a copy with a wrong count must fail that verification.
#
# The emitted WGSL is validated, not run: there is no GPU run of this experiment.
#
# Usage: bash experiments/decimal/check.sh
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

# The memory bound of every Lean process: resident memory, in KiB (scripts/lean-mem.py, which
# stops the command as soon as one of its processes is over it). The bound of virtual memory
# only stops a runaway allocation between two readings of the resident memory.
rss_kib=3145728
vm_kib=67108864
lean_mem="python3 -I $PWD/../../scripts/lean-mem.py"
step "lake build of the shared evidentc library alone (repository root, no mathlib), every process under $((rss_kib / 1048576)) GiB of resident memory"
(cd ../.. && $lean_mem "$rss_kib" --vm-kib "$vm_kib" -- lake build)

step "lake build (checks the proofs and the concrete instances), every process under $((rss_kib / 1048576)) GiB of resident memory"
$lean_mem "$rss_kib" --vm-kib "$vm_kib" -- lake build

step "no native_decide in the sources"
if grep -rn "native_decide" Decimal Decimal.lean Main.lean; then
  echo "native_decide is not allowed (the kernel must decide concrete statements)" >&2
  exit 1
fi

step "axioms of the theorems"
axioms=$($lean_mem "$rss_kib" --vm-kib "$vm_kib" -- lake env lean Axioms.lean)
echo "$axioms"
# No proof here may trust the compiler (Lean.ofReduceBool).
python3 -I ../../scripts/check-axioms.py check --count 72 <<<"$axioms"

step "code generation (rust, wesl, vectors, manifest)"
lake exe generate rust > out/decimal.rs
lake exe generate wesl > out/decimal.wesl
lake exe generate vectors > out/vectors.txt
lake exe generate manifest > out/manifest.json
for f in out/decimal.rs out/decimal.wesl out/vectors.txt out/manifest.json; do
  [ -s "$f" ] || { echo "generated file is empty: $f" >&2; exit 1; }
done
python3 "$tc" set "$rec" vectors.count "$(wc -l < out/vectors.txt | tr -d ' ')"
# The scale factor and the bound of the rescaling are printed as the formats prescribe.
grep -qF 'let q0 = t0 / 100u32;' out/decimal.rs || { echo "out/decimal.rs: no division by 100 in dec2_mul" >&2; exit 1; }
grep -qF 'm < 21474837u' out/decimal.wesl || { echo "out/decimal.wesl: no bound 21474837 in dec2_to_dec4" >&2; exit 1; }

step "every theorem named by a proven claim is listed in Axioms.lean"
python3 - out/manifest.json Axioms.lean <<'PY'
import json, re, sys
manifest, axioms = sys.argv[1:]
listed = set(re.findall(r"^#print axioms (\S+)$", open(axioms).read(), re.M))
missing, named = [], 0
for c in json.load(open(manifest))["claims"]:
    if c["status"] != "proven":
        continue
    for name in re.findall(r"(Decimal\.[A-Za-z0-9_.]+?)(?=[,; )]|$)", c["evidence"]):
        named += 1
        if name not in listed:
            missing.append(name)
if missing or named == 0:
    sys.exit(f"theorems named by proven claims but not in Axioms.lean: {missing} (named: {named})")
print(f"theorems named by proven claims, all in Axioms.lean: {named}")
PY

step "the vectors against Python's decimal module (check_vectors.py)"
python3 check_vectors.py out/vectors.txt | tee out/check_vectors.log
python3 "$tc" grab "$rec" python.count out/check_vectors.log "^Lean vectors compared with Python's decimal module: ([0-9]+), [0-9]+ mismatches\$"
python3 "$tc" grab "$rec" python.mismatches out/check_vectors.log "^Lean vectors compared with Python's decimal module: [0-9]+, ([0-9]+) mismatches\$"

step "static cost: the committed cost.json equals the generator's (scripts/cost-check.py)"
lake exe generate cost > out/cost.json
python3 ../../scripts/cost-check.py cost.json out/cost.json out/manifest.json

step "rustc compiles the emitted Rust (printed from the Rust AST; shared checker, full library build)"
bash "$checker" rust out out/decimal.rs
python3 "$tc" set "$rec" rustc "$(rustc --version | cut -d' ' -f2)"
python3 "$tc" set "$rec" host "$(uname -m) $(uname -s)"

step "naga validates the emitted WESL as WGSL (printed from the WGSL AST; shared checker)"
bash "$checker" wgsl out/decimal.wesl
python3 "$tc" set "$rec" naga-cli "$(naga --version)"

step "generate check: the proven claims are met; mul_rescale_programs_all_arguments, which is not proven, is not"
lake exe generate check tenth_not_dyadic=proven,fixed_overflow_explicit=proven,fixed_add_sub_exact=proven,fixed_mul_rounded=proven,fixed_rescale=proven,fixed_conversions=proven,float_cohorts=proven,float_add_exact=proven,float_round=proven,add_program_proven=proven,lowering_exact_rust=proven,lowering_exact_wesl=proven,programs_known_arguments=proven
set +e
lake exe generate check add_program_proven=proven,mul_rescale_programs_all_arguments=proven > out/check_unmet.log 2>&1
rc=$?
set -e
cat out/check_unmet.log
if [ "$rc" -ne 1 ] || ! grep -qF 'mul_rescale_programs_all_arguments: required proven, actual unknown' out/check_unmet.log \
  || [ "$(grep -c '^  [a-z_0-9]*: required' out/check_unmet.log || true)" -ne 1 ]; then
  echo "generate check did not report exactly mul_rescale_programs_all_arguments as unmet with exit code 1 (exit code $rc)" >&2
  exit 1
fi
echo "generate check: mul_rescale_programs_all_arguments unmet (exit code 1), as expected"

step "the emitted Rust against the vectors and against the reference in wider integers"
rustc --edition=2021 -Dwarnings -O vectors_cpu.rs --extern decimal=out/libdecimal.rlib -o out/vectors_cpu
./out/vectors_cpu out/vectors.txt | tee out/vectors_cpu.log
python3 "$tc" grab "$rec" cpu.vectors out/vectors_cpu.log '^vectors: ([0-9]+) lines, [0-9]+ mismatches$'
python3 "$tc" grab "$rec" cpu.vectors.mismatches out/vectors_cpu.log '^vectors: [0-9]+ lines, ([0-9]+) mismatches$'
python3 "$tc" grab "$rec" cpu.reference out/vectors_cpu.log '^reference comparison: ([0-9]+) argument pairs'
python3 "$tc" grab "$rec" cpu.reference.mismatched out/vectors_cpu.log '^reference comparison: .*, ([0-9]+) mismatched$'

step "negative control: seven mutated copies of the emitted Rust each fail vectors_cpu.rs on the vectors"
# mutate NAME FROM TO: a copy of the emitted Rust with the fixed text FROM, which must occur
# exactly once, replaced by TO; it must compile and make vectors_cpu exit with 1, with
# mismatches on the vectors.
mutants=0
mutate() {
  local name="$1" dir="out/mutants/$1" code
  mkdir -p "$dir"
  python3 - "$2" "$3" out/decimal.rs "$dir/decimal.rs" <<'PY'
import sys
old, new, src, dst = sys.argv[1:]
text = open(src).read()
if text.count(old) != 1:
    sys.exit(f"the text to mutate occurs {text.count(old)} times: {old}")
open(dst, "w").write(text.replace(old, new))
PY
  rustc --edition=2021 --crate-type lib -Dwarnings --crate-name decimal "$dir/decimal.rs" -o "$dir/libdecimal.rlib"
  rustc --edition=2021 -Dwarnings -O vectors_cpu.rs --extern decimal="$dir/libdecimal.rlib" -o "$dir/vectors_cpu"
  set +e
  "$dir/vectors_cpu" out/vectors.txt > "$dir/log" 2>&1
  code=$?
  set -e
  if [ "$code" != 1 ] || ! grep -qE '^vectors: [0-9]+ lines, [1-9][0-9]* mismatches$' "$dir/log"; then
    cat "$dir/log" >&2
    echo "mutant $name: exit code $code, expected 1 with mismatches on the vectors" >&2
    exit 1
  fi
  mutants=$((mutants + 1))
  echo "mutant $name: $(grep -m1 '^vectors:' "$dir/log")"
}
# dec2_mul: a tie rounds up instead of to the even neighbour.
mutate mul-ties-up '{ ql & 1u32 }' '{ 1u32 }'
# dec2_mul: the quotient is never rounded up.
mutate mul-round-down 'let rl = ql.wrapping_add(if 100u32 < r0.wrapping_add(r0) { 1u32 }' 'let rl = ql.wrapping_add(if 100u32 < r0.wrapping_add(r0) { 0u32 }'
# dec2_mul: no range check of the low word of the rounded magnitude.
mutate mul-no-low-check 'if rl < neg.wrapping_add(2147483648u32) { 1u32 } else { 0u32 }' 'if rl < neg.wrapping_add(2147483648u32) { 1u32 } else { 1u32 }'
# dec2_mul: no check of the high word of the rounded magnitude.
mutate mul-no-high-check 'let ok = if rh == 0u32 {' 'let ok = if rh == rh {'
# dec4_to_dec2: a tie rounds up instead of to the even neighbour.
mutate down-ties-up '{ q & 1u32 }' '{ 1u32 }'
# dec2_to_dec4: the scale factor 10 instead of 100.
mutate up-scale 'x.wrapping_mul(100u32)' 'x.wrapping_mul(10u32)'
# dec2_to_dec4: a bound that is one too large.
mutate up-bound 'm < 21474837u32' 'm < 21474838u32'
[ "$mutants" -eq 7 ] || { echo "expected 7 mutants, ran $mutants" >&2; exit 1; }
python3 "$tc" set "$rec" mutants.count "$mutants"

step "tested claims: the manifest states what the checks above observed"
python3 "$tc" verify "$rec" tested-claims.txt out/manifest.json
# Teeth: the manifest with a wrong count of the vectors must fail.
n=$(sed -n 's/^vectors: \([0-9]*\) lines.*/\1/p' out/vectors_cpu.log)
python3 "$tc" teeth "$rec" tested-claims.txt out/manifest.json cpu_matches_reference \
  "equal the vectors on the $n vector argument lists" "equal the vectors on the $((n + 1)) vector argument lists"

current=""
echo "All decimal checks passed."
