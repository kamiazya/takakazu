#!/usr/bin/env bash
# Run the checks of the float-float experiment.
# Exit code 0 means every check passed. On the first failure, print which check failed
# and exit with a nonzero code.
#
# Steps: the self-test of the shared checker of emitted code (scripts/check-generated.sh);
# evident-std and the shared evidentc library each on its own; the mathlib build cache; the
# definitions (FloatFloat.Defs, Lean core, evidentc and experiments/two-sum only) and the
# generator executable, every Lean process under a bound of 3 GiB of resident memory; the proofs
# (FloatFloat.Proof.*, with mathlib and experiments/binary32-real; the negative controls of
# FloatFloat.Proof.Controls are part of them), every Lean process under 6 GiB; no native_decide;
# axioms of the theorems (none may trust Lean.ofReduceBool), and every theorem that a proven
# claim of the manifest names must be among them; code generation (rust, wesl, vectors,
# manifest); the static cost of the emitted functions against the committed cost.json
# (scripts/cost-check.py, with its negative control); rustc on the emitted Rust and naga on the
# emitted WESL (through the shared checker); the requirement checker (the proven claims met;
# not_covered, which is unknown, unmet); the emitted Rust against the vectors (bit equality up
# to NaN, scripts/f32_results.rs, with the counts of NaN words and of those with different
# bits), the bounds on pseudo-random inputs, the negative controls and the measurement
# (vectors_cpu.rs); a control of that equality (a NaN of other bits matches; a NaN word changed
# to +0, and a +0 word changed to a NaN, each mismatch); and eight mutated copies of the
# emitted Rust, each of which must make vectors_cpu.rs fail.
# Last, tested claims: the manifest must state what these checks observe (tool versions,
# counts; out/tested-claims.json), by scripts/tested-claims.py verify with the rules in
# tested-claims.txt; a copy with a wrong count must fail that verification.
#
# The GPU run is by hand: bash ../../tests/gpu-conformance/run-float-float.sh after this script.
#
# Usage: bash experiments/float-float/check.sh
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

# rustc and naga are required too; the self-test of the shared checker fails with exit code 127
# if either is missing.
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
$lean_mem "$rss_core_kib" --vm-kib "$vm_kib" -- lake build FloatFloat.Defs FloatFloat.Proof.Controls generate

step "lake build (checks the proofs and the negative controls), every process under $((rss_mathlib_kib / 1048576)) GiB of resident memory"
$lean_mem "$rss_mathlib_kib" --vm-kib "$vm_kib" -- lake build

step "no native_decide in the sources"
if grep -rn "native_decide" FloatFloat FloatFloat.lean Main.lean; then
  echo "native_decide is not allowed (the kernel must decide concrete statements)" >&2
  exit 1
fi

step "axioms of the theorems"
axioms=$($lean_mem "$rss_mathlib_kib" --vm-kib "$vm_kib" -- lake env lean Axioms.lean)
echo "$axioms"
# Lean's three standard axioms only: no proof here may trust Lean.ofReduceBool.
python3 -I ../../scripts/check-axioms.py check --count 35 <<<"$axioms"

step "code generation (rust, wesl, vectors, manifest)"
lake exe generate rust > out/float_float.rs
lake exe generate wesl > out/float_float.wesl
lake exe generate vectors > out/vectors.txt
lake exe generate manifest > out/manifest.json
for f in out/float_float.rs out/float_float.wesl out/vectors.txt out/manifest.json; do
  [ -s "$f" ] || { echo "generated file is empty: $f" >&2; exit 1; }
done
# The operations are printed in the order of the algorithms, without reassociation.
grep -qF 'let sap: f32 = (sh) - (yh);' out/float_float.rs || { echo "out/float_float.rs: no sap = sh - yh" >&2; exit 1; }
grep -qF 'let c: f32 = (sl) + (th);' out/float_float.wesl || { echo "out/float_float.wesl: no c = sl + th" >&2; exit 1; }
grep -qF 'let ca: f32 = (4097.) * (xh);' out/float_float.wesl || { echo "out/float_float.wesl: no split by 4097" >&2; exit 1; }

step "every theorem named by a proven claim is listed in Axioms.lean"
# The generator does not import the proofs (it would compile mathlib), so the names in the
# manifest are checked here: every FloatFloat.<name> in the evidence of a proven claim must have
# an axiom report.
python3 - out/manifest.json Axioms.lean <<'PY'
import json, re, sys
manifest, axioms = sys.argv[1:]
listed = set(re.findall(r"^#print axioms (\S+)$", open(axioms).read(), re.M))
missing, named = [], 0
for c in json.load(open(manifest))["claims"]:
    if c["status"] != "proven":
        continue
    for name in re.findall(r"(FloatFloat\.[A-Za-z0-9_.]+?)(?=[,; )]|$)", c["evidence"]):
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
bash "$checker" rust out out/float_float.rs
python3 "$tc" set "$rec" rustc "$(rustc --version | cut -d' ' -f2)"
python3 "$tc" set "$rec" host "$(uname -m) $(uname -s)"

step "naga validates the emitted WESL as WGSL (printed from the WGSL AST; shared checker)"
bash "$checker" wgsl out/float_float.wesl
python3 "$tc" set "$rec" naga-cli "$(naga --version)"

step "generate check: the proven claims are met; what is not covered is not"
lake exe generate check add_error_bound=proven,mul_fma_error_bound=proven,mul_dekker_conditional=proven,dekker_two_prod_proven=proven,not_binary64=proven,rust_ast_denotes_program=proven,wgsl_ast_denotes_program=proven
set +e
lake exe generate check add_error_bound=proven,not_covered=proven > out/check_unmet.log 2>&1
rc=$?
set -e
cat out/check_unmet.log
if [ "$rc" -ne 1 ] || ! grep -qF 'not_covered: required proven, actual unknown' out/check_unmet.log \
  || [ "$(grep -c '^  [a-z_0-9]*: required' out/check_unmet.log || true)" -ne 1 ]; then
  echo "generate check did not report exactly not_covered as unmet with exit code 1 (exit code $rc)" >&2
  exit 1
fi
echo "generate check: not_covered unmet (exit code 1), as expected"

step "the emitted Rust against the vectors, the bounds on pseudo-random inputs, the controls and the measurement"
rustc --edition=2021 -Dwarnings -O vectors_cpu.rs --extern float_float=out/libfloat_float.rlib -o out/vectors_cpu
./out/vectors_cpu out/vectors.txt | tee out/vectors_cpu.log
python3 "$tc" grab "$rec" vectors_cpu.rs.count out/vectors_cpu.log '^vectors: ([0-9]+) inputs, [0-9]+ mismatched words$'
python3 "$tc" grab "$rec" vectors_cpu.rs.mismatched out/vectors_cpu.log '^vectors: [0-9]+ inputs, ([0-9]+) mismatched words$'
python3 "$tc" grab "$rec" random.inputs out/vectors_cpu.log '^random: ([0-9]+) inputs$'
python3 "$tc" grab "$rec" random.add out/vectors_cpu.log '^ff_add: ([0-9]+) inputs with the hypotheses of add_error, [0-9]+ failures$'
python3 "$tc" grab "$rec" random.fma out/vectors_cpu.log '^mul_fma: ([0-9]+) inputs with the hypotheses of mulFma_error, [0-9]+ failures$'
python3 "$tc" grab "$rec" random.dekker out/vectors_cpu.log "^ff_mul: ([0-9]+) inputs in the domain of Dekker's TwoProd, [0-9]+ failures$"
failures=0
for f in $(sed -n -e 's/^ff_add: .*, \([0-9]*\) failures$/\1/p' -e 's/^mul_fma: .*, \([0-9]*\) failures$/\1/p' -e 's/^ff_mul: .*, \([0-9]*\) failures$/\1/p' out/vectors_cpu.log); do
  failures=$((failures + f))
done
python3 "$tc" set "$rec" random.failures "$failures"
python3 "$tc" grab "$rec" random.sloppy out/vectors_cpu.log '^control add_sloppy: misses the bound on ([0-9]+) of [0-9]+ inputs$'
python3 "$tc" grab "$rec" random.naive out/vectors_cpu.log '^control add_naive: not normalized on ([0-9]+) of [0-9]+ inputs$'
python3 "$tc" grab "$rec" bench.values out/vectors_cpu.log '^bench: ([0-9]+) values, [0-9]+ repetitions$'
python3 "$tc" grab "$rec" bench.reps out/vectors_cpu.log '^bench: [0-9]+ values, ([0-9]+) repetitions$'
python3 "$tc" grab "$rec" accuracy.sum out/vectors_cpu.log '^accuracy sum: (.*)$'
python3 "$tc" grab "$rec" accuracy.dot out/vectors_cpu.log '^accuracy dot: (.*)$'
python3 "$tc" grab "$rec" vectors_cpu.rs.words out/vectors_cpu.log '^reference vector words: ([0-9]+) results compared, '
python3 "$tc" grab "$rec" vectors_cpu.rs.nan out/vectors_cpu.log '^reference vector words: [0-9]+ results compared, ([0-9]+) both NaN'
python3 "$tc" grab "$rec" vectors_cpu.rs.nan_differ out/vectors_cpu.log '^reference vector words: .* both NaN \(([0-9]+) of them with different bits\), 0 mismatched$'

step "the equality of scripts/f32_results.rs: a NaN for a NaN passes, a NaN against a value fails both ways"
# The comparison identifies NaNs and nothing else. Three copies of the vectors, each with one
# word of the model changed: a NaN to another NaN (sign and payload changed), which must still
# match, with as many NaN words as before; a NaN to +0, and a +0 to a NaN, which must each give
# exactly one mismatched word and make vectors_cpu fail. A lowering that turned a NaN into a
# value or a value into a NaN would give the same pairs with the operands exchanged, and the
# equality is symmetric.
nan_field=$(awk '{ for (i = 5; i <= 10; i++) if ($i == 2143289344) { print NR, i; exit } }' out/vectors.txt)
zero_field=$(awk '{ for (i = 5; i <= 10; i++) if ($i == "0") { print NR, i; exit } }' out/vectors.txt)
[ -n "$nan_field" ] && [ -n "$zero_field" ] || { echo "no vector word that is the model's NaN or +0" >&2; exit 1; }
base_nan=$(sed -nE 's/^reference vector words: [0-9]+ results compared, ([0-9]+) both NaN.*/\1/p' out/vectors_cpu.log)
nan_control() {
  local name="$1" at="$2" value="$3" want_rc="$4" want="$5" rc
  # shellcheck disable=SC2086
  set -- $at
  awk -v l="$1" -v f="$2" -v v="$value" 'NR == l { $f = v } { print }' out/vectors.txt > "out/vectors_$name.txt"
  set +e
  ./out/vectors_cpu "out/vectors_$name.txt" > "out/vectors_cpu_$name.log" 2>&1
  rc=$?
  set -e
  grep '^reference vector words: ' "out/vectors_cpu_$name.log"
  if [ "$rc" -ne "$want_rc" ]; then
    echo "vectors_cpu on $name: exit code $rc, expected $want_rc" >&2
    exit 1
  fi
  grep -qE "^reference vector words: [0-9]+ results compared, $want mismatched\$" "out/vectors_cpu_$name.log" \
    || { echo "$name: expected '$want mismatched' in out/vectors_cpu_$name.log" >&2; exit 1; }
}
nan_control other_nan "$nan_field" 4290772993 0 "$base_nan both NaN \\([0-9]+ of them with different bits\\), 0"
nan_control nan_to_value "$nan_field" 0 1 "$((base_nan - 1)) both NaN \\([0-9]+ of them with different bits\\), 1"
nan_control value_to_nan "$zero_field" 2143289344 1 "$base_nan both NaN \\([0-9]+ of them with different bits\\), 1"
echo "a NaN of other bits matches; a NaN word changed to +0 and a +0 word changed to a NaN each mismatch"

step "negative control: eight mutated copies of the emitted Rust each fail vectors_cpu.rs"
# mutate NAME FROM TO: a copy of the emitted Rust with every occurrence of the fixed text FROM
# replaced by TO, which must compile and make vectors_cpu exit with 1.
mutants=0
mutate() {
  local name="$1" dir="out/mutants/$1" code
  mkdir -p "$dir"
  python3 - "$2" "$3" out/float_float.rs "$dir/float_float.rs" <<'PY'
import sys
old, new, src, dst = sys.argv[1:]
text = open(src).read()
if text.count(old) == 0:
    sys.exit(f"the text to mutate does not occur: {old}")
open(dst, "w").write(text.replace(old, new))
PY
  rustc --edition=2021 --crate-type lib -Dwarnings --crate-name float_float "$dir/float_float.rs" -o "$dir/libfloat_float.rlib"
  rustc --edition=2021 -Dwarnings -O vectors_cpu.rs --extern float_float="$dir/libfloat_float.rlib" -o "$dir/vectors_cpu"
  set +e
  "$dir/vectors_cpu" out/vectors.txt > "$dir/log" 2>&1
  code=$?
  set -e
  if [ "$code" != 1 ] || ! grep -q '^vectors: [0-9]* inputs, [1-9][0-9]* mismatched words$' "$dir/log"; then
    cat "$dir/log" >&2
    echo "mutant $name: exit code $code, expected 1 with mismatched words" >&2
    exit 1
  fi
  mutants=$((mutants + 1))
  echo "mutant $name: $(grep -m1 '^vectors:' "$dir/log")"
}
mutate c-sub 'let c: f32 = (sl) + (th);' 'let c: f32 = (sl) - (th);'
mutate w-sub 'let w: f32 = (tl) + (vl);' 'let w: f32 = (tl) - (vl);'
mutate tl-sign 'let tl: f32 = (tda) + (tdb);' 'let tl: f32 = (tda) - (tdb);'
mutate add-tail 'let zdb: f32 = (w) - (zbp);' 'let zdb: f32 = (zbp) - (w);'
mutate split-8193 '(4097.) * (xh)' '(8193.) * (xh)'
mutate cross-term 'let cl2: f32 = (tl1) + (tl2);' 'let cl2: f32 = (tl1) - (tl2);'
mutate no-cl1 'let cl3: f32 = (cl1) + (cl2);' 'let cl3: f32 = (cl2) - (cl1);'
mutate mul-tail 'let zdb: f32 = (cl3) - (zbp);' 'let zdb: f32 = (zbp) - (cl3);'
python3 "$tc" set "$rec" mutants.count "$mutants"

step "tested claims: the manifest states what the checks above observed"
python3 "$tc" verify "$rec" tested-claims.txt out/manifest.json
# Teeth: the manifest with a wrong count of the inputs with the hypotheses of add_error must fail.
n=$(sed -n 's/^ff_add: \([0-9]*\) inputs.*/\1/p' out/vectors_cpu.log)
python3 "$tc" teeth "$rec" tested-claims.txt out/manifest.json cpu_bounds_random \
  "ff_add_hi, ff_add_lo on the $n inputs" "ff_add_hi, ff_add_lo on the $((n + 1)) inputs"

current=""
echo "All float-float checks passed."
