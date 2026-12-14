#!/usr/bin/env bash
# Run the checks of the scalar-params experiment.
# Exit code 0 means every check passed. On the first failure, print which check failed
# and exit with a nonzero code.
#
# Steps: the self-test of the shared checker of emitted code (scripts/check-generated.sh),
# evident-std and the shared evidentc library each on its own, the proofs of this experiment
# (Lean core and evidentc, no mathlib, every Lean process under a bound of 3 GiB of resident
# memory), no native_decide, the axioms of the theorems (none may trust Lean.ofReduceBool), code
# generation (rust, wesl, vectors, manifest), rustc on the emitted Rust and naga on the emitted
# WESL (through the shared checker), the Lean vectors against a Python implementation of the
# step (and a changed vector that it must reject), the requirement checker (the proven claims
# met; the GPU values on other platforms, which are not tested, unmet), the emitted Rust
# against the Lean vectors under bit equality up to NaN (scripts/f32_results.rs, with the
# counts of NaN results, and changed copies of the vectors that the equality must accept or
# reject), a u32 parameter compiled and run (the gather program: rustc, naga,
# Python and the compiled Rust on its vectors, and a changed k they must reject), u32 parameters
# of a u32 indexed program (the heat step: rustc, naga, Python, the compiled Rust and the WGSL
# AST evaluated in Lean on its vectors, a changed parameter they must reject, and the two mutated
# lowerings, each compiled, validated and rejected in every parameter set), and the
# negative controls: two mutated lowerings
# (ScalarParams.Mutant: two parameters exchanged, a parameter read as an array element). Their
# Rust must compile and be rejected by the vectors when run; their WGSL must validate with naga
# and be rejected by the Lean semantics of the WGSL AST on the vectors. Last, tested claims: the
# manifest must state what these checks observe (out/tested-claims.json) and the committed
# record of experiments/gpu-conformance/run-scalar-params.sh (records/scalar-params.json) and of
# the u32 heat step in experiments/gpu-conformance/run.sh (records/scalar-params-u32.json), by
# scripts/tested-claims.py verify with the rules in tested-claims.txt; a copy with a wrong count
# must fail that verification.
#
# Usage: bash experiments/scalar-params/check.sh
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
# compiler (Lean.ofReduceBool). 80: the 33 theorems moved to evidentc are printed under both names
# (ScalarParams.Names).
python3 -I ../../scripts/check-axioms.py check --count 80 <<<"$axioms"

step "code generation (rust, wesl, vectors, manifest)"
lake exe generate rust > out/scalar_params.rs
lake exe generate wesl > out/scalar_params.wesl
lake exe generate vectors > out/vectors.txt
lake exe generate manifest > out/manifest.json
for f in out/scalar_params.rs out/scalar_params.wesl out/vectors.txt out/manifest.json; do
  [ -s "$f" ] || { echo "generated file is empty: $f" >&2; exit 1; }
done
# The coefficients are function parameters, not literals.
grep -qF 'pub fn wave_step(cur: &[f32; 64], prev: &mut [f32; 64], a: f32, b: f32, d: f32) {' out/scalar_params.rs \
  || { echo "out/scalar_params.rs does not take a, b and d as f32 parameters" >&2; exit 1; }
grep -qF 'fn wave_step(cur: ptr<function, array<f32, 64>>, prev: ptr<function, array<f32, 64>>, a: f32, b: f32, d: f32) {' \
  out/scalar_params.wesl \
  || { echo "out/scalar_params.wesl does not take a, b and d as f32 parameters" >&2; exit 1; }

step "rustc compiles the emitted Rust (printed from the Rust AST; shared checker, full library build)"
bash "$checker" rust out out/scalar_params.rs
python3 "$tc" set "$rec" rustc "$(rustc --version | cut -d' ' -f2)"
python3 "$tc" set "$rec" host "$(uname -m) $(uname -s)"

step "naga validates the emitted WESL as WGSL (printed from the WGSL AST; shared checker)"
bash "$checker" wgsl out/scalar_params.wesl
python3 "$tc" set "$rec" naga-cli "$(naga --version)"

step "Lean vectors against a Python implementation of the step"
python3 -I check_vectors.py out/vectors.txt | tee out/check_vectors.log
python3 "$tc" grab "$rec" check_vectors.py.count out/check_vectors.log '^Lean vectors equal to the Python implementation: ([0-9]+) vectors'
python3 "$tc" grab "$rec" check_vectors.py.sets out/check_vectors.log ' ([0-9]+) parameter sets,'
python3 "$tc" grab "$rec" check_vectors.py.nonfinite out/check_vectors.log ' ([0-9]+) with a non-finite coefficient$'
# Teeth: the vectors with the parameter b of the third vector of the set undamped (a pair of
# random fields) changed to 1, the Lean result kept, must be rejected.
awk '$1 == "undamped" { k++ } $1 == "undamped" && k == 3 { $3 = 1065353216 } { print }' out/vectors.txt > out/vectors_teeth.txt
cmp -s out/vectors.txt out/vectors_teeth.txt \
  && { echo "the negative control did not change the vectors" >&2; exit 1; }
if python3 -I check_vectors.py out/vectors_teeth.txt > out/check_vectors_teeth.log 2>&1; then
  echo "check_vectors.py accepted a changed parameter" >&2
  exit 1
fi
grep -q '^mismatch: line [0-9]*, set undamped' out/check_vectors_teeth.log \
  || { cat out/check_vectors_teeth.log >&2; echo "check_vectors.py failed for another reason" >&2; exit 1; }
echo "check_vectors.py rejects a changed parameter"

step "generate check: the proven claims are met; the GPU values on other platforms, which are not tested, are not"
lake exe generate check param_semantics=proven,rust_lowering=proven,wgsl_lowering=proven,conservative_extension=proven,program_checked=proven
set +e
lake exe generate check rust_lowering=proven,gpu_values_other_platforms=tested > out/check_unmet.log 2>&1
rc=$?
set -e
cat out/check_unmet.log
if [ "$rc" -ne 1 ] || ! grep -qF 'gpu_values_other_platforms: required tested, actual unknown' out/check_unmet.log \
  || [ "$(grep -c '^  [a-z_0-9]*: required' out/check_unmet.log || true)" -ne 1 ]; then
  echo "generate check did not report exactly gpu_values_other_platforms as unmet with exit code 1 (exit code $rc)" >&2
  exit 1
fi
echo "generate check: gpu_values_other_platforms unmet (exit code 1), as expected"

step "emitted Rust against the Lean vectors, each called with its own parameter values"
rustc --edition=2021 -Dwarnings -O vectors_cpu.rs --extern scalar_params=out/libscalar_params.rlib -o out/vectors_cpu
./out/vectors_cpu out/vectors.txt | tee out/vectors_cpu.log
python3 "$tc" grab "$rec" vectors_cpu.rs.count out/vectors_cpu.log '^vectors matched by the compiled wave_step: ([0-9]+) of'
python3 "$tc" grab-all "$rec" vectors_cpu.rs.agree. out/vectors_cpu.log \
  '^(?P<key>reference vectors): (?P<compared>[0-9]+) results compared, (?P<nan>[0-9]+) both NaN \((?P<nan_differ>[0-9]+) of them with different bits\), (?P<mismatched>[0-9]+) mismatched$'

step "the equality of scripts/f32_results.rs: a NaN for a NaN passes, a NaN against a value fails both ways"
# The comparison identifies NaNs and nothing else. nan_controls PROGRAM VECTORS LOG LABEL FIRST
# LAST makes three copies of VECTORS, each with one expected result (a field from FIRST to LAST,
# counted from 1 as awk does) changed: the first NaN result to another NaN (sign and payload
# changed), which must pass with as many NaN pairs as before; that NaN result to +0, and the
# first result that is not a NaN to the quiet NaN, which must each fail with exactly one
# mismatch. A lowering that turned a NaN into a value or a value into a NaN would give the same
# pairs with the operands exchanged, and the equality is symmetric.

# The first line and field of VECTORS, past the header, from FIRST to LAST, whose expected result
# is the model's NaN (WANT 1) or is not (WANT 0), as "LINE FIELD".
expected_pos() {
  awk -v a="$2" -v b="$3" -v want="$4" 'NR > 1 { for (f = a; f <= b; f++)
    if (($f == 2143289344) == want) { print NR, f; exit } }' "$1"
}
# nan_control PROGRAM VECTORS LABEL NAME "LINE FIELD" VALUE RC WANT: the copy of VECTORS with
# that field set to VALUE; PROGRAM must exit with RC and print "LABEL: ... WANT mismatched".
nan_control() {
  local prog="$1" vectors="$2" label="$3" name="$4" value="$6" want_rc="$7" want="$8"
  local line field copy="${2%.txt}_$4.txt" rc
  read -r line field <<< "$5"
  awk -v l="$line" -v f="$field" -v v="$value" 'NR == l { $f = v } { print }' "$vectors" > "$copy"
  set +e
  "$prog" "$copy" > "${copy%.txt}.log" 2>&1
  rc=$?
  set -e
  grep "^$label: " "${copy%.txt}.log"
  [ "$rc" -eq "$want_rc" ] || { echo "$prog on $copy: exit code $rc, expected $want_rc" >&2; exit 1; }
  grep -qE "^$label: [0-9]+ results compared, $want mismatched\$" "${copy%.txt}.log" \
    || { echo "$copy: expected '$want mismatched' in ${copy%.txt}.log" >&2; exit 1; }
}
# nan_controls PROGRAM VECTORS LOG LABEL FIRST LAST NANS: the controls, LOG being the run of
# PROGRAM on VECTORS. NANS is "some" when VECTORS has an expected NaN result (all three controls)
# and "none" when it has none: then only a value changed to a NaN can be checked, the converse
# two are left to the self-test of scripts/f32_results.rs that PROGRAM runs before it compares
# anything, and the control fails if an expected NaN appears, so that the other two are added.
nan_controls() {
  local prog="$1" vectors="$2" log="$3" label="$4" nans="$7" nan_pos value_pos base_nan
  nan_pos=$(expected_pos "$vectors" "$5" "$6" 1)
  value_pos=$(expected_pos "$vectors" "$5" "$6" 0)
  [ -n "$value_pos" ] || { echo "$vectors: no expected value that is not a NaN" >&2; exit 1; }
  base_nan=$(sed -n "s/^$label: [0-9]* results compared, \([0-9]*\) both NaN.*/\1/p" "$log")
  case "$nans" in
    some)
      [ -n "$nan_pos" ] || { echo "$vectors: no expected NaN result" >&2; exit 1; }
      nan_control "$prog" "$vectors" "$label" other_nan "$nan_pos" 4290772993 0 \
        "$base_nan both NaN \\([0-9]+ of them with different bits\\), 0"
      nan_control "$prog" "$vectors" "$label" nan_to_value "$nan_pos" 0 1 \
        "$((base_nan - 1)) both NaN \\([0-9]+ of them with different bits\\), 1"
      ;;
    none)
      [ -z "$nan_pos" ] && [ "$base_nan" = 0 ] \
        || { echo "$vectors: an expected NaN result: add the controls of NANS=some" >&2; exit 1; } ;;
    *) echo "nan_controls: NANS is some or none" >&2; exit 2 ;;
  esac
  nan_control "$prog" "$vectors" "$label" value_to_nan "$value_pos" 2143289344 1 \
    "$base_nan both NaN \\([0-9]+ of them with different bits\\), 1"
  if [ "$nans" = some ]; then
    echo "$label: a NaN of other bits passes; a NaN result changed to +0 and a value changed to a NaN each fail"
  else
    echo "$label: no expected NaN result; a value changed to a NaN fails"
  fi
}
# A line of the vectors: the name, a, b, d, cur, prev and the expected next field (fields 133 to 196).
nan_controls ./out/vectors_cpu out/vectors.txt out/vectors_cpu.log "reference vectors" 133 196 some

step "negative controls: two mutated lowerings, printed as Rust, are rejected by the vectors"
# Each mutant is printed by a mutated lowering (ScalarParams.Mutant), not by editing the emitted
# text; it must differ from out/scalar_params.rs, compile (shared checker, -Dwarnings) and fail
# vectors_cpu on the vectors. Its WESL goes to the same directory, for
# experiments/gpu-conformance/run-scalar-params.sh.
mutants="swap as_element"
rust_mutant() {
  local name="$1" dir="out/mutants/$1"
  mkdir -p "$dir"
  lake exe generate mutant rust "$name" > "$dir/scalar_params.rs"
  if cmp -s out/scalar_params.rs "$dir/scalar_params.rs"; then
    echo "the mutated lowering $name printed the same Rust" >&2
    exit 1
  fi
  bash "$checker" rust "$dir" "$dir/scalar_params.rs"
  rustc --edition=2021 -Dwarnings -O vectors_cpu.rs --extern scalar_params="$dir/libscalar_params.rlib" \
    -o "$dir/vectors_cpu"
  set +e
  "./$dir/vectors_cpu" out/vectors.txt > "$dir/vectors_cpu.log" 2>&1
  local rc=$?
  set -e
  cat "$dir/vectors_cpu.log"
  if [ "$rc" -ne 1 ] || ! grep -q '^vectors mismatched: [0-9]* of ' "$dir/vectors_cpu.log"; then
    echo "the vectors did not reject the mutant $name (exit code $rc)" >&2
    exit 1
  fi
  python3 "$tc" grab "$rec" "mutant.$name" "$dir/vectors_cpu.log" '^vectors mismatched: ([0-9]+) of '
}
for m in $mutants; do
  rust_mutant "$m"
done

step "negative controls: the same mutated lowerings, printed as WGSL, validate with naga and are rejected by the Lean semantics of the WGSL AST"
wgsl_mutant() {
  local name="$1" dir="out/mutants/$1"
  mkdir -p "$dir"
  lake exe generate mutant wesl "$name" > "$dir/scalar_params.wesl"
  if cmp -s out/scalar_params.wesl "$dir/scalar_params.wesl"; then
    echo "the mutated lowering $name printed the same WESL" >&2
    exit 1
  fi
  bash "$checker" wgsl "$dir/scalar_params.wesl"
  lake exe generate mutant-eval wesl "$name" | tee "$dir/eval.log"
  local n
  n=$(sed -n 's/.* differs from the program on \([0-9]*\) of .*/\1/p' "$dir/eval.log")
  if [ -z "$n" ] || [ "$n" -eq 0 ]; then
    echo "the Lean semantics of the WGSL AST did not reject the mutant $name" >&2
    exit 1
  fi
  python3 "$tc" grab "$rec" "wgsl_mutant.$name" "$dir/eval.log" ' differs from the program on ([0-9]+) of '
}
for m in $mutants; do
  wgsl_mutant "$m"
done

step "a u32 parameter, compiled and run: the gather program (an index through a clamp, a value through f32)"
mkdir -p out/gather
lake exe generate gather-rust > out/gather/scalar_params_gather.rs
lake exe generate gather-wesl > out/gather/scalar_params_gather.wesl
lake exe generate gather-vectors > out/gather/vectors.txt
grep -qF 'pub fn gather(src: &[f32; 16], dst: &mut [f32; 16], s: f32, k: u32) {' out/gather/scalar_params_gather.rs \
  || { echo "out/gather/scalar_params_gather.rs does not take k as a u32 parameter" >&2; exit 1; }
grep -qF 's: f32, k: u32) {' out/gather/scalar_params_gather.wesl \
  || { echo "out/gather/scalar_params_gather.wesl does not take k as a u32 parameter" >&2; exit 1; }
bash "$checker" rust out/gather out/gather/scalar_params_gather.rs
bash "$checker" wgsl out/gather/scalar_params_gather.wesl
python3 -I check_gather.py out/gather/vectors.txt | tee out/gather/check_gather.log
python3 "$tc" grab "$rec" check_gather.py.count out/gather/check_gather.log '^Lean gather vectors equal to the Python implementation: ([0-9]+) vectors'
python3 "$tc" grab "$rec" check_gather.py.ks out/gather/check_gather.log ' ([0-9]+) values of k,'
rustc --edition=2021 -Dwarnings -O gather_cpu.rs --extern scalar_params_gather=out/gather/libscalar_params_gather.rlib \
  -o out/gather/gather_cpu
./out/gather/gather_cpu out/gather/vectors.txt | tee out/gather/gather_cpu.log
python3 "$tc" grab "$rec" gather_cpu.rs.count out/gather/gather_cpu.log '^gather vectors matched by the compiled gather: ([0-9]+) of'
python3 "$tc" grab-all "$rec" gather_cpu.rs.agree. out/gather/gather_cpu.log \
  '^(?P<key>gather vectors): (?P<compared>[0-9]+) results compared, (?P<nan>[0-9]+) both NaN \((?P<nan_differ>[0-9]+) of them with different bits\), (?P<mismatched>[0-9]+) mismatched$'
# The equality of scripts/f32_results.rs on the gather vectors, as on the vectors of wave_step
# above: a line is s, k, src and the expected dst (fields 19 to 34). None of their expected
# results is a NaN.
nan_controls ./out/gather/gather_cpu out/gather/vectors.txt out/gather/gather_cpu.log "gather vectors" 19 34 none
# Teeth: k of the vectors with k = 3 changed to 4 (the Lean results kept) must be rejected by both.
awk '$2 == 3 { $2 = 4 } { print }' out/gather/vectors.txt > out/gather/vectors_teeth.txt
cmp -s out/gather/vectors.txt out/gather/vectors_teeth.txt \
  && { echo "the negative control did not change the gather vectors" >&2; exit 1; }
if python3 -I check_gather.py out/gather/vectors_teeth.txt > out/gather/teeth_py.log 2>&1; then
  echo "check_gather.py accepted a changed k" >&2; exit 1
fi
grep -q '^mismatch: line [0-9]*, k 4,' out/gather/teeth_py.log \
  || { cat out/gather/teeth_py.log >&2; echo "check_gather.py failed for another reason" >&2; exit 1; }
set +e
./out/gather/gather_cpu out/gather/vectors_teeth.txt > out/gather/teeth_cpu.log 2>&1
rc=$?
set -e
if [ "$rc" -ne 1 ] || ! grep -q '^gather vectors mismatched: [0-9]* of ' out/gather/teeth_cpu.log; then
  cat out/gather/teeth_cpu.log >&2; echo "gather_cpu did not reject a changed k (exit code $rc)" >&2; exit 1
fi
echo "check_gather.py and gather_cpu reject a changed k"

step "u32 parameters of a u32 indexed program: the heat step (rustc, naga, Python, the compiled Rust, the WGSL AST in Lean)"
u=out/u32
mkdir -p "$u"
lake exe generate u32-rust > "$u/scalar_params_u32.rs"
lake exe generate u32-wesl > "$u/scalar_params_u32.wesl"
lake exe generate u32-vectors > "$u/vectors.txt"
grep -qF 'pub fn heat_advance(state: &mut [u32; 16], p: u32, q: u32, s: u32) {' "$u/scalar_params_u32.rs" \
  || { echo "$u/scalar_params_u32.rs does not take p, q and s as u32 parameters" >&2; exit 1; }
grep -qF 'fn heat_advance(state: ptr<function, array<u32, 16>>, p: u32, q: u32, s: u32) {' "$u/scalar_params_u32.wesl" \
  || { echo "$u/scalar_params_u32.wesl does not take p, q and s as u32 parameters" >&2; exit 1; }
bash "$checker" rust "$u" "$u/scalar_params_u32.rs"
bash "$checker" wgsl "$u/scalar_params_u32.wesl"
python3 -I check_u32_heat.py "$u/vectors.txt" | tee "$u/check_u32_heat.log"
python3 "$tc" grab "$rec" check_u32_heat.py.count "$u/check_u32_heat.log" '^Lean u32 heat vectors equal to the Python implementation: ([0-9]+) vectors'
python3 "$tc" grab "$rec" check_u32_heat.py.sets "$u/check_u32_heat.log" ' ([0-9]+) parameter sets$'
rustc --edition=2021 -Dwarnings -O u32_heat_cpu.rs --extern scalar_params_u32="$u/libscalar_params_u32.rlib" \
  -o "$u/u32_heat_cpu"
"./$u/u32_heat_cpu" "$u/vectors.txt" | tee "$u/u32_heat_cpu.log"
python3 "$tc" grab "$rec" u32_heat_cpu.rs.count "$u/u32_heat_cpu.log" '^u32 heat vectors matched by the compiled heat_advance: ([0-9]+) of'
lake exe generate u32-wgsl-eval | tee "$u/wgsl_eval.log"
python3 "$tc" grab "$rec" u32_wgsl_eval.count "$u/wgsl_eval.log" ' equals the program on ([0-9]+) of '
# Teeth: q of the third vector of the set small (a ramp) changed to 3, the Lean result kept, must
# be rejected by the Python implementation and by the compiled Rust.
awk '$1 == "small" { k++ } $1 == "small" && k == 3 { $3 = 3 } { print }' "$u/vectors.txt" > "$u/vectors_teeth.txt"
cmp -s "$u/vectors.txt" "$u/vectors_teeth.txt" \
  && { echo "the negative control did not change the u32 vectors" >&2; exit 1; }
if python3 -I check_u32_heat.py "$u/vectors_teeth.txt" > "$u/teeth_py.log" 2>&1; then
  echo "check_u32_heat.py accepted a changed parameter" >&2; exit 1
fi
grep -q '^mismatch: line [0-9]*, set small, ' "$u/teeth_py.log" \
  || { cat "$u/teeth_py.log" >&2; echo "check_u32_heat.py failed for another reason" >&2; exit 1; }
set +e
"./$u/u32_heat_cpu" "$u/vectors_teeth.txt" > "$u/teeth_cpu.log" 2>&1
rc=$?
set -e
if [ "$rc" -ne 1 ] || ! grep -q '^u32 heat vectors mismatched: 1 of ' "$u/teeth_cpu.log"; then
  cat "$u/teeth_cpu.log" >&2; echo "u32_heat_cpu did not reject a changed parameter (exit code $rc)" >&2; exit 1
fi
echo "check_u32_heat.py and u32_heat_cpu reject a changed parameter"

step "negative controls of the heat step: two mutated lowerings, compiled and run in Rust, validated by naga and evaluated in Lean as WGSL"
# As for wave_step above: each mutant is printed by a mutated lowering (ScalarParams.U32Mutant);
# it must differ from the emitted code, compile with -Dwarnings, validate with naga, and be
# rejected by the compiled Rust and by the Lean semantics of the WGSL AST on the vectors, in every
# set.
sets=$(sed -n 's/^scalar-params u32-heat len 16 sets \([0-9]*\) .*/\1/p' "$u/vectors.txt")
for m in $mutants; do
  dir="$u/mutants/$m"
  mkdir -p "$dir"
  lake exe generate u32-mutant rust "$m" > "$dir/scalar_params_u32.rs"
  lake exe generate u32-mutant wesl "$m" > "$dir/scalar_params_u32.wesl"
  if cmp -s "$u/scalar_params_u32.rs" "$dir/scalar_params_u32.rs" || cmp -s "$u/scalar_params_u32.wesl" "$dir/scalar_params_u32.wesl"; then
    echo "the mutated lowering $m printed the same code" >&2; exit 1
  fi
  bash "$checker" rust "$dir" "$dir/scalar_params_u32.rs"
  bash "$checker" wgsl "$dir/scalar_params_u32.wesl"
  rustc --edition=2021 -Dwarnings -O u32_heat_cpu.rs --extern scalar_params_u32="$dir/libscalar_params_u32.rlib" \
    -o "$dir/u32_heat_cpu"
  set +e
  "./$dir/u32_heat_cpu" "$u/vectors.txt" > "$dir/u32_heat_cpu.log" 2>&1
  rc=$?
  set -e
  cat "$dir/u32_heat_cpu.log"
  if [ "$rc" -ne 1 ] || ! grep -q "^u32 heat vectors mismatched: [0-9]* of [0-9]*, in $sets of $sets sets\$" "$dir/u32_heat_cpu.log"; then
    echo "the compiled Rust did not reject the mutant $m in every set (exit code $rc)" >&2; exit 1
  fi
  python3 "$tc" grab "$rec" "u32_mutant.$m" "$dir/u32_heat_cpu.log" '^u32 heat vectors mismatched: ([0-9]+) of '
  python3 "$tc" grab "$rec" "u32_mutant.$m.sets" "$dir/u32_heat_cpu.log" ', in ([0-9]+) of [0-9]+ sets$'
  lake exe generate u32-mutant-eval wesl "$m" | tee "$dir/eval.log"
  grep -q " in $sets of $sets sets\$" "$dir/eval.log" \
    || { echo "the Lean semantics of the WGSL AST did not reject the mutant $m in every set" >&2; exit 1; }
  python3 "$tc" grab "$rec" "u32_wgsl_mutant.$m" "$dir/eval.log" ' differs from the program on ([0-9]+) of '
  python3 "$tc" grab "$rec" "u32_wgsl_mutant.$m.sets" "$dir/eval.log" ', in ([0-9]+) of [0-9]+ sets$'
done

step "tested claims: the manifest states what the checks above and the record of run-scalar-params.sh observed"
python3 "$tc" verify "$rec" tested-claims.txt out/manifest.json
# Teeth: the manifest with a wrong count of the vectors that vectors_cpu.rs matched must fail.
n=$(sed -n 's/^vectors matched by the compiled wave_step: \([0-9]*\) of.*/\1/p' out/vectors_cpu.log)
python3 "$tc" teeth "$rec" tested-claims.txt out/manifest.json cpu_matches_reference \
  "on the $n vectors" "on the $((n + 1)) vectors"
# and with a wrong count of the NaN results of those vectors, and of the gather values compared.
m=$(sed -n 's/^reference vectors: [0-9]* results compared, \([0-9]*\) both NaN.*/\1/p' out/vectors_cpu.log)
python3 "$tc" teeth "$rec" tested-claims.txt out/manifest.json cpu_matches_reference \
  "$m were NaN on both sides" "$((m + 1)) were NaN on both sides"
g=$(sed -n 's/^gather vectors: \([0-9]*\) results compared.*/\1/p' out/gather/gather_cpu.log)
python3 "$tc" teeth "$rec" tested-claims.txt out/manifest.json u32_parameter_compiled \
  "of the $g values compared" "of the $((g + 1)) values compared"
# and with a wrong count of the vectors on which the compiled Rust rejected the mutant swap of the
# heat step.
h=$(sed -n 's/^u32 heat vectors mismatched: \([0-9]*\) of.*/\1/p' out/u32/mutants/swap/u32_heat_cpu.log)
python3 "$tc" teeth "$rec" tested-claims.txt out/manifest.json heat_negative_controls \
  "differs on $h of the" "differs on $((h + 1)) of the"
# and with a wrong count of the states of the GPU run of the heat step, and of the words on which
# the GPU run rejected the mutant swap (records/scalar-params-u32.json).
hs=$(python3 -c 'import json,sys; print(json.load(open(sys.argv[1]))["scalar-params-u32.total.states"])' ../gpu-conformance/records/scalar-params-u32.json)
python3 "$tc" teeth "$rec" tested-claims.txt out/manifest.json heat_gpu_values \
  "on the $hs states" "on the $((hs + 1)) states"
hm=$(python3 -c 'import json,sys; print(json.load(open(sys.argv[1]))["mutant.swap.total.mismatched"])' ../gpu-conformance/records/scalar-params-u32.json)
python3 "$tc" teeth "$rec" tested-claims.txt out/manifest.json heat_gpu_values \
  "swap differs on $hm and" "swap differs on $((hm + 1)) and"

current=""
echo "All scalar-params checks passed."
