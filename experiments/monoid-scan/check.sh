#!/usr/bin/env bash
# Run the checks of the monoid-scan experiment.
# Exit code 0 means every check passed. On the first failure, print which check failed
# and exit with a nonzero code.
#
# Steps: the self-test of the shared checker of emitted code (scripts/check-generated.sh);
# evident-std and the shared evidentc library each on its own; the proofs, the controls decided
# by the kernel and the generator (Lean core, evidentc, experiments/block-scan and
# experiments/prefix-xor, no mathlib, every Lean process under a bound of 3 GiB of resident
# memory); the negative control of the law (negative/SubLawful.lean, the law-dependent theorem
# used for subtraction, must fail to elaborate for want of an instance of Std.Associative, and
# the same file with xor must elaborate); no native_decide and no sorry in the sources; axioms
# of the theorems (none may trust
# Lean.ofReduceBool), and every theorem that a proven claim of the manifest names must be among
# them; code generation (rust, wesl, lawful-impls, vectors, manifest); the generator marks only
# lawful instances (it refuses wrapping_sub); the vectors against Python's int
# (check_vectors.py), and three vectors with a wrong value, which must each fail it with exactly
# one mismatch, at the added line; the static cost of the emitted functions against the
# committed cost.json (scripts/cost-check.py, with its negative control); rustc on the emitted
# Rust and naga on the emitted WESL (through the shared checker); naga must reject a WGSL
# function with a type parameter and one with a parameter of a function type.
# Then the hand-written generic Rust (generic/monoid_generic.rs with the generated lawful
# implementations), with the rustc of the job (the tool rust-toolchain of ci.json): it compiles
# without warnings; controls/plain_bound.rs, a non-lawful implementation of the plain trait and
# a blocked scan bounded by it, compiles, and its blocked scan differs from its sequential scan
# with the values of the Lean theorems; three files of negative/ must each fail to compile with
# exactly one error, of the code named, at the pinned line and column, and the call that is rejected for the non-lawful type must
# compile for a lawful one; the emitted and the generic Rust against the vectors and against
# each other on pseudo-random inputs (vectors_cpu.rs); eight mutated copies, three of the emitted
# Rust and five of the generic Rust, which must each make vectors_cpu.rs fail on the report
# lines of what was mutated only; and the instructions of the optimized LLVM IR of the generic
# and of the emitted functions (count_ops.py; a difference is recorded, not failed, and a copy
# without one instruction must be reported as different).
# Last, tested claims: the manifest must state what these checks observe (tool versions,
# counts, error codes; out/tested-claims.json), by scripts/tested-claims.py verify with the
# rules in tested-claims.txt; a copy with a wrong count must fail that verification.
#
# The emitted WGSL is validated, not run: there is no GPU run of this experiment. Times are
# not measured here: measure.py is run by hand and writes records/timing.json.
#
# Usage: bash experiments/monoid-scan/check.sh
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

step "lake build of the shared evidentc library alone (repository root, no mathlib)"
(cd ../.. && lake build)

# The memory bound of every Lean process that builds this package: resident memory, in KiB
# (scripts/lean-mem.py, which stops the command as soon as one of its processes is over it). The
# bound of virtual memory only stops a runaway allocation between two readings of the resident
# memory.
rss_kib=3145728
vm_kib=67108864
lean_mem="python3 -I $PWD/../../scripts/lean-mem.py"
step "lake build (checks the proofs and the controls), every process under $((rss_kib / 1048576)) GiB of resident memory"
$lean_mem "$rss_kib" --vm-kib "$vm_kib" -- lake build

step "negative control of the law: the law-dependent theorem does not elaborate for subtraction, and does for xor"
set +e
$lean_mem "$rss_kib" --vm-kib "$vm_kib" -- lake env lean negative/SubLawful.lean > out/negative-sub-lawful.log 2>&1
rc=$?
set -e
if [ "$rc" -eq 0 ] || [ "$(grep -cE 'error(\([^)]*\))?:' out/negative-sub-lawful.log)" -ne 1 ] \
  || ! grep -qE 'error(\(lean\.synthInstanceFailed\))?: failed to synthesize' out/negative-sub-lawful.log \
  || ! grep -qxF '  Std.Associative MonoidScan.sub32' out/negative-sub-lawful.log; then
  cat out/negative-sub-lawful.log >&2
  echo "negative/SubLawful.lean did not fail with exactly one error, a missing instance of Std.Associative MonoidScan.sub32 (exit code $rc)" >&2
  exit 1
fi
sed 's/sub32/xor32/g' negative/SubLawful.lean > out/XorLawful.lean
$lean_mem "$rss_kib" --vm-kib "$vm_kib" -- lake env lean out/XorLawful.lean
echo "negative/SubLawful.lean: no instance of Std.Associative MonoidScan.sub32, as expected; the same file with xor32 elaborates"

step "no native_decide and no sorry in the sources"
if grep -rnw -e "native_decide" -e "sorry" MonoidScan MonoidScan.lean Main.lean negative; then
  echo "native_decide and sorry are not allowed (the kernel must decide concrete statements)" >&2
  exit 1
fi

step "axioms of the theorems"
axioms=$($lean_mem "$rss_kib" --vm-kib "$vm_kib" -- lake env lean Axioms.lean)
echo "$axioms"
# Lean's three standard axioms only: no proof here may trust Lean.ofReduceBool.
python3 -I ../../scripts/check-axioms.py check --count 46 <<<"$axioms"

step "code generation (rust, wesl, lawful-impls, vectors, manifest)"
lake exe generate rust > out/monoid_scan.rs
lake exe generate wesl > out/monoid_scan.wesl
lake exe generate lawful-impls > out/lawful_impls.rs
lake exe generate vectors > out/vectors.txt
lake exe generate manifest > out/manifest.json
for f in out/monoid_scan.rs out/monoid_scan.wesl out/lawful_impls.rs out/vectors.txt out/manifest.json; do
  [ -s "$f" ] || { echo "generated file is empty: $f" >&2; exit 1; }
done
# One concrete function for each instance, in each target.
[ "$(grep -c '^pub fn scan4_' out/monoid_scan.rs)" -eq 3 ] || { echo "out/monoid_scan.rs: not three functions" >&2; exit 1; }
[ "$(grep -c '^fn scan4_' out/monoid_scan.wesl)" -eq 3 ] || { echo "out/monoid_scan.wesl: not three functions" >&2; exit 1; }

step "every theorem named by a proven claim is listed in Axioms.lean"
python3 - out/manifest.json Axioms.lean <<'PY'
import json, re, sys
manifest, axioms = sys.argv[1:]
listed = set(re.findall(r"^#print axioms (\S+)$", open(axioms).read(), re.M))
missing, named = [], 0
for c in json.load(open(manifest))["claims"]:
    if c["status"] != "proven":
        continue
    for name in re.findall(r"((?:MonoidScan|BlockScan|Evidentc)\.[A-Za-z0-9_.?']+?)(?=[,; )]|$)", c["evidence"]):
        named += 1
        if name not in listed:
            missing.append(name)
if missing or named == 0:
    sys.exit(f"theorems named by proven claims but not in Axioms.lean: {missing} (named: {named})")
print(f"theorems named by proven claims, all in Axioms.lean: {named}")
PY

step "the generator marks only lawful instances: two implementations, wrapping_sub refused"
grep -qxF 'impl LawfulMonoid for Xor {}' out/lawful_impls.rs || { echo "out/lawful_impls.rs: no implementation for Xor" >&2; exit 1; }
grep -qxF 'impl LawfulMonoid for WrappingAdd {}' out/lawful_impls.rs || { echo "out/lawful_impls.rs: no implementation for WrappingAdd" >&2; exit 1; }
python3 "$tc" set "$rec" lawful.impls "$(grep -c '^impl LawfulMonoid for ' out/lawful_impls.rs)"
# The hand-written file has none of its own (grep -c prints 0 and exits with 1).
python3 "$tc" set "$rec" lawful.handwritten "$(grep -c 'impl LawfulMonoid for ' generic/monoid_generic.rs || true)"
lake exe generate lawful-impl xor > out/lawful_impl_xor.rs
grep -qxF 'impl LawfulMonoid for Xor {}' out/lawful_impl_xor.rs || { echo "generate lawful-impl xor printed no implementation" >&2; exit 1; }
set +e
lake exe generate lawful-impl wrapping_sub > out/lawful_impl_sub.rs 2> out/lawful_impl_sub.log
rc=$?
set -e
if [ "$rc" -ne 1 ] || [ -s out/lawful_impl_sub.rs ] \
  || ! grep -qxF 'refused: wrapping_sub is not in MonoidScan.lawfulInstances; no law is proven for it' out/lawful_impl_sub.log; then
  cat out/lawful_impl_sub.log >&2
  echo "generate lawful-impl wrapping_sub was not refused with exit code 1 and no output (exit code $rc)" >&2
  exit 1
fi
echo "generate lawful-impl wrapping_sub: refused (exit code 1), as expected"

step "the vectors against Python's int (check_vectors.py)"
python3 check_vectors.py out/vectors.txt | tee out/check_vectors.log
python3 "$tc" grab "$rec" python.count out/check_vectors.log "^Lean vectors compared with Python's int: ([0-9]+), [0-9]+ mismatches\$"
python3 "$tc" grab "$rec" python.mismatches out/check_vectors.log "^Lean vectors compared with Python's int: [0-9]+, ([0-9]+) mismatches\$"
python3 "$tc" grab "$rec" python.differs.xor out/check_vectors.log '^blocked form differs from the sequential scan: xor ([0-9]+),'
python3 "$tc" grab "$rec" python.differs.add out/check_vectors.log '^blocked form differs from the sequential scan: .* wrapping_add ([0-9]+),'
python3 "$tc" grab "$rec" python.differs.sub out/check_vectors.log '^blocked form differs from the sequential scan: .* wrapping_sub ([0-9]+)$'

step "negative control: check_vectors.py rejects a wrong sequential state, a subtraction whose blocked form is given as the sequential scan, and a wrong blocked outgoing state"
# One more line of the vectors, each with one wrong result: xor with the last sequential state
# 109 for 108; wrapping_sub with the sequential values in place of the blocked ones (what the
# vector would be if the control inherited the law); wrapping_add with the blocked outgoing
# state 137 for 136. check_vectors.py must exit with 1 and report exactly one mismatch, at the
# number of the added line, with the instance of that line.
planted=$(($(wc -l < out/vectors.txt) + 1))
controls=0
while IFS= read -r line; do
  { cat out/vectors.txt; echo "$line"; } > out/vectors_control.txt
  set +e
  python3 check_vectors.py out/vectors_control.txt > out/check_vectors_control.log 2>&1
  rc=$?
  set -e
  read -r cname _ <<<"$line"
  if [ "$rc" -ne 1 ] || ! grep -qE "^Lean vectors compared with Python's int: [0-9]+, 1 mismatches\$" out/check_vectors_control.log \
    || ! grep -qF "line $planted: $cname(100; 1 2 3 4 5 6 7 8): vector " out/check_vectors_control.log \
    || [ "$(grep -c '^line ' out/check_vectors_control.log)" -ne 1 ]; then
    cat out/check_vectors_control.log >&2
    echo "check_vectors.py did not report exactly one mismatch, at line $planted (exit code $rc): $line" >&2
    exit 1
  fi
  echo "check_vectors.py: one mismatch at line $planted (exit code 1), as expected: $line"
  controls=$((controls + 1))
done <<'LINES'
xor 100 1 2 3 4 5 6 7 8 101 103 100 96 101 99 100 109 108 101 103 100 96 101 99 100 108 108
wrapping_sub 100 1 2 3 4 5 6 7 8 99 97 94 90 85 79 72 64 64 99 97 94 90 85 79 72 64 64
wrapping_add 100 1 2 3 4 5 6 7 8 101 103 106 110 115 121 128 136 136 101 103 106 110 115 121 128 136 137
LINES
[ "$controls" -eq 3 ] || { echo "expected 3 controls of the vectors, ran $controls" >&2; exit 1; }

step "static cost: the committed cost.json equals the generator's (scripts/cost-check.py)"
lake exe generate cost > out/cost.json
python3 ../../scripts/cost-check.py cost.json out/cost.json out/manifest.json

step "rustc compiles the emitted Rust (printed from the Rust AST; shared checker, full library build)"
bash "$checker" rust out out/monoid_scan.rs
python3 "$tc" set "$rec" rustc "$(rustc --version | cut -d' ' -f2)"
python3 "$tc" set "$rec" host "$(uname -m) $(uname -s)"

step "naga validates the emitted WESL as WGSL (printed from the WGSL AST; shared checker)"
bash "$checker" wgsl out/monoid_scan.wesl
python3 "$tc" set "$rec" naga-cli "$(naga --version)"

step "naga rejects a WGSL function with a type parameter and one with a parameter of a function type"
# reject_wgsl FILE MESSAGE PLACE: naga must fail on FILE with one error, the parse error
# MESSAGE, reported at PLACE (line:column), the place of the generic form.
rejected=0
reject_wgsl() {
  local file="$1" message="$2" place="$3" log="out/$(basename "$1").log" code
  set +e
  naga --input-kind wgsl "$file" > "$log" 2>&1
  code=$?
  set -e
  if [ "$code" -eq 0 ] || ! grep -qF "$message" "$log" || ! grep -qF "─ $file:$place" "$log" \
    || [ "$(grep -c '^error' "$log")" -ne 1 ]; then
    cat "$log" >&2
    echo "naga did not reject $file with one error at $place: $message (exit code $code)" >&2
    exit 1
  fi
  rejected=$((rejected + 1))
  echo "$file rejected by naga at $place: $message"
}
reject_wgsl negative/generic_fn.wgsl 'error: expected `(`, found "<"' 4:9
reject_wgsl negative/fn_param.wgsl 'error: expected `,`, found "("' 7:16
python3 "$tc" set "$rec" wgsl.rejected "$rejected"

step "rustc compiles the hand-written generic Rust with the generated lawful implementations"
cat generic/monoid_generic.rs out/lawful_impls.rs > out/monoid_generic.rs
rustc --edition=2021 --crate-type lib -Dwarnings -O --crate-name monoid_generic out/monoid_generic.rs -o out/libmonoid_generic.rlib
generic=out/libmonoid_generic.rlib

step "plain trait bound: a non-lawful implementation compiles, and its blocked scan differs from its sequential scan"
rustc --edition=2021 -Dwarnings -O controls/plain_bound.rs --extern monoid_generic="$generic" -o out/plain_bound
./out/plain_bound | tee out/plain_bound.log
# The values of the Lean theorems MonoidScan.sub32_seq, MonoidScan.sub32_blocked and
# MonoidScan.lawful_on_control.
for expected in \
  'LocalSub sequential: [99, 97, 94, 90, 85, 79, 72, 64] 64' \
  'LocalSub blocked: [99, 97, 94, 90, 105, 99, 92, 84] 136' \
  'WrappingSub sequential: [99, 97, 94, 90, 85, 79, 72, 64] 64' \
  'WrappingSub blocked: [99, 97, 94, 90, 105, 99, 92, 84] 136' \
  'Xor sequential: [101, 103, 100, 96, 101, 99, 100, 108] 108' \
  'Xor blocked: [101, 103, 100, 96, 101, 99, 100, 108] 108'; do
  grep -qxF "$expected" out/plain_bound.log || { echo "controls/plain_bound.rs did not print: $expected" >&2; exit 1; }
done

step "restricted API: rustc rejects a call with a non-lawful type and two implementations from outside the crate"
# reject_rust KEY FILE CODE PLACE: rustc must fail on FILE with exactly one error (`aborting due
# to 1 previous error`), of the code CODE, reported at PLACE (line:column) of FILE. The code is recorded for the tested claims.
reject_rust() {
  local key="$1" file="$2" want="$3" place="$4" log="out/reject-$1.log" code codes
  set +e
  rustc --edition=2021 -Dwarnings "$file" --extern monoid_generic="$generic" -o "out/reject-$key" > "$log" 2>&1
  code=$?
  set -e
  codes=$(grep -o '^error\[E[0-9]*\]' "$log" | sort -u | tr -d '\n' || true)
  if [ "$code" -eq 0 ] || [ "$codes" != "error[$want]" ] \
    || ! grep -qxF 'error: aborting due to 1 previous error' "$log" \
    || [ "$(grep -c '^error' "$log")" -ne 2 ] \
    || ! grep -qE "^ *--> $file:$place\$" "$log"; then
    cat "$log" >&2
    echo "$file was not rejected with one error, $want at $place (exit code $code, error codes: ${codes:-none})" >&2
    exit 1
  fi
  python3 "$tc" set "$rec" "reject.$key" "$want"
  echo "$file rejected by rustc: $want at $place"
}
reject_rust call negative/call_nonlawful.rs E0277 6:40
grep -qF 'the trait bound `WrappingSub: LawfulMonoid` is not satisfied' out/reject-call.log || { echo "negative/call_nonlawful.rs: not the missing bound LawfulMonoid" >&2; exit 1; }
reject_rust impl negative/impl_lawful_outside.rs E0277 15:23
grep -qF 'the trait bound `LocalSub: monoid_generic::sealed::Sealed` is not satisfied' out/reject-impl.log || { echo "negative/impl_lawful_outside.rs: not the missing sealed supertrait" >&2; exit 1; }
reject_rust sealed negative/impl_sealed_outside.rs E0603 15:22
grep -qF 'module `sealed` is private' out/reject-sealed.log || { echo "negative/impl_sealed_outside.rs: not the private module" >&2; exit 1; }
# The rejected call compiles and runs with a lawful type in place of the non-lawful one.
sed 's/WrappingSub/WrappingAdd/g' negative/call_nonlawful.rs > out/call_lawful.rs
rustc --edition=2021 -Dwarnings out/call_lawful.rs --extern monoid_generic="$generic" -o out/call_lawful
[ "$(./out/call_lawful)" = '[101, 103, 106, 110, 115, 121, 128, 136] 136' ] || { echo "the call of scan_blocked with WrappingAdd did not print the states of MonoidScan.lawful_on_control" >&2; exit 1; }
echo "the same call with WrappingAdd compiles and returns the states of the sequential scan"

step "the emitted and the generic Rust against the vectors, and against each other on pseudo-random inputs"
rustc --edition=2021 -Dwarnings -O vectors_cpu.rs --extern monoid_scan=out/libmonoid_scan.rlib --extern monoid_generic="$generic" -o out/vectors_cpu
./out/vectors_cpu out/vectors.txt | tee out/vectors_cpu.log
python3 "$tc" grab "$rec" cpu.vectors out/vectors_cpu.log '^vectors: ([0-9]+) lines, [0-9]+ mismatches$'
python3 "$tc" grab "$rec" cpu.vectors.mismatches out/vectors_cpu.log '^vectors: [0-9]+ lines, ([0-9]+) mismatches$'
python3 "$tc" grab "$rec" cpu.blocks out/vectors_cpu.log '^generic against emitted: ([0-9]+) blocks for each of 3 instances, [0-9]+ mismatched$'
python3 "$tc" grab "$rec" cpu.blocks.mismatched out/vectors_cpu.log '^generic against emitted: [0-9]+ blocks for each of 3 instances, ([0-9]+) mismatched$'
python3 "$tc" grab "$rec" cpu.slices out/vectors_cpu.log '^generic blocked against generic sequential: ([0-9]+) slices for each of 2 lawful instances, [0-9]+ mismatched$'
python3 "$tc" grab "$rec" cpu.slices.mismatched out/vectors_cpu.log '^generic blocked against generic sequential: [0-9]+ slices for each of 2 lawful instances, ([0-9]+) mismatched$'

step "negative control: eight mutated copies, three of the emitted Rust and five of the generic Rust, fail vectors_cpu.rs on the lines of what was mutated only"
# mutate NAME (emitted|generic) FROM TO LINE...: a copy of the emitted Rust, or of the generic
# Rust, with the fixed text FROM, which must occur exactly once in the file, replaced by TO; it
# must compile and make vectors_cpu exit with 1, with mismatches on the vectors of exactly the
# report lines LINE (`emitted scan4_xor`, `generic xor`, ...) and none on the other lines.
mutants=0
mutate() {
  local name="$1" kind="$2" dir="out/mutants/$1" code want got
  local scan=out/libmonoid_scan.rlib gen="$generic"
  mkdir -p "$dir"
  if [ "$kind" = emitted ]; then src=out/monoid_scan.rs; else src=out/monoid_generic.rs; fi
  python3 - "$3" "$4" "$src" "$dir/mutant.rs" <<'PY'
import sys
old, new, src, dst = sys.argv[1:]
text = open(src).read()
if text.count(old) != 1:
    sys.exit(f"the text to mutate occurs {text.count(old)} times in {src}: {old}")
open(dst, "w").write(text.replace(old, new))
PY
  if [ "$kind" = emitted ]; then
    scan="$dir/libmonoid_scan.rlib"
    rustc --edition=2021 --crate-type lib -Dwarnings --crate-name monoid_scan "$dir/mutant.rs" -o "$scan"
  else
    gen="$dir/libmonoid_generic.rlib"
    rustc --edition=2021 --crate-type lib -Dwarnings -O --crate-name monoid_generic "$dir/mutant.rs" -o "$gen"
  fi
  rustc --edition=2021 -Dwarnings -O vectors_cpu.rs --extern monoid_scan="$scan" --extern monoid_generic="$gen" -o "$dir/vectors_cpu"
  set +e
  "$dir/vectors_cpu" out/vectors.txt > "$dir/log" 2>&1
  code=$?
  set -e
  shift 4
  want=$(printf '%s\n' "$@" | sort)
  got=$(sed -n 's/^\(emitted\|generic\) \([a-z_0-9]*\): [0-9]* vectors, [1-9][0-9]* mismatches$/\1 \2/p' "$dir/log" | sort)
  if [ "$code" != 1 ] || [ "$got" != "$want" ]; then
    cat "$dir/log" >&2
    echo "mutant $name: exit code $code, mismatches on the lines: ${got:-none}; expected exit code 1 and the lines: $want" >&2
    exit 1
  fi
  mutants=$((mutants + 1))
  echo "mutant $name: mismatches on: $(echo "$got" | tr '\n' ';')"
}
# Emitted scan4_xor: the last state from the second state.
mutate emitted-xor-state emitted 'let y3 = y2 ^ x3;' 'let y3 = y1 ^ x3;' 'emitted scan4_xor'
# Emitted scan4_wrapping_add: the second state from the incoming state.
mutate emitted-add-state emitted 'let y1 = y0.wrapping_add(x1);' 'let y1 = s.wrapping_add(x1);' 'emitted scan4_wrapping_add'
# Emitted scan4_wrapping_sub: the first state with the operands exchanged.
mutate emitted-sub-swap emitted 'let y0 = s.wrapping_sub(x0);' 'let y0 = x0.wrapping_sub(s);' 'emitted scan4_wrapping_sub'
# Generic: the operation of Xor is or.
mutate generic-xor-op generic 'a ^ b' 'a | b' 'generic xor'
# Generic: the operation of WrappingSub with its arguments exchanged.
mutate generic-sub-op generic 'a.wrapping_sub(b)' 'b.wrapping_sub(a)' 'generic wrapping_sub'
# Generic: the incoming state of a block is the summary of the block before it alone. Only
# scan_blocked changes, which the two lawful instances call.
mutate generic-blocked-incoming generic 'state = M::op(state, m);' 'state = m;' 'generic xor' 'generic wrapping_add'
# Generic: the operation of WrappingAdd adds one more.
mutate generic-add-op generic 'a.wrapping_add(b)' 'a.wrapping_add(b).wrapping_add(1)' 'generic wrapping_add'
# Generic: the constant IDENTITY of Xor is 1. Only the summaries of scan_blocked start from it.
mutate generic-xor-identity generic $'impl Monoid for Xor {\n    type T = u32;\n    const IDENTITY: u32 = 0;' \
  $'impl Monoid for Xor {\n    type T = u32;\n    const IDENTITY: u32 = 1;' 'generic xor'
[ "$mutants" -eq 8 ] || { echo "expected 8 mutants, ran $mutants" >&2; exit 1; }
python3 "$tc" set "$rec" mutants.count "$mutants"

step "instructions of the optimized LLVM IR: the generic scan at each instance and the emitted functions (count_ops.py)"
llvm="--edition=2021 --crate-type lib -C opt-level=3 -C codegen-units=1 --emit=llvm-ir"
# shellcheck disable=SC2086
rustc $llvm --crate-name probe_generic probe_generic.rs --extern monoid_generic="$generic" -o out/probe_generic.ll
# -C link-dead-code: without it rustc writes no code for the emitted functions in their own
# crate (small functions without calls, which nothing in the crate uses).
# shellcheck disable=SC2086
rustc $llvm -C link-dead-code --crate-name monoid_scan out/monoid_scan.rs -o out/emitted.ll
python3 count_ops.py out/probe_generic.ll out/emitted.ll scan4_xor scan4_wrapping_add scan4_wrapping_sub | tee out/count_ops.log
python3 "$tc" grab-all "$rec" llvm. out/count_ops.log '^llvm-ops (?P<key>[a-z0-9_.]+): (?P<ops>.+)$'
python3 "$tc" grab "$rec" llvm.same out/count_ops.log '^llvm-same: ([0-9]+) of [0-9]+ functions$'
python3 "$tc" grab "$rec" llvm.compared out/count_ops.log '^llvm-same: [0-9]+ of ([0-9]+) functions$'
# Teeth: the emitted IR without its first xor instruction must be reported as different for
# scan4_xor, and for no other function.
python3 - out/emitted.ll out/emitted_mutant.ll <<'PY'
import re, sys
src, dst = sys.argv[1:]
text = open(src).read()
mutant, n = re.subn(r"^  %\S+ = xor i32 .*\n", "", text, count=1, flags=re.M)
if n != 1:
    sys.exit(f"{src}: no xor instruction to remove")
open(dst, "w").write(mutant)
PY
python3 count_ops.py out/probe_generic.ll out/emitted_mutant.ll scan4_xor scan4_wrapping_add scan4_wrapping_sub > out/count_ops_mutant.log
if ! grep -q '^llvm-seq scan4_xor: different ' out/count_ops_mutant.log \
  || ! grep -qxF 'llvm-ops scan4_xor.emitted: xor=3' out/count_ops_mutant.log \
  || [ "$(grep -c '^llvm-seq .*: different ' out/count_ops_mutant.log)" -ne 1 ]; then
  cat out/count_ops_mutant.log >&2
  echo "count_ops.py did not report exactly scan4_xor as different on the IR without one xor" >&2
  exit 1
fi
echo "count_ops.py: the IR without one xor is reported as different for scan4_xor only, as expected"

step "tested claims: the manifest states what the checks above observed"
python3 "$tc" verify "$rec" tested-claims.txt out/manifest.json
# Teeth: the manifest with a wrong count of the vectors must fail.
n=$(sed -n 's/^vectors: \([0-9]*\) lines.*/\1/p' out/vectors_cpu.log)
python3 "$tc" teeth "$rec" tested-claims.txt out/manifest.json generic_rust_matches_model \
  "equal the vectors on the $n vector lines" "equal the vectors on the $((n + 1)) vector lines"

current=""
echo "All monoid-scan checks passed."
