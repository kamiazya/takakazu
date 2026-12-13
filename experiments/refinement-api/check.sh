#!/usr/bin/env bash
# Run the checks of the refinement-api experiment.
# Exit code 0 means every check passed. On the first failure, print which check failed
# and exit with a nonzero code.
#
# Steps: the self-test of the shared checker of emitted code (scripts/check-generated.sh);
# evident-std and the shared evidentc library each on its own; the proofs, the concrete
# instances and the negative controls (decided by the kernel) and the generator (Lean core,
# evidentc, evident-std, experiments/integer-prng and experiments/refined-values with its
# dependencies, no mathlib, every Lean process under a bound of 3 GiB of resident memory); no
# native_decide and no sorry; axioms of the theorems (none may trust Lean.ofReduceBool); the
# negative control of the evidence (negative/BadEvidence.lean must fail to elaborate with
# exactly one error, a type mismatch at the request that claims evidence for the step that does
# not preserve the refinement); code generation (rust, rust bad, wesl, describe, describe bad,
# vectors, rounding, manifest), with the description of the non-preserving step having no
# refined step, and `generate rust mixed` (justified entries whose refined step is not the raw
# step) refused; every theorem that a proven claim or an emitted SAFETY comment names must be
# in Axioms.lean; the vectors and the rounding lines against Python (check_vectors.py), and five
# lines with a wrong result, which must each fail it with exactly one mismatch, at the added
# line; rustc on the emitted Rust and naga on the emitted WESL (through the shared checker), and
# naga on the WESL with a call of the step with 0, which must validate; the emitted Rust against
# the vectors (vectors_cpu.rs), which must not compile against the API of the non-preserving
# step (E0425, no xorshift32_next); the compile-fail case, an unrefined u32 passed to the refined
# step (E0308), which compiles without that call; two hand-mutated copies of the emitted Rust,
# which must each compile without warnings, let vectors_cpu.rs compile, and make it fail at
# `step 1` with the pinned value; rounding_cpu.rs against the rounding lines; the requirement
# checker (the proven claims met; target_side_condition_expressible_rust and
# target_side_condition_expressible_wesl, which are not proven, unmet).
# Last, tested claims: the manifest must state what these checks observe (tool versions,
# counts; out/tested-claims.json), by scripts/tested-claims.py verify with the rules in
# tested-claims.txt; a copy with a wrong count must fail that verification.
#
# The emitted WGSL is validated, not run: there is no GPU run of this experiment.
#
# Usage: bash experiments/refinement-api/check.sh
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
for tool in lake python3 rustc cmp; do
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

step "lake build (checks the proofs, the concrete instances and the negative controls), every process under $((rss_kib / 1048576)) GiB of resident memory"
$lean_mem "$rss_kib" --vm-kib "$vm_kib" -- lake build

step "no native_decide and no sorry in the sources"
if grep -rnw -e "native_decide" -e "sorry" RefinementApi RefinementApi.lean Main.lean negative; then
  echo "native_decide and sorry are not allowed (the kernel must decide concrete statements)" >&2
  exit 1
fi

step "axioms of the theorems"
axioms=$($lean_mem "$rss_kib" --vm-kib "$vm_kib" -- lake env lean Axioms.lean)
echo "$axioms"
# No proof here may trust the compiler (Lean.ofReduceBool); in particular not
# IntegerPrng.stepContract_sound and RefinementApi.seed_holds, on which the emitted unsafe
# code (NonZeroU32::new_unchecked) rests.
python3 -I ../../scripts/check-axioms.py check --count 44 <<<"$axioms"

step "negative control of the evidence: a request that claims the model's theorem for the non-preserving step does not elaborate"
python3 "$tc" set "$rec" lean "$($lean_mem "$rss_kib" --vm-kib "$vm_kib" -- lake env lean --version | sed -n 's/^Lean (version \([0-9.]*\),.*/\1/p')"
# The file has two requests: the one for the model elaborates, and the one for badOps, at line
# 18, must be the only error: the proof of stepContract.Sound step where a proof of
# stepContract.Sound (evalOps badOps) is expected.
set +e
$lean_mem "$rss_kib" --vm-kib "$vm_kib" -- lake env lean negative/BadEvidence.lean > out/negative-evidence.log 2>&1
code=$?
set -e
cat out/negative-evidence.log
if [ "$code" -ne 1 ] || [ "$(grep -cE 'error(\([^)]*\))?:' out/negative-evidence.log)" -ne 1 ] \
  || ! grep -qE '^negative/BadEvidence.lean:18:[0-9]*: error(\(lean\.[^)]*\))?: [Aa]pplication type mismatch(: The argument)?$' out/negative-evidence.log \
  || ! grep -qxF '  stepContract.Sound (evalOps badOps)' out/negative-evidence.log; then
  echo "negative/BadEvidence.lean: expected exit code 1 and exactly one error, a type mismatch at line 18 (exit code $code)" >&2
  exit 1
fi
python3 "$tc" set "$rec" negative.evidence.errors "$(grep -cE 'error(\([^)]*\))?:' out/negative-evidence.log)"
echo "negative/BadEvidence.lean: rejected at line 18, as expected"

step "code generation (rust, rust bad, wesl, describe, describe bad, vectors, rounding, manifest)"
lake exe generate rust > out/refinement_api.rs
lake exe generate rust bad > out/refinement_api_bad.rs
lake exe generate wesl > out/refinement_api.wesl
lake exe generate describe > out/describe.txt
lake exe generate describe bad > out/describe_bad.txt
lake exe generate vectors > out/vectors.txt
lake exe generate rounding > out/rounding.txt
lake exe generate manifest > out/manifest.json
for f in out/refinement_api.rs out/refinement_api_bad.rs out/refinement_api.wesl out/describe.txt out/describe_bad.txt out/vectors.txt out/rounding.txt out/manifest.json; do
  [ -s "$f" ] || { echo "generated file is empty: $f" >&2; exit 1; }
done
cat out/describe.txt
# The published description: four entries, the last one the refined step with its theorem.
[ "$(wc -l < out/describe.txt)" -eq 4 ] || { echo "out/describe.txt: not four entries" >&2; exit 1; }
grep -qxF 'preserving xorshift32_next: NonZeroU32 -> NonZeroU32 by IntegerPrng.stepContract_sound' out/describe.txt \
  || { echo "out/describe.txt: no refined step justified by IntegerPrng.stepContract_sound" >&2; exit 1; }
grep -qF 'pub fn xorshift32_next(state: NonZeroU32) -> NonZeroU32 {' out/refinement_api.rs \
  || { echo "out/refinement_api.rs: no refined step" >&2; exit 1; }
# The rejected input, in the vectors of the model.
grep -qxF 'state 0 = none' out/vectors.txt || { echo "out/vectors.txt: the checked constructor does not reject 0" >&2; exit 1; }

step "generator negative control: the non-preserving step gets no refined signature"
cat out/describe_bad.txt
# Three entries, the first three of the published description, and no refined step; the
# emitted Rust has the non-preserving raw step and no function that returns the refined type.
head -n 3 out/describe.txt | cmp - out/describe_bad.txt
if grep -q '^preserving' out/describe_bad.txt || grep -qF -e 'xorshift32_next' -e '-> NonZeroU32' out/refinement_api_bad.rs; then
  echo "the description or the Rust of the non-preserving step has a refined step" >&2
  exit 1
fi
grep -qxF '    x ^= x << 0u32;' out/refinement_api_bad.rs || { echo "out/refinement_api_bad.rs: not the step of badOps" >&2; exit 1; }
python3 "$tc" set "$rec" bad.entries "$(wc -l < out/describe_bad.txt | tr -d ' ')"

step "generator negative control: a list of justified entries whose refined step is not its raw step is refused"
# RefinementApi.mixed: the raw step of badOps next to the refined step of the model. Every entry
# is justified (RefinementApi.mixed_justified), and the refined step would call the raw step by
# name. The generator must print nothing and exit with code 1 and its message.
# Lake writes its build log to stderr, and under Lean v4.36 it replays the saved warnings of
# up-to-date modules on every `lake exe` (the `Replayed` lines in CI), so the build is quiet
# below the error level here: on a successful build stderr then holds only what the generator
# prints (a failed build still prints its errors, and the check below fails on them).
set +e
lake --log-level=error exe generate rust mixed > out/refinement_api_mixed.rs 2> out/mixed.log
code=$?
set -e
cat out/mixed.log
if [ "$code" -ne 1 ] || [ -s out/refinement_api_mixed.rs ] \
  || ! grep -qxF 'the description is not consistent: a refined step must have the operation list of the one raw step' out/mixed.log \
  || [ "$(wc -l < out/mixed.log)" -ne 1 ]; then
  echo "generate rust mixed: expected no output, exit code 1 and the message of the consistency test (exit code $code)" >&2
  exit 1
fi
python3 "$tc" set "$rec" mixed.exit "$code"
echo "generate rust mixed: refused (exit code 1), as expected"

step "every theorem named by a proven claim or by an emitted SAFETY comment is listed in Axioms.lean"
python3 - out/manifest.json Axioms.lean out/refinement_api.rs out/refinement_api_bad.rs <<'PY'
import json, re, sys
manifest, axioms, *rust = sys.argv[1:]
listed = set(re.findall(r"^#print axioms (\S+)$", open(axioms).read(), re.M))
pattern = r"((?:RefinementApi|IntegerPrng|RefinedValues|Conversions)\.[A-Za-z0-9_.']+?)(?=[,; )]|$)"
missing, named = [], 0
for c in json.load(open(manifest))["claims"]:
    if c["status"] != "proven":
        continue
    for name in re.findall(pattern, c["evidence"]):
        named += 1
        if name not in listed:
            missing.append(name)
safety = 0
for path in rust:
    for name in re.findall(r"// SAFETY: (\S+) proves", open(path).read()):
        safety += 1
        if name not in listed:
            missing.append(name)
if missing or named == 0 or safety != 3:
    sys.exit(f"theorems named but not in Axioms.lean: {missing} (claims: {named}, SAFETY comments: {safety}, expected 3)")
print(f"theorems named by proven claims ({named}) and by SAFETY comments ({safety}), all in Axioms.lean")
PY

step "the vectors and the rounding lines against Python (check_vectors.py)"
python3 check_vectors.py out/vectors.txt out/rounding.txt | tee out/check_vectors.log
python3 "$tc" grab "$rec" python.count out/check_vectors.log "^Lean vectors compared with Python's int: ([0-9]+), [0-9]+ mismatches\$"
python3 "$tc" grab "$rec" python.mismatches out/check_vectors.log "^Lean vectors compared with Python's int: [0-9]+, ([0-9]+) mismatches\$"
python3 "$tc" grab "$rec" python.rounding out/check_vectors.log "^Lean rounding lines compared with Python's fractions: ([0-9]+), [0-9]+ mismatches\$"
python3 "$tc" grab "$rec" python.rounding.mismatches out/check_vectors.log "^Lean rounding lines compared with Python's fractions: [0-9]+, ([0-9]+) mismatches\$"

step "negative control: check_vectors.py rejects a constructor without its check, a refined step that returns 0, a step that is not the model's, a refined step on 0, and an underflowing product that is not zero"
# control KIND LINE: one more line of the vectors (KIND vectors) or of the rounding lines (KIND
# rounding), with a wrong result. check_vectors.py must exit with 1 and report exactly one
# mismatch, in that file, at the number of the added line, with the left side of that line.
controls=0
control() {
  local kind="$1" line="$2" planted
  cp out/vectors.txt out/vectors_control.txt
  cp out/rounding.txt out/rounding_control.txt
  echo "$line" >> "out/${kind}_control.txt"
  planted=$(wc -l < "out/${kind}_control.txt" | tr -d ' ')
  set +e
  python3 check_vectors.py out/vectors_control.txt out/rounding_control.txt > out/check_vectors_control.log 2>&1
  code=$?
  set -e
  if [ "$code" -ne 1 ] || [ "$(grep -c '^line [0-9]*: ' out/check_vectors_control.log)" -ne 1 ] \
    || ! grep -qF "line $planted: ${line%% = *}: " out/check_vectors_control.log \
    || [ "$(grep -c ', 1 mismatches$' out/check_vectors_control.log)" -ne 1 ] \
    || [ "$(grep -c ', 0 mismatches$' out/check_vectors_control.log)" -ne 1 ]; then
    cat out/check_vectors_control.log >&2
    echo "check_vectors.py did not report exactly one mismatch, at line $planted of the $kind (exit code $code): $line" >&2
    exit 1
  fi
  echo "check_vectors.py: one mismatch at line $planted of the $kind (exit code 1), as expected: $line"
  controls=$((controls + 1))
}
control vectors 'state 0 = 0'
control vectors 'next 1 = 0'
control vectors 'step 1 = 135201'
control vectors 'next 0 = 0'
control rounding 'mul 0d800000 0d800000 = 00000001'
[ "$controls" -eq 5 ] || { echo "expected 5 controls of the vectors, ran $controls" >&2; exit 1; }

step "rustc compiles the emitted Rust (shared checker, full library build)"
bash "$checker" rust out out/refinement_api.rs out/refinement_api_bad.rs
python3 "$tc" set "$rec" rustc "$(rustc --version | cut -d' ' -f2)"
python3 "$tc" set "$rec" host "$(uname -m) $(uname -s)"

step "naga validates the emitted WESL as WGSL (shared checker), and a call of the step with 0"
bash "$checker" wgsl out/refinement_api.wesl
python3 "$tc" set "$rec" naga-cli "$(naga --version)"
# WGSL does not carry the requirement: the module with a call xorshift32_step(0u) validates.
cat out/refinement_api.wesl zero_call.wgsl > out/zero_call.wgsl
grep -qF 'return xorshift32_step(0u);' out/zero_call.wgsl || { echo "out/zero_call.wgsl: no call with 0u" >&2; exit 1; }
bash "$checker" wgsl out/zero_call.wgsl

step "the emitted Rust against the vectors (vectors_cpu.rs), with the rejected input 0"
rustc --edition=2021 -Dwarnings -O vectors_cpu.rs --extern refinement_api=out/librefinement_api.rlib -o out/vectors_cpu
./out/vectors_cpu out/vectors.txt | tee out/vectors_cpu.log
python3 "$tc" grab "$rec" cpu.vectors out/vectors_cpu.log '^vectors: ([0-9]+) lines, [0-9]+ mismatches$'
python3 "$tc" grab "$rec" cpu.vectors.mismatches out/vectors_cpu.log '^vectors: [0-9]+ lines, ([0-9]+) mismatches$'
grep -qx 'words rejected by the checked constructor: 1' out/vectors_cpu.log \
  || { echo "the checked constructor did not reject exactly one word of the vectors (0)" >&2; exit 1; }

# rejected NAME CODE TEXT LOCATION COMMAND...: the command (a rustc run) must exit with code 1,
# rustc's code for a compilation error, with exactly one error, of the code CODE, whose output
# contains TEXT and which is reported at LOCATION (file:line:column).
rejected() {
  local name="$1" ecode="$2" text="$3" where="$4" log="out/$1.log" code
  shift 4
  set +e
  "$@" > "$log" 2>&1
  code=$?
  set -e
  if [ "$code" -ne 1 ] || [ "$(grep -c '^error\[' "$log")" -ne 1 ] || ! grep -q "^error\[$ecode\]" "$log" \
    || ! grep -qF "$text" "$log" || ! grep -qxF "  --> $where" "$log"; then
    cat "$log" >&2
    echo "$name: expected rustc to exit with code 1 and exactly one error, $ecode, with '$text' at $where (exit code $code)" >&2
    exit 1
  fi
  python3 "$tc" set "$rec" "$name.error" "$ecode"
  echo "$name: rejected by rustc with $ecode at $where, as expected"
}

step "generator negative control: vectors_cpu.rs does not compile against the API of the non-preserving step"
rejected bad_api E0425 'cannot find value `xorshift32_next` in crate `refinement_api`' vectors_cpu.rs:23:60 \
  rustc --edition=2021 vectors_cpu.rs --extern refinement_api=out/librefinement_api_bad.rlib -o out/vectors_cpu_bad

step "compile-fail: an unrefined u32 passed to the refined step is rejected (E0308)"
rejected reject_u32 E0308 'expected `NonZero<u32>`, found `u32`' reject_u32.rs:11:33 \
  rustc --edition=2021 reject_u32.rs --extern refinement_api=out/librefinement_api.rlib -o out/reject_u32
# Teeth: without the marked call the file compiles, so the call is what rustc rejects.
grep -v '// rejected$' reject_u32.rs > out/accept_state.rs
[ "$(wc -l < out/accept_state.rs)" -eq $(( $(wc -l < reject_u32.rs) - 1 )) ] || { echo "the marked call is not exactly one line" >&2; exit 1; }
rustc --edition=2021 -Dwarnings out/accept_state.rs --extern refinement_api=out/librefinement_api.rlib -o out/accept_state
./out/accept_state

step "type checking is not semantic proof: two hand-mutated copies compile, and only the vectors reject them"
# mutate NAME FROM TO WANT: a copy of the emitted Rust with the fixed text FROM, which must
# occur exactly once, replaced by TO. It must compile as a library without warnings, and
# vectors_cpu.rs, which binds every item at its refined type, must compile against it; the run
# on the vectors must exit with 1, with its first mismatch at `step 1`, where the copy returns
# WANT and the vector is 270369.
mutants=0
mutate() {
  local name="$1" dir="out/mutants/$1" code
  mkdir -p "$dir"
  python3 - "$2" "$3" out/refinement_api.rs "$dir/refinement_api.rs" <<'PY'
import sys
old, new, src, dst = sys.argv[1:]
text = open(src).read()
if text.count(old) != 1:
    sys.exit(f"the text to mutate occurs {text.count(old)} times: {old}")
open(dst, "w").write(text.replace(old, new))
PY
  bash "$checker" rust "$dir" "$dir/refinement_api.rs"
  grep -qF 'pub fn xorshift32_next(state: NonZeroU32) -> NonZeroU32 {' "$dir/refinement_api.rs" \
    || { echo "mutant $name: the refined signature is gone" >&2; exit 1; }
  rustc --edition=2021 -Dwarnings -O vectors_cpu.rs --extern refinement_api="$dir/librefinement_api.rlib" -o "$dir/vectors_cpu"
  set +e
  "$dir/vectors_cpu" out/vectors.txt > "$dir/log" 2>&1
  code=$?
  set -e
  if [ "$code" -ne 1 ] || ! grep -qx "first mismatch: line 4: step 1: api $4, vector 270369" "$dir/log"; then
    cat "$dir/log" >&2
    echo "mutant $name: exit code $code, expected 1 with the first mismatch 'step 1: api $4, vector 270369'" >&2
    exit 1
  fi
  mutants=$((mutants + 1))
  echo "mutant $name: compiles; $(grep -m1 '^first mismatch' "$dir/log"); $(grep -m1 '^vectors:' "$dir/log")"
}
# A step that is not the modelled one: the first shift amount 13 replaced by 12.
mutate not-the-model 'x ^= x << 13u32;' 'x ^= x << 12u32;' 135201
# The non-preserving step (RefinementApi.badOps) under the refined signature, through the same
# unchecked constructor: the last shift amount 5 replaced by 0. It returns 0 on the state 1
# (RefinementApi.badStep_one).
mutate non-preserving 'x ^= x << 5u32;' 'x ^= x << 0u32;' 0
[ "$mutants" -eq 2 ] || { echo "expected 2 mutants, ran $mutants" >&2; exit 1; }
python3 "$tc" set "$rec" mutants.count "$mutants"
# The raw step of the second mutant is the raw step that the generator emits for badOps.
sed -n '/^pub fn xorshift32_step/,/^}/p' out/mutants/non-preserving/refinement_api.rs > out/mutant_step.txt
sed -n '/^pub fn xorshift32_step/,/^}/p' out/refinement_api_bad.rs | cmp - out/mutant_step.txt

step "rounding destroys a refinement: rounding_cpu.rs prints the rounding lines of the Lean model"
rustc --edition=2021 -Dwarnings -O rounding_cpu.rs -o out/rounding_cpu
./out/rounding_cpu | tee out/rounding_cpu.txt
cmp out/rounding_cpu.txt out/rounding.txt
grep -qxF 'mul 0d800000 0d800000 = 00000000' out/rounding_cpu.txt || { echo "the product of two positive values is not zero" >&2; exit 1; }
grep -qxF 'mul_checked 0d800000 0d800000 = none' out/rounding_cpu.txt || { echo "the checked product is not rejected" >&2; exit 1; }
python3 "$tc" set "$rec" rounding.lines "$(wc -l < out/rounding_cpu.txt | tr -d ' ')"

step "generate check: the proven claims are met; target_side_condition_expressible_rust and _wesl, which are not proven, are not"
lake exe generate check derivation_sound=proven,published_api=proven,non_preserving_step_refused=proven,raw_step_lowering_rust=proven,raw_step_lowering_wesl=proven,rounding_loses_refinement=proven
set +e
lake exe generate check derivation_sound=proven,target_side_condition_expressible_rust=proven,target_side_condition_expressible_wesl=proven > out/check_unmet.log 2>&1
rc=$?
set -e
cat out/check_unmet.log
if [ "$rc" -ne 1 ] || ! grep -qF 'target_side_condition_expressible_rust: required proven, actual unknown' out/check_unmet.log \
  || ! grep -qF 'target_side_condition_expressible_wesl: required proven, actual unknown' out/check_unmet.log \
  || [ "$(grep -c '^  [a-z_0-9]*: required' out/check_unmet.log || true)" -ne 2 ]; then
  echo "generate check did not report exactly target_side_condition_expressible_rust and target_side_condition_expressible_wesl as unmet with exit code 1 (exit code $rc)" >&2
  exit 1
fi
echo "generate check: target_side_condition_expressible_rust and target_side_condition_expressible_wesl unmet (exit code 1), as expected"

step "tested claims: the manifest states what the checks above observed"
python3 "$tc" verify "$rec" tested-claims.txt out/manifest.json
# Teeth: the manifest with a wrong count of the vectors must fail.
n=$(sed -n 's/^vectors: \([0-9]*\) lines.*/\1/p' out/vectors_cpu.log)
python3 "$tc" teeth "$rec" tested-claims.txt out/manifest.json cpu_matches_vectors \
  "equals the vectors on $n lines" "equals the vectors on $((n + 1)) lines"

current=""
echo "All refinement-api checks passed."
