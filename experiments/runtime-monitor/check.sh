#!/usr/bin/env bash
# Run the checks of the runtime-monitor experiment.
# Exit code 0 means every check passed. On the first failure, print which check failed
# and exit with a nonzero code.
#
# Steps: the self-test of the shared checker of emitted code (scripts/check-generated.sh);
# evident-std and the shared evidentc library each on its own; the proofs, the concrete
# instances and the negative controls (decided by the kernel) and the generator (Lean core,
# evidentc, experiments/refined-values, experiments/overflow-policy and
# experiments/contract-vacuity, no mathlib, every Lean process under a bound of 3 GiB of
# resident memory); no native_decide; the direct imports of the three files of the core
# (Contract, Outcome, Record), which must not name the IR or a lowering (what they reach
# through those imports is not examined); axioms of the
# theorems (none may trust Lean.ofReduceBool), and every theorem that a proven claim of the
# manifest names must be among them; code generation (rust, wesl, vectors, contracts, calls,
# hashes, manifest; `generate vectors` fails unless every result of every program equals the
# model); the hashes that the generator states against sha256sum of the files; the vectors
# against Python's int (check_vectors.py), and five vectors with a wrong result, which must
# each fail it with exactly one mismatch, at the added line; the static cost of the emitted
# functions against the committed cost.json (scripts/cost-check.py, with its negative
# control); rustc on the emitted Rust and naga on the emitted WESL (through the shared
# checker); the requirement checker (the proven claims met; f32_monitor, which is not proven,
# unmet); the emitted Rust against the vectors (monitor_cpu.rs vectors); the adapter's
# observation records of the runs of `generate calls` (monitor_cpu.rs observe) against the
# Lean model, and against the artifact's hash, the context and Python's int
# (check_observations.py), with nine planted records, which must each fail with exactly one
# mismatch, at the added line and for the planted reason; and five mutated copies of the emitted Rust, each of one
# function, which must each make monitor_cpu.rs fail on the vectors of that function only.
# Last, tested claims: the manifest must state what these checks observe (tool versions,
# counts, findings; out/tested-claims.json), by scripts/tested-claims.py verify with the rules
# in tested-claims.txt; a copy with a wrong count must fail that verification.
#
# The emitted WGSL is validated, not run: there is no GPU run of this experiment.
#
# Usage: bash experiments/runtime-monitor/check.sh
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
for tool in lake python3 rustc sha256sum; do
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

step "no native_decide in the sources"
if grep -rn "native_decide" RuntimeMonitor RuntimeMonitor.lean Main.lean; then
  echo "native_decide is not allowed (the kernel must decide concrete statements)" >&2
  exit 1
fi

step "direct imports of the core (Contract, Outcome, Record): no IR and no lowering among them"
# The direct imports of the three files. RefinedValues.Erase gives the properties of one word
# and the environments; Evidentc.Target.Binary32 gives the binary32 values of the one atom
# outside the fragment. What those modules import in turn is not examined.
imports=$(grep -h '^import ' RuntimeMonitor/Contract.lean RuntimeMonitor/Outcome.lean RuntimeMonitor/Record.lean | sort | tr '\n' ';')
want='import Evidentc.Target.Binary32;import RefinedValues.Erase;import RuntimeMonitor.Outcome;'
[ "$imports" = "$want" ] || { echo "the imports of the core are '$imports', expected '$want'" >&2; exit 1; }

step "axioms of the theorems"
axioms=$($lean_mem "$rss_kib" --vm-kib "$vm_kib" -- lake env lean Axioms.lean)
echo "$axioms"
# No proof here may trust the compiler (Lean.ofReduceBool).
python3 -I ../../scripts/check-axioms.py check --count 68 <<<"$axioms"

step "code generation (rust, wesl, vectors, contracts, calls, hashes, manifest)"
lake exe generate rust > out/runtime_monitor.rs
lake exe generate wesl > out/runtime_monitor.wesl
lake exe generate vectors > out/vectors.txt
lake exe generate contracts > out/contracts.txt
lake exe generate calls > out/calls.txt
lake exe generate hashes > out/hashes.txt
lake exe generate manifest > out/manifest.json
for f in out/runtime_monitor.rs out/runtime_monitor.wesl out/vectors.txt out/contracts.txt out/calls.txt out/hashes.txt out/manifest.json; do
  [ -s "$f" ] || { echo "generated file is empty: $f" >&2; exit 1; }
done
python3 "$tc" set "$rec" vectors.count "$(wc -l < out/vectors.txt | tr -d ' ')"
# The contracts with and without a monitor, and the calls of the theorems unsampled_violation,
# sampling_misses and off_not_success, with the outcomes of the model.
printf 'between supported\nnear supported\nnear_f32 unsupported\n' | cmp - out/contracts.txt
grep -qxF 'unsampled between always 0 4294967295 3 = 1 violation' out/calls.txt || { echo "out/calls.txt: no violation on (0xFFFFFFFF, 3)" >&2; exit 1; }
grep -qxF 'every4 between every:4 1 4294967295 3 = 1 unchecked' out/calls.txt || { echo "out/calls.txt: the sampled run checks call 1" >&2; exit 1; }
grep -qxF 'off between off 0 1 3 = 2 unchecked' out/calls.txt || { echo "out/calls.txt: the run with the policy off is not unchecked" >&2; exit 1; }
grep -qxF 'f32 near_f32 always 0 1 3 = 2 unsupported' out/calls.txt || { echo "out/calls.txt: the binary32 contract is not unsupported" >&2; exit 1; }
[ "$(grep -c ' success$' out/calls.txt)" -eq 22 ] || { echo "out/calls.txt: not 22 successes" >&2; exit 1; }

step "every theorem named by a proven claim is listed in Axioms.lean"
python3 - out/manifest.json Axioms.lean <<'PY'
import json, re, sys
manifest, axioms = sys.argv[1:]
listed = set(re.findall(r"^#print axioms (\S+)$", open(axioms).read(), re.M))
missing, named = [], 0
for c in json.load(open(manifest))["claims"]:
    if c["status"] != "proven":
        continue
    for name in re.findall(r"((?:RuntimeMonitor|OverflowPolicy)\.[A-Za-z0-9_.'?]+?)(?=[,; )]|$)", c["evidence"]):
        named += 1
        if name not in listed:
            missing.append(name)
if missing or named == 0:
    sys.exit(f"theorems named by proven claims but not in Axioms.lean: {missing} (named: {named})")
print(f"theorems named by proven claims, all in Axioms.lean: {named}")
PY

step "artifact identity: the hashes of the generator equal sha256sum of the files"
# The identity of the artifact in an observation record is the SHA-256 of the Rust text.
hashed=0
for kind in rust wesl; do
  case "$kind" in rust) file=out/runtime_monitor.rs ;; *) file=out/runtime_monitor.wesl ;; esac
  stated=$(sed -n "s/^$kind \([0-9a-f]\{64\}\)\$/\1/p" out/hashes.txt)
  actual=$(sha256sum "$file" | cut -d' ' -f1)
  [ -n "$stated" ] && [ "$stated" = "$actual" ] || { echo "$kind: the generator states $stated, sha256sum of $file is $actual" >&2; exit 1; }
  grep -qF "\"$kind\": {\"sha256\": \"$stated\"}" out/manifest.json || { echo "out/manifest.json: no hash $stated for $kind" >&2; exit 1; }
  hashed=$((hashed + 1))
done
python3 "$tc" set "$rec" hash.files "$hashed"
artifact=$(sha256sum out/runtime_monitor.rs | cut -d' ' -f1)
# Negative control: the file with one byte appended has another hash.
{ cat out/runtime_monitor.rs; echo; } > out/other_artifact.rs
other=$(sha256sum out/other_artifact.rs | cut -d' ' -f1)
[ "$other" != "$artifact" ] || { echo "a changed artifact has the same hash" >&2; exit 1; }

step "the vectors against Python's int (check_vectors.py)"
python3 check_vectors.py out/vectors.txt | tee out/check_vectors.log
python3 "$tc" grab "$rec" python.count out/check_vectors.log "^Lean vectors compared with Python's int: ([0-9]+), [0-9]+ mismatches\$"
python3 "$tc" grab "$rec" python.mismatches out/check_vectors.log "^Lean vectors compared with Python's int: [0-9]+, ([0-9]+) mismatches\$"

step "negative control: check_vectors.py rejects a weaker bound, a mutated tolerance, a success of the inline monitor on a violation, an enforcement that keeps the result and a sum that does not wrap"
# One more line of the vectors, each with a wrong result: monitor_between reporting 1 on
# (0xFFFFFFFF, 3, 1), as the monitor of the weaker bound y <= max(a, b) does; monitor_near
# reporting 1 on (100, 100, 117), as the monitor with the tolerance 17 does; midpoint_monitored
# reporting the verdict 1 on (0xFFFFFFFF, 3); midpoint_enforced returning the kernel's value 1
# there; and midpoint returning (a + b) / 2 of the integers. check_vectors.py must exit with 1
# and report exactly one mismatch, at the number of the added line, with the arguments of that
# line.
planted=$(($(wc -l < out/vectors.txt) + 1))
controls=0
while IFS= read -r line; do
  { cat out/vectors.txt; echo "$line"; } > out/vectors_control.txt
  set +e
  python3 check_vectors.py out/vectors_control.txt > out/check_vectors_control.log 2>&1
  rc=$?
  set -e
  # `name args` of the added line, as check_vectors.py prints it: `name(a, b)` or `name(a, b, y)`.
  cname=${line%% *}
  cargs=${line#* }
  cargs=${cargs% = *}
  if [ "$rc" -ne 1 ] || ! grep -qE "^Lean vectors compared with Python's int: [0-9]+, 1 mismatches\$" out/check_vectors_control.log \
    || ! grep -qF "line $planted: $cname(${cargs// /, }): vector " out/check_vectors_control.log; then
    cat out/check_vectors_control.log >&2
    echo "check_vectors.py did not report exactly one mismatch, at line $planted (exit code $rc): $line" >&2
    exit 1
  fi
  echo "check_vectors.py: one mismatch at line $planted (exit code 1), as expected: $line"
  controls=$((controls + 1))
done <<'LINES'
monitor_between 4294967295 3 1 = 1
monitor_near 100 100 117 = 1
midpoint_monitored 4294967295 3 = 1 1
midpoint_enforced 4294967295 3 = 1 0
midpoint 4294967295 3 = 2147483649
LINES
[ "$controls" -eq 5 ] || { echo "expected 5 controls of the vectors, ran $controls" >&2; exit 1; }

step "static cost: the committed cost.json equals the generator's (scripts/cost-check.py)"
lake exe generate cost > out/cost.json
python3 ../../scripts/cost-check.py cost.json out/cost.json out/manifest.json

step "rustc compiles the emitted Rust (printed from the Rust AST; shared checker, full library build)"
bash "$checker" rust out out/runtime_monitor.rs
python3 "$tc" set "$rec" rustc "$(rustc --version | cut -d' ' -f2)"
python3 "$tc" set "$rec" host "$(uname -m) $(uname -s)"

step "naga validates the emitted WESL as WGSL (printed from the WGSL AST; shared checker)"
bash "$checker" wgsl out/runtime_monitor.wesl
python3 "$tc" set "$rec" naga-cli "$(naga --version)"

step "generate check: the proven claims are met; f32_monitor, which is not proven, is not"
lake exe generate check contract_fragment=proven,monitor_agreement_rust=proven,monitor_agreement_wesl=proven,outcomes_defined=proven,unsupported_refused=proven,unchecked_not_success=proven,policies=proven,monitoring_not_enforcement=proven,no_universal_claim=proven,kernel_programs_rust=proven,kernel_programs_wesl=proven,records_bound=proven,negative_controls_model=proven
set +e
lake exe generate check monitor_agreement_rust=proven,monitor_agreement_wesl=proven,f32_monitor=proven > out/check_unmet.log 2>&1
rc=$?
set -e
cat out/check_unmet.log
if [ "$rc" -ne 1 ] || ! grep -qF 'f32_monitor: required proven, actual unknown' out/check_unmet.log \
  || [ "$(grep -c '^  [a-z_0-9]*: required' out/check_unmet.log || true)" -ne 1 ]; then
  echo "generate check did not report exactly f32_monitor as unmet with exit code 1 (exit code $rc)" >&2
  exit 1
fi
echo "generate check: f32_monitor unmet (exit code 1), as expected"

step "the emitted Rust against the vectors (monitor_cpu.rs vectors)"
rustc --edition=2021 -Dwarnings -O monitor_cpu.rs --extern runtime_monitor=out/libruntime_monitor.rlib -o out/monitor_cpu
./out/monitor_cpu vectors out/vectors.txt | tee out/monitor_cpu.log
python3 "$tc" grab "$rec" cpu.vectors out/monitor_cpu.log '^vectors: ([0-9]+) lines, [0-9]+ mismatches$'
python3 "$tc" grab "$rec" cpu.vectors.mismatches out/monitor_cpu.log '^vectors: [0-9]+ lines, ([0-9]+) mismatches$'

step "observation records: the adapter repeats the runs, bound to the artifact and the context (monitor_cpu.rs observe, check_observations.py)"
# The context of the records: the hash of the Rust file that was compiled above, the rustc that
# compiled it and the machine. The strings are gathered here; the adapter writes what it is
# given.
toolchain="rustc-$(rustc --version | cut -d' ' -f2)"
target="$(uname -m)-$(uname -s)"
./out/monitor_cpu observe out/calls.txt "$artifact" "$toolchain" "$target" out/observations.txt | tee out/observe.log
python3 "$tc" grab "$rec" obs.calls out/observe.log '^observations: ([0-9]+) calls, [0-9]+ mismatches against the model$'
python3 "$tc" grab "$rec" obs.model.mismatches out/observe.log '^observations: [0-9]+ calls, ([0-9]+) mismatches against the model$'
python3 check_observations.py out/observations.txt out/runtime_monitor.rs "$toolchain" "$target" out/contracts.txt | tee out/check_observations.log
python3 "$tc" grab "$rec" obs.records out/check_observations.log "^records compared with the artifact, the context and Python's int: ([0-9]+), [0-9]+ mismatches\$"
python3 "$tc" grab "$rec" obs.mismatches out/check_observations.log "^records compared with the artifact, the context and Python's int: [0-9]+, ([0-9]+) mismatches\$"
for run in sampled unsampled every4 always4 off near f32; do
  python3 "$tc" grab "$rec" "finding.$run" out/check_observations.log "^finding $run: (.*)\$"
done

step "negative control: check_observations.py rejects a success of a call that was not checked, a success of a violating call, a success of an unsupported contract, a violation where the contract holds, and a record of another artifact, toolchain or target, with a shifted call number or with a wrong output"
# One more record, each wrong in one way, then `|` and the reason that check_observations.py
# must give for it: a success recorded under the policy off; a success recorded for the
# violating call (0xFFFFFFFF, 3); a success recorded for the contract without a monitor; a
# violation recorded for (1, 3), where between holds; a correct outcome with the hash of
# out/other_artifact.rs; with the toolchain rustc-0.0.0; with the target none-None; with the
# call number 1 as the first call of its run; and with the output 3 for (1, 3), whose midpoint
# is 2 (between holds of (1, 3, 3) too, so only the output is wrong).
# check_observations.py must exit with 1 and report exactly one mismatch, at the number of the
# added line, with that reason and no other.
planted=$(($(wc -l < out/observations.txt) + 1))
controls=0
while IFS='|' read -r line reason; do
  for v in line reason; do
    t=${!v}
    t=${t//@ARTIFACT@/$artifact}
    t=${t//@OTHER@/$other}
    t=${t//@TOOLCHAIN@/$toolchain}
    t=${t//@TARGET@/$target}
    printf -v "$v" '%s' "$t"
  done
  { cat out/observations.txt; echo "$line"; } > out/observations_control.txt
  set +e
  python3 check_observations.py out/observations_control.txt out/runtime_monitor.rs "$toolchain" "$target" out/contracts.txt > out/check_observations_control.log 2>&1
  rc=$?
  set -e
  if [ "$rc" -ne 1 ] || ! grep -qE "^records compared with the artifact, the context and Python's int: [0-9]+, 1 mismatches\$" out/check_observations_control.log \
    || ! grep -qxF "line $planted: run control $reason" out/check_observations_control.log; then
    cat out/check_observations_control.log >&2
    echo "check_observations.py did not report exactly one mismatch, at line $planted, as '$reason' (exit code $rc): $line" >&2
    exit 1
  fi
  echo "check_observations.py: one mismatch at line $planted (exit code 1), as expected: $reason"
  controls=$((controls + 1))
done <<'LINES'
run=control contract=between artifact=@ARTIFACT@ toolchain=@TOOLCHAIN@ target=@TARGET@ policy=off call=0 a=1 b=3 y=2 outcome=success|call 0: outcome success, Python unchecked
run=control contract=between artifact=@ARTIFACT@ toolchain=@TOOLCHAIN@ target=@TARGET@ policy=always call=0 a=4294967295 b=3 y=1 outcome=success|call 0: outcome success, Python violation
run=control contract=near_f32 artifact=@ARTIFACT@ toolchain=@TOOLCHAIN@ target=@TARGET@ policy=always call=0 a=1 b=3 y=2 outcome=success|call 0: outcome success, Python unsupported
run=control contract=between artifact=@ARTIFACT@ toolchain=@TOOLCHAIN@ target=@TARGET@ policy=always call=0 a=1 b=3 y=2 outcome=violation|call 0: outcome violation, Python success
run=control contract=between artifact=@OTHER@ toolchain=@TOOLCHAIN@ target=@TARGET@ policy=always call=0 a=1 b=3 y=2 outcome=success|call 0: artifact @OTHER@, the file has @ARTIFACT@
run=control contract=between artifact=@ARTIFACT@ toolchain=rustc-0.0.0 target=@TARGET@ policy=always call=0 a=1 b=3 y=2 outcome=success|call 0: context rustc-0.0.0 @TARGET@, expected @TOOLCHAIN@ @TARGET@
run=control contract=between artifact=@ARTIFACT@ toolchain=@TOOLCHAIN@ target=none-None policy=always call=0 a=1 b=3 y=2 outcome=success|call 0: context @TOOLCHAIN@ none-None, expected @TOOLCHAIN@ @TARGET@
run=control contract=between artifact=@ARTIFACT@ toolchain=@TOOLCHAIN@ target=@TARGET@ policy=always call=1 a=1 b=3 y=2 outcome=success|call 1: call 1, expected 0
run=control contract=between artifact=@ARTIFACT@ toolchain=@TOOLCHAIN@ target=@TARGET@ policy=always call=0 a=1 b=3 y=3 outcome=success|call 0: output 3, Python 2
LINES
[ "$controls" -eq 9 ] || { echo "expected 9 controls of the records, ran $controls" >&2; exit 1; }
python3 "$tc" set "$rec" obs.controls "$controls"

step "negative control: five mutated copies of the emitted Rust, each of one function, fail monitor_cpu.rs on the vectors of that function only"
# mutate NAME FN FROM TO: a copy of the emitted Rust with the fixed text FROM, which must occur
# exactly once in the body of the function FN (from `pub fn FN(` to the closing brace of the
# item), replaced by TO; it must compile and make monitor_cpu exit with 1, with mismatches on
# the vectors of FN and none on the vectors of the other functions.
mutants=0
mutate() {
  local name="$1" fn="$2" dir="out/mutants/$1" code
  mkdir -p "$dir"
  python3 - "$fn" "$3" "$4" out/runtime_monitor.rs "$dir/runtime_monitor.rs" <<'PY'
import sys
fn, old, new, src, dst = sys.argv[1:]
text = open(src).read()
start = text.find(f"pub fn {fn}(")
if start < 0:
    sys.exit(f"no function {fn}")
end = text.index("\n}\n", start) + 3
body = text[start:end]
if body.count(old) != 1:
    sys.exit(f"the text to mutate occurs {body.count(old)} times in {fn}: {old}")
open(dst, "w").write(text[:start] + body.replace(old, new) + text[end:])
PY
  rustc --edition=2021 --crate-type lib -Dwarnings --crate-name runtime_monitor "$dir/runtime_monitor.rs" -o "$dir/libruntime_monitor.rlib"
  rustc --edition=2021 -Dwarnings -O monitor_cpu.rs --extern runtime_monitor="$dir/libruntime_monitor.rlib" -o "$dir/monitor_cpu"
  set +e
  "$dir/monitor_cpu" vectors out/vectors.txt > "$dir/log" 2>&1
  code=$?
  set -e
  if [ "$code" != 1 ] || ! grep -q "^function $fn: [0-9]* vectors, [1-9][0-9]* mismatches\$" "$dir/log" \
    || [ "$(grep -c '^function [a-z_0-9]*: [0-9]* vectors, [1-9][0-9]* mismatches$' "$dir/log")" -ne 1 ]; then
    cat "$dir/log" >&2
    echo "mutant $name: exit code $code, expected 1 with mismatches on the vectors of $fn and of no other function" >&2
    exit 1
  fi
  mutants=$((mutants + 1))
  echo "mutant $name: $(grep -m1 "^function $fn:" "$dir/log")"
}
# monitor_between: the lower bound a <= y of the first clause always holds (a weaker bound).
mutate between-weaker monitor_between 'if y < a { 0u32 } else { 1u32 }' 'if y < a { 1u32 } else { 1u32 }'
# monitor_near: the tolerance is 17.
mutate near-tolerance monitor_near 'if 16u32 < ' 'if 17u32 < '
# monitor_near: the bound of the precondition is 33.
mutate near-precondition monitor_near 'if 32u32 < ' 'if 33u32 < '
# midpoint_monitored: the output without the shift, so monitoring changes the result.
mutate monitored-no-shift midpoint_monitored 'let y = a.wrapping_add(b) >> 1u32;' 'let y = a.wrapping_add(b);'
# midpoint_enforced: the default is 1.
mutate enforced-default midpoint_enforced '[if ok == 0u32 { 0u32 } else { y }, ok]' '[if ok == 0u32 { 1u32 } else { y }, ok]'
[ "$mutants" -eq 5 ] || { echo "expected 5 mutants, ran $mutants" >&2; exit 1; }
python3 "$tc" set "$rec" mutants.count "$mutants"

step "tested claims: the manifest states what the checks above observed"
python3 "$tc" verify "$rec" tested-claims.txt out/manifest.json
# Teeth: the manifest with a wrong count of the vectors must fail.
n=$(sed -n 's/^vectors: \([0-9]*\) lines.*/\1/p' out/monitor_cpu.log)
python3 "$tc" teeth "$rec" tested-claims.txt out/manifest.json cpu_matches_vectors \
  "on the $n vector argument lists" "on the $((n + 1)) vector argument lists"

current=""
echo "All runtime-monitor checks passed."
