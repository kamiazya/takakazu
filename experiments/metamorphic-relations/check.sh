#!/usr/bin/env bash
# Run the checks of the metamorphic-relations experiment.
# Exit code 0 means every check passed. On the first failure, print which check failed
# and exit with a nonzero code.
#
# Steps: the self-test of the shared checker of emitted code (scripts/check-generated.sh);
# evident-std and the shared evidentc library each on its own; the proofs, the fixed
# counterexamples (decided by the kernel) and the generator (Lean core, evidentc,
# experiments/overflow-policy, experiments/two-sum and experiments/refined-values, no mathlib,
# every Lean process under a bound of 3 GiB of resident memory); no native_decide; axioms of the
# theorems (none may trust Lean.ofReduceBool), and every theorem that a proven claim, a refuted
# claim or a specification of the manifest names must be among them; code generation (rust,
# wesl, rows, counterexamples, boundary, manifest; `generate rows` fails unless every row
# satisfies its precondition and its relation in the model, `generate counterexamples` unless
# every row fails its relation, `generate boundary` unless the tolerance gives each result its
# stated verdict); the rows in Python (check_relations.py), and seven rows that it must each
# reject with exactly one mismatch, at the added line; rustc on the emitted Rust and naga on
# the emitted WESL (through the shared checker); the requirement checker (the proven claims
# met; relation_adequacy, which is not proven, unmet); the relations on the compiled Rust
# (relations_cpu.rs): every row holds, every counterexample row is violated, every boundary row
# has its stated verdict; a run without the rows of one specification, five runs with a row
# outside a precondition and a run with a counterexample row that holds must each fail; two
# copies of relations_cpu.rs with the spacing of the tolerance doubled and halved must each
# fail on the boundary rows; five mutated copies of the emitted Rust must each fail on their
# planted row with the outputs of the theorem about the mutant, with violations of the
# expected specifications only; and two mutated copies that no relation catches must pass
# while returning, on a fixed row, the outputs of the theorem about them and not those of the
# emitted function.
# Last, tested claims: the manifest must state what these checks observe (tool versions,
# counts; out/tested-claims.json), by scripts/tested-claims.py verify with the rules in
# tested-claims.txt; a copy with a wrong count must fail that verification.
#
# The emitted WGSL is validated, not run: there is no GPU run of this experiment.
#
# Usage: bash experiments/metamorphic-relations/check.sh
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

step "lake build (checks the proofs and the fixed counterexamples), every process under $((rss_kib / 1048576)) GiB of resident memory"
$lean_mem "$rss_kib" --vm-kib "$vm_kib" -- lake build

step "no native_decide in the sources"
if grep -rn "native_decide" Metamorphic Metamorphic.lean Main.lean; then
  echo "native_decide is not allowed (the kernel must decide concrete statements)" >&2
  exit 1
fi

step "axioms of the theorems"
axioms=$($lean_mem "$rss_kib" --vm-kib "$vm_kib" -- lake env lean Axioms.lean)
echo "$axioms"
# No proof here may trust the compiler (Lean.ofReduceBool).
python3 -I ../../scripts/check-axioms.py check --count 51 <<<"$axioms"

step "code generation (rust, wesl, rows, counterexamples, boundary, manifest)"
lake exe generate rust > out/metamorphic_relations.rs
lake exe generate wesl > out/metamorphic_relations.wesl
lake exe generate rows > out/rows.txt
lake exe generate counterexamples > out/counterexamples.txt
lake exe generate boundary > out/boundary.txt
lake exe generate manifest > out/manifest.json
for f in out/metamorphic_relations.rs out/metamorphic_relations.wesl out/rows.txt out/counterexamples.txt out/boundary.txt out/manifest.json; do
  [ -s "$f" ] || { echo "generated file is empty: $f" >&2; exit 1; }
done
python3 "$tc" set "$rec" rows.count "$(wc -l < out/rows.txt | tr -d ' ')"
python3 "$tc" set "$rec" rows.specs "$(cut -d' ' -f1 out/rows.txt | sort -u | wc -l | tr -d ' ')"
python3 "$tc" set "$rec" counter.count "$(wc -l < out/counterexamples.txt | tr -d ' ')"
python3 "$tc" set "$rec" boundary.count "$(wc -l < out/boundary.txt | tr -d ' ')"
# The counterexamples of the theorems satAdd_mono_needs_order, wrapAdd_mono_needs_pre,
# roundTrip_needs_pre, roundTrip_identity_refuted and tolerance_accepts_two_outputs.
for row in 'u32_saturating_add_mono 0x00000002 0x00000001 0x00000000' \
  'u32_wrapping_add_mono 0x00000001 0xFFFFFFFF 0x00000001' 'sign_saturating_round_trip 0x80000000' \
  'f32_add_sub_identity 0x3F800000 0x4B800000' 'f32_add_sub_identity 0x3A800001 0x44400000'; do
  grep -qxF "$row" out/counterexamples.txt || { echo "out/counterexamples.txt: missing: $row" >&2; exit 1; }
done
# The boundary rows of the theorems within_boundary and within_off_grid.
for row in 'f32_add_sub_tolerance 0x3F800000 0x3A800000 0x3F800001 accept' 'f32_add_sub_tolerance 0x3F800000 0x3A800000 0x3F800002 reject' \
  'f32_add_sub_tolerance 0x3F800000 0x3A800000 0x3F7FFFFF accept' 'f32_add_sub_tolerance 0x3F800000 0x3A800000 0x3F7FFFFE reject' \
  'f32_add_sub_tolerance 0x3A800000 0x44400000 0x3A7FFFFF off-grid'; do
  grep -qxF "$row" out/boundary.txt || { echo "out/boundary.txt: missing: $row" >&2; exit 1; }
done
# No row carries an output, and the refuted specification has no test case.
if grep -q '=' out/rows.txt out/counterexamples.txt || grep -q '^f32_add_sub_identity ' out/rows.txt; then
  echo "out/rows.txt: a row with an output, or a test case of the refuted specification" >&2
  exit 1
fi

step "every theorem named by a proven or refuted claim or by a specification is listed in Axioms.lean"
python3 - out/manifest.json Axioms.lean <<'PY'
import json, re, sys
manifest, axioms = sys.argv[1:]
listed = set(re.findall(r"^#print axioms (\S+)$", open(axioms).read(), re.M))
missing, named = [], 0
m = json.load(open(manifest))
for c in m["claims"] + m["specifications"]:
    if c["status"] not in ("proven", "refuted"):
        continue
    names = re.findall(r"((?:Metamorphic|OverflowPolicy|TwoSum|RefinedValues)\.[A-Za-z0-9_.']+?)(?=[,; )]|$)", c["evidence"])
    if not names:
        missing.append(f"(no theorem named by {c.get('claim', c.get('name'))})")
    for name in names:
        named += 1
        if name not in listed:
            missing.append(name)
if missing or named == 0:
    sys.exit(f"theorems named by proven or refuted claims but not in Axioms.lean: {missing} (named: {named})")
print(f"theorems named by proven claims, by the refuted claim and by the specifications, all in Axioms.lean: {named}")
PY

step "the rows in Python (check_relations.py)"
python3 check_relations.py out/rows.txt out/counterexamples.txt out/boundary.txt | tee out/check_relations.log
python3 "$tc" grab "$rec" python.rows out/check_relations.log '^rows evaluated in Python: ([0-9]+), [0-9]+ mismatches$'
python3 "$tc" grab "$rec" python.mismatches out/check_relations.log '^rows evaluated in Python: [0-9]+, ([0-9]+) mismatches$'
python3 "$tc" grab "$rec" python.counter out/check_relations.log '^counterexamples evaluated in Python: ([0-9]+), [0-9]+ mismatches$'
python3 "$tc" grab "$rec" python.counter.mismatches out/check_relations.log '^counterexamples evaluated in Python: [0-9]+, ([0-9]+) mismatches$'
python3 "$tc" grab "$rec" python.boundary out/check_relations.log '^boundary rows evaluated in Python: ([0-9]+), [0-9]+ mismatches$'
python3 "$tc" grab "$rec" python.boundary.mismatches out/check_relations.log '^boundary rows evaluated in Python: [0-9]+, ([0-9]+) mismatches$'

step "negative control: check_relations.py rejects four rows outside a precondition, a row of the refuted identity, a counterexample row on which the relation holds, and a boundary row with another verdict"
# One more line of the rows (or of the counterexamples, or of the boundary rows).
# check_relations.py must exit with 1 and report exactly one mismatch, at the number of the
# added line, of the kind given: the monotonicity of the saturating sum with a > c; that of the
# wrapping sum with an overflowing follow-up sum; the round trip on 2^31; the tolerance with
# y = 2^24, outside its range; the identity (x + y) - y = x on x = 1, y = 2^24, whose
# precondition holds and whose relation fails; as a counterexample, the symmetry of the
# saturating sum on (1, 2), which holds; and, as a boundary row, the result 1 + 2^-23 on
# x = 1, y = 2^-10 stated as rejected, which meets the bound with equality.
controls=0
control() {
  local file="$1" summary="$2" kind="$3" line="$4" planted rc f
  planted=$(($(wc -l < "out/$file.txt") + 1))
  for f in rows counterexamples boundary; do cp "out/$f.txt" "out/${f}_control.txt"; done
  echo "$line" >> "out/${file}_control.txt"
  set +e
  python3 check_relations.py out/rows_control.txt out/counterexamples_control.txt out/boundary_control.txt > out/check_relations_control.log 2>&1
  rc=$?
  set -e
  if [ "$rc" -ne 1 ] || ! grep -qE "^$summary evaluated in Python: [0-9]+, 1 mismatches\$" out/check_relations_control.log \
    || [ "$(grep -cE ' evaluated in Python: [0-9]+, 0 mismatches$' out/check_relations_control.log)" -ne 2 ] \
    || ! grep -qE "^line $planted: .*: $kind\$" out/check_relations_control.log \
    || [ "$(grep -c '^line ' out/check_relations_control.log)" -ne 1 ]; then
    cat out/check_relations_control.log >&2
    echo "check_relations.py did not report exactly one mismatch ($kind) at line $planted of $file (exit code $rc): $line" >&2
    exit 1
  fi
  echo "check_relations.py: one mismatch at line $planted of $file (exit code 1), as expected: $line"
  controls=$((controls + 1))
}
control rows rows 'the precondition is false in Python' 'u32_saturating_add_mono 0x00000002 0x00000001 0x00000000'
control rows rows 'the precondition is false in Python' 'u32_wrapping_add_mono 0x00000001 0xFFFFFFFF 0x00000001'
control rows rows 'the precondition is false in Python' 'sign_saturating_round_trip 0x80000000'
control rows rows 'the precondition is false in Python' 'f32_add_sub_tolerance 0x3F800000 0x4B800000'
control rows rows 'the relation is false in Python' 'f32_add_sub_identity 0x3F800000 0x4B800000'
control counterexamples counterexamples 'the relation is true in Python' 'u32_saturating_add_comm 0x00000001 0x00000002'
control boundary 'boundary rows' 'the verdict is accept in Python, stated reject' 'f32_add_sub_tolerance 0x3F800000 0x3A800000 0x3F800001 reject'
[ "$controls" -eq 7 ] || { echo "expected 7 controls of check_relations.py, ran $controls" >&2; exit 1; }

step "rustc compiles the emitted Rust (printed from the Rust AST; shared checker, full library build)"
bash "$checker" rust out out/metamorphic_relations.rs
python3 "$tc" set "$rec" rustc "$(rustc --version | cut -d' ' -f2)"
python3 "$tc" set "$rec" host "$(uname -m) $(uname -s)"

step "naga validates the emitted WESL as WGSL (printed from the WGSL AST; shared checker)"
bash "$checker" wgsl out/metamorphic_relations.wesl
python3 "$tc" set "$rec" naga-cli "$(naga --version)"

step "generate check: the proven claims are met; relation_adequacy, which is not proven, is not"
lake exe generate check relation_checker=proven,u32_symmetry=proven,u32_monotonicity=proven,u32_round_trip=proven,u32_targets=proven,f32_symmetry=proven,f32_tolerance=proven,f32_targets=proven,mutants_caught_in_model=proven,blind_spots=proven
set +e
lake exe generate check u32_symmetry=proven,relation_adequacy=proven > out/check_unmet.log 2>&1
rc=$?
set -e
cat out/check_unmet.log
if [ "$rc" -ne 1 ] || ! grep -qF 'relation_adequacy: required proven, actual unknown' out/check_unmet.log \
  || [ "$(grep -c '^  [a-z_0-9]*: required' out/check_unmet.log || true)" -ne 1 ]; then
  echo "generate check did not report exactly relation_adequacy as unmet with exit code 1 (exit code $rc)" >&2
  exit 1
fi
echo "generate check: relation_adequacy unmet (exit code 1), as expected"

step "the relations on the compiled Rust: every row holds, every counterexample row is violated, every boundary row has its stated verdict"
rustc --edition=2021 -Dwarnings -O relations_cpu.rs --extern metamorphic_relations=out/libmetamorphic_relations.rlib -o out/relations_cpu
./out/relations_cpu out/rows.txt | tee out/relations_cpu.log
./out/relations_cpu --counterexamples out/counterexamples.txt | tee out/relations_cpu_counter.log
./out/relations_cpu --boundary out/boundary.txt | tee out/relations_cpu_boundary.log
python3 "$tc" grab "$rec" cpu.boundary out/relations_cpu_boundary.log '^boundary: ([0-9]+) rows, [0-9]+ as stated$'
python3 "$tc" grab "$rec" cpu.boundary.stated out/relations_cpu_boundary.log '^boundary: [0-9]+ rows, ([0-9]+) as stated$'
summary='^relations: ([0-9]+) rows, ([0-9]+) exercised, ([0-9]+) outside a precondition, ([0-9]+) violations; ([0-9]+) of ([0-9]+) specifications exercised$'
python3 "$tc" grab "$rec" cpu.rows out/relations_cpu.log '^relations: ([0-9]+) rows, '
python3 "$tc" grab "$rec" cpu.outside out/relations_cpu.log '^relations: .*, ([0-9]+) outside a precondition, '
python3 "$tc" grab "$rec" cpu.violations out/relations_cpu.log '^relations: .*, ([0-9]+) violations; '
python3 "$tc" grab "$rec" cpu.specs out/relations_cpu.log '^relations: .*; ([0-9]+) of [0-9]+ specifications exercised$'
python3 "$tc" grab "$rec" cpu.counter out/relations_cpu_counter.log '^counterexamples: ([0-9]+) rows, [0-9]+ violate the relation$'
python3 "$tc" grab "$rec" cpu.counter.violations out/relations_cpu_counter.log '^counterexamples: [0-9]+ rows, ([0-9]+) violate the relation$'
grep -qE "$summary" out/relations_cpu.log || { echo "out/relations_cpu.log: no summary line" >&2; exit 1; }

step "negative control: a run that exercises nothing of one specification, five rows outside a precondition, and a counterexample row that holds each fail relations_cpu.rs"
# expect_fail NAME TEXT COMMAND...: the command must exit with 1 and print the line TEXT.
expect_fail() {
  local name="$1" text="$2" rc
  shift 2
  set +e
  "$@" > "out/$name.log" 2>&1
  rc=$?
  set -e
  if [ "$rc" -ne 1 ] || ! grep -qxF "$text" "out/$name.log"; then
    cat "out/$name.log" >&2
    echo "$name: exit code $rc, expected 1 with the line: $text" >&2
    exit 1
  fi
  echo "$name: exit code 1 with: $text"
}
# Without the rows of u32_wrapping_add_mono every remaining relation holds; the run must fail
# because that specification is not exercised.
grep -v '^u32_wrapping_add_mono ' out/rows.txt > out/rows_missing.txt
expect_fail control_missing 'specification u32_wrapping_add_mono: no test case exercised' ./out/relations_cpu out/rows_missing.txt
grep -qE '^relations: .* 0 outside a precondition, 0 violations; 6 of 7 specifications exercised$' out/control_missing.log \
  || { cat out/control_missing.log >&2; echo "control_missing: another failure than the specification without rows" >&2; exit 1; }
python3 "$tc" set "$rec" control.missing 1
# One more row, outside the precondition of its specification: the harness must report it as
# outside the precondition, and must not count it as exercised or as a violation. A harness
# that did not evaluate that clause of the precondition would report a violation (the first
# four rows fail their relation: 2 and 1; 2 and 1; 2 and 0; 2^31 - 1 for 2^31) or would pass
# (the last: on x = 1, y = 2^24 the result 0 is within the tolerance, which is 2 there). The
# clauses: a <= c of both monotonicities; c + b < 2^32; x < 2^31; the range of the exponents.
outside_line=$(($(wc -l < out/rows.txt) + 1))
outside=0
while IFS= read -r row; do
  { cat out/rows.txt; echo "$row"; } > out/rows_outside.txt
  expect_fail control_outside "line $outside_line: $row: the precondition does not hold" ./out/relations_cpu out/rows_outside.txt
  grep -qE '^relations: .* 1 outside a precondition, 0 violations; 7 of 7 specifications exercised$' out/control_outside.log \
    || { cat out/control_outside.log >&2; echo "control_outside: another failure than the row outside the precondition: $row" >&2; exit 1; }
  outside=$((outside + 1))
done <<'ROWS'
u32_saturating_add_mono 0x00000002 0x00000001 0x00000000
u32_wrapping_add_mono 0x00000002 0x00000001 0x00000000
u32_wrapping_add_mono 0x00000001 0xFFFFFFFF 0x00000001
sign_saturating_round_trip 0x80000000
f32_add_sub_tolerance 0x3F800000 0x4B800000
ROWS
[ "$outside" -eq 5 ] || { echo "expected 5 rows outside a precondition, ran $outside" >&2; exit 1; }
python3 "$tc" set "$rec" control.outside "$outside"
# A row on which the relation holds is not a counterexample.
{ cat out/counterexamples.txt; echo 'u32_saturating_add_comm 0x00000001 0x00000002'; } > out/counter_holds.txt
expect_fail control_counter "line $(($(wc -l < out/counterexamples.txt) + 1)): u32_saturating_add_comm 0x00000001 0x00000002: the relation holds" ./out/relations_cpu --counterexamples out/counter_holds.txt
python3 "$tc" set "$rec" control.counter 1

step "negative control: relations_cpu.rs with the spacing of the tolerance doubled, and halved, fails on the boundary rows"
# harness_mutant NAME FROM TO SUMMARY LINE...: a copy of relations_cpu.rs with the fixed text
# FROM, which must occur exactly once, replaced by TO, built against the emitted Rust, must
# exit with 1 on the boundary rows and print SUMMARY and each LINE, and no other line that
# starts with `line`.
harness_mutants=0
harness_mutant() {
  local name="$1" dir="out/harness/$1" summary="$4" rc text
  mkdir -p "$dir"
  python3 - "$2" "$3" relations_cpu.rs "$dir/relations_cpu.rs" <<'PY'
import sys
old, new, src, dst = sys.argv[1:]
text = open(src).read()
if text.count(old) != 1:
    sys.exit(f"the text to change occurs {text.count(old)} times in relations_cpu.rs: {old}")
open(dst, "w").write(text.replace(old, new))
PY
  rustc --edition=2021 -Dwarnings -O "$dir/relations_cpu.rs" --extern metamorphic_relations=out/libmetamorphic_relations.rlib -o "$dir/relations_cpu"
  shift 4
  set +e
  "$dir/relations_cpu" --boundary out/boundary.txt > "$dir/log" 2>&1
  rc=$?
  set -e
  for text in "$summary" "$@"; do
    grep -qxF "$text" "$dir/log" || { cat "$dir/log" >&2; echo "harness $name: missing the line: $text" >&2; exit 1; }
  done
  if [ "$rc" -ne 1 ] || [ "$(grep -c '^line ' "$dir/log")" -ne "$#" ]; then
    cat "$dir/log" >&2
    echo "harness $name: exit code $rc, expected 1 with exactly $# lines of wrong verdicts" >&2
    exit 1
  fi
  harness_mutants=$((harness_mutants + 1))
  echo "harness $name: $summary"
}
# The spacing doubled: the two rejected results next to the bound are accepted.
harness_mutant tolerance-loose '1 << (a.ilog2() - 23)' '1 << (a.ilog2() - 22)' 'boundary: 5 rows, 3 as stated' \
  'line 2: f32_add_sub_tolerance 0x3F800000 0x3A800000 0x3F800002 reject: the verdict is accept' \
  'line 4: f32_add_sub_tolerance 0x3F800000 0x3A800000 0x3F7FFFFE reject: the verdict is accept'
# The spacing halved: the two accepted results at the bound are rejected.
harness_mutant tolerance-tight '1 << (a.ilog2() - 23)' '1 << (a.ilog2() - 24)' 'boundary: 5 rows, 3 as stated' \
  'line 1: f32_add_sub_tolerance 0x3F800000 0x3A800000 0x3F800001 accept: the verdict is reject' \
  'line 3: f32_add_sub_tolerance 0x3F800000 0x3A800000 0x3F7FFFFF accept: the verdict is reject'
[ "$harness_mutants" -eq 2 ] || { echo "expected 2 changed copies of the harness, ran $harness_mutants" >&2; exit 1; }
python3 "$tc" set "$rec" control.harness "$harness_mutants"

step "negative control: five mutated copies of the emitted Rust fail on their planted row; two that no relation catches pass and return another output"
# mutate NAME FN FROM TO: a copy of the emitted Rust with the fixed text FROM, which must occur
# exactly once in the body of the function FN (from `pub fn FN(` to the closing brace of the
# item), replaced by TO, compiled, with relations_cpu built against it.
mutate() {
  local fn="$2" dir="out/mutants/$1"
  mkdir -p "$dir"
  python3 - "$fn" "$3" "$4" out/metamorphic_relations.rs "$dir/metamorphic_relations.rs" <<'PY'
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
  rustc --edition=2021 --crate-type lib -Dwarnings --crate-name metamorphic_relations "$dir/metamorphic_relations.rs" -o "$dir/libmetamorphic_relations.rlib"
  rustc --edition=2021 -Dwarnings -O relations_cpu.rs --extern metamorphic_relations="$dir/libmetamorphic_relations.rlib" -o "$dir/relations_cpu"
}
# caught NAME FN FROM TO ROW SPECS SOURCE FOLLOW_UP: the mutant must make relations_cpu exit
# with 1, with a violation on the line of ROW (a test case of out/rows.txt) whose two outputs
# are SOURCE and FOLLOW_UP (those of the theorem about the mutant), no row outside a
# precondition, and violations of exactly the specifications SPECS (in the order of the
# harness).
caught=0
caught() {
  local name="$1" row="$5" want="$6" dir="out/mutants/$1" code line got
  local outputs="(source output $7, follow-up output $8)"
  mutate "$name" "$2" "$3" "$4"
  line=$(grep -nxF "$row" out/rows.txt | cut -d: -f1)
  [ -n "$line" ] || { echo "mutant $name: the planted row is not a test case: $row" >&2; exit 1; }
  set +e
  "$dir/relations_cpu" out/rows.txt > "$dir/log" 2>&1
  code=$?
  set -e
  got=$(sed -n 's/^specification \([a-z_0-9]*\): [0-9]* rows, [0-9]* exercised, [1-9][0-9]* violations$/\1/p' "$dir/log" | tr '\n' ' ')
  if [ "$code" != 1 ] || ! grep -qxF "line $line: $row: the relation is violated $outputs" "$dir/log" \
    || ! grep -q ', 0 outside a precondition, ' "$dir/log" || [ "$got" != "$want " ]; then
    cat "$dir/log" >&2
    echo "mutant $name: exit code $code, violations of '$got'; expected 1, a violation at line $line $outputs and violations of '$want '" >&2
    exit 1
  fi
  caught=$((caught + 1))
  echo "mutant $name: $(grep -m1 "^line $line: " "$dir/log")"
}
# blind NAME FN FROM TO ROW EMITTED MUTANT: the mutant must make relations_cpu exit with 0,
# with no violation and the same numbers of rows as the emitted code; on ROW (with --outputs,
# which evaluates no precondition) the emitted code must print the outputs EMITTED and the
# mutant the outputs MUTANT, those of the theorem about the mutant.
blind=0
blind() {
  local name="$1" row="$5" dir="out/mutants/$1" code
  mutate "$name" "$2" "$3" "$4"
  set +e
  "$dir/relations_cpu" out/rows.txt > "$dir/log" 2>&1
  code=$?
  set -e
  echo "$row" > "$dir/row.txt"
  ./out/relations_cpu --outputs "$dir/row.txt" > "$dir/outputs_emitted.txt"
  "$dir/relations_cpu" --outputs "$dir/row.txt" > "$dir/outputs_mutant.txt"
  if [ "$code" != 0 ] || ! cmp -s <(grep '^relations: ' out/relations_cpu.log) <(grep '^relations: ' "$dir/log") \
    || [ "$6" = "$7" ] || [ "$(cat "$dir/outputs_emitted.txt")" != "$row -> $6" ] \
    || [ "$(cat "$dir/outputs_mutant.txt")" != "$row -> $7" ]; then
    cat "$dir/log" "$dir/outputs_emitted.txt" "$dir/outputs_mutant.txt" >&2
    echo "mutant $name: exit code $code; expected 0, the summary of the emitted code, and on $row the outputs $6 of the emitted code and $7 of the mutant" >&2
    exit 1
  fi
  blind=$((blind + 1))
  echo "mutant $name: passes; emitted $(cat "$dir/outputs_emitted.txt"); mutant $(cat "$dir/outputs_mutant.txt")"
}
# Metamorphic.satFirst: the first operand on overflow.
caught sat-first u32_saturating_add '{ 4294967295u32 }' '{ a }' \
  'u32_saturating_add_comm 0x00000001 0xFFFFFFFF' 'u32_saturating_add_comm u32_saturating_add_mono' \
  0x00000001 0xFFFFFFFF
# Metamorphic.satZero: 0 on overflow. Symmetric, so only the monotonicity catches it.
caught sat-zero u32_saturating_add '{ 4294967295u32 }' '{ 0u32 }' \
  'u32_saturating_add_mono 0x00000001 0xFFFFFFFF 0x00000001' 'u32_saturating_add_mono' \
  0x00000002 0x00000000
# Metamorphic.encOr1: the encoder sets the lowest bit.
caught enc-or1 u32_to_i32_saturating '{ x } else' '{ x | 1u32 } else' \
  'sign_saturating_round_trip 0x00000002' 'sign_saturating_round_trip' 0x00000003 0x00000003
# Metamorphic.addTwice: a + (b + b).
caught add-twice f32_add '(a) + (b)' '(a) + ((b) + (b))' \
  'f32_add_comm 0x3F800000 0x40000000' 'f32_add_comm f32_add_sub_tolerance' 0x40A00000 0x40800000
# Metamorphic.subTwice: a - (b + b).
caught sub-twice f32_sub '(a) - (b)' '(a) - ((b) + (b))' \
  'f32_add_sub_tolerance 0x3F800000 0x40000000' 'f32_add_sub_tolerance' 0x40400000 0xBF800000
[ "$caught" -eq 5 ] || { echo "expected 5 mutants that a relation catches, ran $caught" >&2; exit 1; }
# Metamorphic.constMax: 2^32 - 1 on every input (Metamorphic.constMax_blind).
blind sat-const u32_saturating_add 'else { a.wrapping_add(b) }' 'else { 4294967295u32 }' \
  'u32_saturating_add_comm 0x00000000 0x00000000' '0x00000000 0x00000000' '0xFFFFFFFF 0xFFFFFFFF'
# Metamorphic.encId: the identity as the encoder (Metamorphic.encId_blind); it differs from the
# encoder on 2^31, outside the precondition of the round trip.
blind enc-id u32_to_i32_saturating 'else { 2147483647u32 }' 'else { x }' \
  'sign_saturating_round_trip 0x80000000' '0x7FFFFFFF 0x7FFFFFFF' '0x80000000 0x00000000'
[ "$blind" -eq 2 ] || { echo "expected 2 mutants that no relation catches, ran $blind" >&2; exit 1; }
python3 "$tc" set "$rec" mutants.caught "$caught"
python3 "$tc" set "$rec" mutants.blind "$blind"

step "tested claims: the manifest states what the checks above observed"
python3 "$tc" verify "$rec" tested-claims.txt out/manifest.json
# Teeth: the manifest with a wrong count of the test cases must fail.
n=$(sed -n 's/^relations: \([0-9]*\) rows.*/\1/p' out/relations_cpu.log)
python3 "$tc" teeth "$rec" tested-claims.txt out/manifest.json cpu_relations \
  "satisfy the relations on the $n test cases" "satisfy the relations on the $((n + 1)) test cases"

current=""
echo "All metamorphic-relations checks passed."
