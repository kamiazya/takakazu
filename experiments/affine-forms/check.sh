#!/usr/bin/env bash
# Run the checks of the affine-forms experiment.
# Exit code 0 means every check passed. On the first failure, print which check failed
# and exit with a nonzero code.
#
# Steps: the self-test of the shared checker of emitted code (scripts/check-generated.sh);
# evident-std and the shared evidentc library each on its own; the proofs, the negative controls
# (AffineForms.Controls, decided by the kernel) and the generator (Lean core and evidentc only,
# every Lean process under a bound of 4 GiB of virtual memory); no native_decide, sorry or
# axiom in the sources; axioms of the theorems (none may trust Lean.ofReduceBool), and every
# theorem that a proven or refuted claim of the manifest names must be among them; code
# generation (rust, wesl, vectors, manifest; `generate vectors` fails unless every integer of
# its lines fits an i32); the committed cost.json against the generator's
# (scripts/cost-check.py, with its negative control) and its static counts against a count of
# the operations in the emitted Rust text (a mutated text must differ); rustc on the emitted
# Rust and naga on the emitted WESL (through the shared checker); the requirement checker (the
# proven claims met; expression_evaluator, which is not proven, unmet); the emitted Rust
# against the vectors and the sampled enclosure test (vectors_cpu.rs); and six mutated copies
# of the emitted Rust, each of which must make vectors_cpu.rs fail.
# Last, tested claims: the manifest must state what these checks observe (tool versions,
# counts; out/tested-claims.json), by scripts/tested-claims.py verify with the rules in
# tested-claims.txt; a copy with a wrong count must fail that verification.
#
# The emitted WESL is validated only; nothing runs it, and no GPU run is made.
#
# Usage: bash experiments/affine-forms/check.sh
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
rm -rf out
mkdir -p out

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

step "no native_decide, sorry or axiom in the sources"
if grep -rnw -e native_decide -e sorry -e axiom AffineForms AffineForms.lean Main.lean; then
  echo "native_decide, sorry and axiom are not allowed" >&2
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
if [ "$reports" -ne 46 ]; then
  echo "expected axiom reports for 46 theorems, got $reports" >&2
  exit 1
fi

step "code generation (rust, wesl, vectors, manifest)"
lake exe generate rust > out/affine_forms.rs
lake exe generate wesl > out/affine_forms.wesl
lake exe generate vectors > out/vectors.txt
lake exe generate manifest > out/manifest.json
for f in out/affine_forms.rs out/affine_forms.wesl out/vectors.txt out/manifest.json; do
  [ -s "$f" ] || { echo "generated file is empty: $f" >&2; exit 1; }
done

step "every theorem named by a proven or refuted claim is listed in Axioms.lean"
python3 - out/manifest.json Axioms.lean <<'PY'
import json, re, sys
manifest, axioms = sys.argv[1:]
listed = set(re.findall(r"^#print axioms (\S+)$", open(axioms).read(), re.M))
missing, named = [], 0
for c in json.load(open(manifest))["claims"]:
    if c["status"] not in ("proven", "refuted"):
        continue
    for name in re.findall(r"(AffineForms\.[A-Za-z0-9_.]+?)(?=[,; )]|$)", c["evidence"]):
        named += 1
        if name not in listed:
            missing.append(name)
if missing or named == 0:
    sys.exit(f"theorems named by proven or refuted claims but not in Axioms.lean: {missing} (named: {named})")
print(f"theorems named by proven or refuted claims, all in Axioms.lean: {named}")
PY

step "static cost: the committed cost.json equals the generator's (scripts/cost-check.py)"
lake exe generate cost > out/cost.json
python3 ../../scripts/cost-check.py cost.json out/cost.json out/manifest.json

step "rustc compiles the emitted Rust (text written by the generator; shared checker, full library build)"
bash "$checker" rust out out/affine_forms.rs
python3 "$tc" set "$rec" rustc "$(rustc --version | cut -d' ' -f2)"
python3 "$tc" set "$rec" host "$(uname -m) $(uname -s)"

step "naga validates the emitted WESL as WGSL (text written by the generator; shared checker)"
bash "$checker" wgsl out/affine_forms.wesl
python3 "$tc" set "$rec" naga-cli "$(naga --version)"

step "generate check: the proven claims are met; expression_evaluator, which is not proven, is not"
lake exe generate check linear_operations_exact=proven,multiplication_sound=proven,interval_of_form=proven,interval_baseline_sound=proven,cancellation=proven,nonlinear_example=proven,symbol_growth=proven,negative_controls=proven,taylor_first_order=proven
set +e
lake exe generate check multiplication_sound=proven,expression_evaluator=proven > out/check_unmet.log 2>&1
rc=$?
set -e
cat out/check_unmet.log
if [ "$rc" -ne 1 ] || ! grep -qF 'expression_evaluator: required proven, actual unknown' out/check_unmet.log \
  || [ "$(grep -c '^  [a-z_0-9]*: required' out/check_unmet.log || true)" -ne 1 ]; then
  echo "generate check did not report exactly expression_evaluator as unmet with exit code 1 (exit code $rc)" >&2
  exit 1
fi
echo "generate check: expression_evaluator unmet (exit code 1), as expected"

step "the emitted Rust against the vectors, and the sampled enclosure test"
rustc --edition=2021 -Dwarnings -O vectors_cpu.rs --extern affine_forms=out/libaffine_forms.rlib -o out/vectors_cpu
./out/vectors_cpu out/vectors.txt | tee out/vectors_cpu.log
python3 "$tc" grab "$rec" vectors.lines out/vectors_cpu.log '^vectors: ([0-9]+) lines'
for op in add sub neg scale iv mul; do
  python3 "$tc" grab "$rec" "vectors.$op" out/vectors_cpu.log "^vectors: .*[(, ]([0-9]+) $op[,)]"
done
python3 "$tc" grab "$rec" vectors.mismatches out/vectors_cpu.log '^vectors: .*, ([0-9]+) mismatches$'
python3 "$tc" grab "$rec" enclosure.products out/vectors_cpu.log '^enclosure: ([0-9]+) products'
python3 "$tc" grab "$rec" enclosure.outside out/vectors_cpu.log '^enclosure: [0-9]+ products, ([0-9]+) outside$'

step "negative control: six mutated copies of the emitted Rust each fail vectors_cpu.rs"
# mutate NAME FROM TO: a copy of the emitted Rust with every occurrence of the fixed text FROM
# replaced by TO, which must compile and make vectors_cpu exit with 1 with mismatches.
mutants=0
mutate() {
  local name="$1" dir="out/mutants/$1" code
  mkdir -p "$dir"
  python3 - "$2" "$3" out/affine_forms.rs "$dir/affine_forms.rs" <<'PY'
import sys
old, new, src, dst = sys.argv[1:]
text = open(src).read()
if text.count(old) == 0:
    sys.exit(f"the text to mutate does not occur: {old}")
open(dst, "w").write(text.replace(old, new))
PY
  rustc --edition=2021 --crate-type lib -Dwarnings --crate-name affine_forms "$dir/affine_forms.rs" -o "$dir/libaffine_forms.rlib"
  rustc --edition=2021 -Dwarnings -O vectors_cpu.rs --extern affine_forms="$dir/libaffine_forms.rlib" -o "$dir/vectors_cpu"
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
  echo "mutant $name: $(grep -m1 '^vectors:' "$dir/log"); $(grep -m1 '^enclosure:' "$dir/log")"
}
mutate no-remainder 'z.c[fresh].wrapping_add(rad(x).wrapping_mul(rad(y)))' 'z.c[fresh].wrapping_add(0)'
mutate sub-sign 'x.c[i].wrapping_sub(y.c[i])' 'x.c[i].wrapping_add(y.c[i])'
mutate centre-only $'    let r = rad(x);\n    (x.c0.wrapping_sub(r), x.c0.wrapping_add(r))' '    (x.c0, x.c0)'
mutate rad-signed 'r.wrapping_add(x.c[i].wrapping_abs())' 'r.wrapping_add(x.c[i])'
mutate cross-term 'y.c0.wrapping_mul(x.c[i])' 'x.c0.wrapping_mul(x.c[i])'
mutate next-symbol 'z.c[fresh] = z.c[fresh]' 'z.c[(fresh + 1) % N] = z.c[(fresh + 1) % N]'
python3 "$tc" set "$rec" mutants.count "$mutants"
# The mutant without the remainder must also fail the sampled enclosure test.
grep -q '^enclosure: [0-9]* products, [1-9][0-9]* outside$' out/mutants/no-remainder/log \
  || { echo "the mutant without the remainder passed the sampled enclosure test" >&2; exit 1; }

step "static cost: the static counts of cost.json equal a count of the operations in the emitted Rust text"
# count-ops RUST_FILE: the functions and the differences; exit code 1 on a difference.
count_ops() {
  python3 - cost.json "$1" <<'PY'
import json, re, sys
cost, rust = sys.argv[1:]
want = json.load(open(cost))["rust"]
text = open(rust).read()
keys = {"i32.add": ".wrapping_add(", "i32.sub": ".wrapping_sub(", "i32.neg": ".wrapping_neg(",
        "i32.mul": ".wrapping_mul(", "i32.abs": ".wrapping_abs("}
bodies = dict(re.findall(r"^pub fn (\w+)\(.*?\{\n(.*?)^\}$", text, re.M | re.S))
differences = 0
if sorted(bodies) != sorted(want):
    differences += 1
for name, body in bodies.items():
    got = {k: body.count(t) for k, t in keys.items()}
    got["call.rad"] = len(re.findall(r"(?<![\w.])rad\(", body))
    got = {k: v for k, v in got.items() if v}
    if got != want.get(name, {}).get("static"):
        differences += 1
print(f"cost: {len(bodies)} functions, {differences} differences")
sys.exit(1 if differences else 0)
PY
}
count_ops out/affine_forms.rs | tee out/cost_static.log
python3 "$tc" grab "$rec" cost.functions out/cost_static.log '^cost: ([0-9]+) functions'
python3 "$tc" grab "$rec" cost.differences out/cost_static.log '^cost: [0-9]+ functions, ([0-9]+) differences$'
if count_ops out/mutants/no-remainder/affine_forms.rs > out/cost_static_mutant.log; then
  echo "the count of operations did not differ on a mutated text" >&2
  exit 1
fi
echo "negative control: $(cat out/cost_static_mutant.log) on the text without the remainder"

step "tested claims: the manifest states what the checks above observed"
python3 "$tc" verify "$rec" tested-claims.txt out/manifest.json
# Teeth: the manifest with a wrong count of the lines must fail.
n=$(sed -n 's/^vectors: \([0-9]*\) lines.*/\1/p' out/vectors_cpu.log)
python3 "$tc" teeth "$rec" tested-claims.txt out/manifest.json cpu_matches_vectors \
  "on the $n lines" "on the $((n + 1)) lines"

current=""
echo "All affine-forms checks passed."
