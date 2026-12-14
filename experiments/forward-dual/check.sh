#!/usr/bin/env bash
# Run the checks of the forward-dual experiment.
# Exit code 0 means every check passed. On the first failure, print which check failed
# and exit with a nonzero code.
#
# Steps: the self-test of the shared checker of emitted code (scripts/check-generated.sh);
# evident-std and the shared evidentc library each on its own; the mathlib build cache; the
# definitions (ForwardDual.Defs, Lean core and evidentc only) and the generator executable,
# every Lean process under a bound of 3 GiB of resident memory; the proofs (ForwardDual.Proof.*,
# with mathlib; the negative controls of the model, ForwardDual/Proof/Controls.lean, are
# theorems, checked by the build), every Lean process under 6 GiB; no native_decide; axioms of
# the theorems (none may trust Lean.ofReduceBool), and every theorem that a proven or refuted
# claim of the manifest names must be among them; code generation (rust, wesl, vectors,
# manifest); the member `guarantees` of the manifest (the value and the derivative each name
# existing claims of the stated status, and share none); the static cost of the emitted
# functions against the committed cost.json (scripts/cost-check.py); rustc on the emitted Rust
# and naga on the emitted WESL (through the shared checker); the requirement checker (the
# proven claims met; a bound on the tangent's binary32 error, which is not proven, unmet); the
# emitted Rust against the vectors (vectors_cpu.rs, at least 4000 input pairs; bit equality up
# to NaN, scripts/f32_results.rs, with the counts of NaN words and of those with different
# bits); a control of that equality (a NaN of other bits matches; a NaN word changed to +0, and
# a +0 word changed to a NaN, each mismatch); and six mutated copies of the emitted Rust,
# each of which must make vectors_cpu.rs fail.
# Last, tested claims: the manifest must state what these checks observe (tool versions,
# counts; out/tested-claims.json), by scripts/tested-claims.py verify with the rules in
# tested-claims.txt; a copy with a wrong count must fail that verification.
#
# No GPU run is made.
#
# Usage: bash experiments/forward-dual/check.sh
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
$lean_mem "$rss_core_kib" --vm-kib "$vm_kib" -- lake build ForwardDual.Defs generate

step "lake build (checks the proofs and the negative controls), every process under $((rss_mathlib_kib / 1048576)) GiB of resident memory"
$lean_mem "$rss_mathlib_kib" --vm-kib "$vm_kib" -- lake build

step "the definitions and the generator import no mathlib"
if grep -n "^import Mathlib" ForwardDual/Defs.lean Main.lean; then
  echo "ForwardDual/Defs.lean and Main.lean must not import mathlib" >&2
  exit 1
fi

step "no native_decide, sorry or axiom in the sources"
if grep -rnw -e "native_decide" -e "sorry" -e "axiom" ForwardDual ForwardDual.lean Main.lean; then
  echo "native_decide, sorry and axiom are not allowed" >&2
  exit 1
fi

step "axioms of the theorems"
axioms=$($lean_mem "$rss_mathlib_kib" --vm-kib "$vm_kib" -- lake env lean Axioms.lean)
echo "$axioms"
# No proof here may trust the compiler (Lean.ofReduceBool).
python3 -I ../../scripts/check-axioms.py check --count 25 <<<"$axioms"

step "code generation (rust, wesl, vectors, manifest)"
lake exe generate rust > out/forward_dual.rs
lake exe generate wesl > out/forward_dual.wesl
lake exe generate vectors > out/vectors.txt
lake exe generate manifest > out/manifest.json
for f in out/forward_dual.rs out/forward_dual.wesl out/vectors.txt out/manifest.json; do
  [ -s "$f" ] || { echo "generated file is empty: $f" >&2; exit 1; }
done

step "every theorem named by a proven or refuted claim is listed in Axioms.lean"
# The generator does not import the proofs (it would compile mathlib), so the names in the
# manifest are checked here.
python3 - out/manifest.json Axioms.lean <<'PY'
import json, re, sys
manifest, axioms = sys.argv[1:]
listed = set(re.findall(r"^#print axioms (\S+)$", open(axioms).read(), re.M))
missing, named = [], 0
for c in json.load(open(manifest))["claims"]:
    if c["status"] not in ("proven", "refuted"):
        continue
    names = re.findall(r"(ForwardDual\.[A-Za-z0-9_.]+?)(?=[,; )]|$)", c["evidence"])
    if not names:
        sys.exit(f"claim {c['claim']} ({c['status']}) names no theorem")
    for name in names:
        named += 1
        if name not in listed:
            missing.append(name)
if missing or named == 0:
    sys.exit(f"theorems named by claims but not in Axioms.lean: {missing} (named: {named})")
print(f"theorems named by proven and refuted claims, all in Axioms.lean: {named}")
PY

step "manifest: the guarantees of the value and of the derivative are recorded separately"
# check_guarantees MANIFEST: the member `guarantees` has exactly the keys value and derivative;
# each has the keys proven, refuted and unknown, each a nonempty list of ids of claims of that
# status; and no claim is listed under both.
check_guarantees() {
  python3 - "$1" <<'PY'
import json, sys
m = json.load(open(sys.argv[1]))
status = {c["claim"]: c["status"] for c in m["claims"]}
g = m["guarantees"]
if sorted(g) != ["derivative", "value"]:
    sys.exit(f"guarantees: expected the keys value and derivative, got {sorted(g)}")
seen = {}
for part, by_status in g.items():
    if sorted(by_status) != ["proven", "refuted", "unknown"]:
        sys.exit(f"guarantees.{part}: expected the keys proven, refuted and unknown")
    for want, ids in by_status.items():
        if not ids:
            sys.exit(f"guarantees.{part}.{want} is empty")
        for i in ids:
            if status.get(i) != want:
                sys.exit(f"guarantees.{part}.{want}: claim {i} has status {status.get(i)}")
            if i in seen:
                sys.exit(f"claim {i} is listed for both {seen[i]} and {part}")
            seen[i] = part
print(f"guarantees: {len(seen)} claims, value and derivative separate")
PY
}
check_guarantees out/manifest.json
# Teeth: the derivative's proven guarantee replaced by the value's must be rejected.
python3 - out/manifest.json out/manifest-teeth.json <<'PY'
import json, sys
m = json.load(open(sys.argv[1]))
m["guarantees"]["derivative"]["proven"] = m["guarantees"]["value"]["proven"]
json.dump(m, open(sys.argv[2], "w"))
PY
if check_guarantees out/manifest-teeth.json > /dev/null 2>&1; then
  echo "a manifest that gives the value's guarantee as the derivative's passed" >&2
  exit 1
fi
echo "a manifest that gives the value's guarantee as the derivative's is rejected"

step "static cost: the committed cost.json equals the generator's (scripts/cost-check.py)"
lake exe generate cost > out/cost.json
python3 ../../scripts/cost-check.py cost.json out/cost.json out/manifest.json

step "rustc compiles the emitted Rust (printed from the Rust AST; shared checker, full library build)"
bash "$checker" rust out out/forward_dual.rs
python3 "$tc" set "$rec" rustc "$(rustc --version | cut -d' ' -f2)"
python3 "$tc" set "$rec" host "$(uname -m) $(uname -s)"

step "naga validates the emitted WESL as WGSL (printed from the WGSL AST; shared checker)"
bash "$checker" wgsl out/forward_dual.wesl
python3 "$tc" set "$rec" naga-cli "$(naga --version)"

step "generate check: the proven claims are met; a bound on the tangent's binary32 error, which is not proven, is not"
lake exe generate check value_exact=proven,derivative_exact=proven,kink_no_derivative=proven,pole_excluded=proven,programs_are_dual_evaluation=proven,rust_lowering_exact=proven,wgsl_lowering_exact=proven
set +e
lake exe generate check derivative_exact=proven,tangent_binary32_error=proven > out/check_unmet.log 2>&1
rc=$?
set -e
cat out/check_unmet.log
if [ "$rc" -ne 1 ] || ! grep -qF 'tangent_binary32_error: required proven, actual unknown' out/check_unmet.log \
  || [ "$(grep -c '^  [a-z_0-9]*: required' out/check_unmet.log || true)" -ne 1 ]; then
  echo "generate check did not report exactly tangent_binary32_error as unmet with exit code 1 (exit code $rc)" >&2
  exit 1
fi
echo "generate check: tangent_binary32_error unmet (exit code 1), as expected"

step "the emitted Rust against the vectors"
rustc --edition=2021 -Dwarnings -O vectors_cpu.rs --extern forward_dual=out/libforward_dual.rlib -o out/vectors_cpu
./out/vectors_cpu out/vectors.txt | tee out/vectors_cpu.log
python3 "$tc" grab "$rec" vectors.inputs out/vectors_cpu.log '^vectors: ([0-9]+) inputs'
python3 "$tc" grab "$rec" vectors.mismatches out/vectors_cpu.log ' ([0-9]+) mismatches$'
# At least 4000 input pairs: the edge values and the pseudo-random pairs must both be present.
n_inputs=$(sed -n 's/^vectors: \([0-9]*\) inputs.*/\1/p' out/vectors_cpu.log)
if [ -z "$n_inputs" ] || [ "$n_inputs" -lt 4000 ]; then
  echo "expected at least 4000 input pairs, got ${n_inputs:-none}" >&2
  exit 1
fi
python3 "$tc" grab "$rec" vectors.words out/vectors_cpu.log '^reference vector words: ([0-9]+) results compared, '
python3 "$tc" grab "$rec" vectors.nan out/vectors_cpu.log '^reference vector words: [0-9]+ results compared, ([0-9]+) both NaN'
python3 "$tc" grab "$rec" vectors.nan_differ out/vectors_cpu.log '^reference vector words: .* both NaN \(([0-9]+) of them with different bits\), 0 mismatched$'

step "the equality of scripts/f32_results.rs: a NaN for a NaN passes, a NaN against a value fails both ways"
# The comparison identifies NaNs and nothing else. Three copies of the vectors, each with one
# word of the model changed: a NaN to another NaN (sign and payload changed), which must still
# match, with as many NaN words as before; a NaN to +0, and a +0 to a NaN, which must each give
# exactly one mismatched word and make vectors_cpu fail. A lowering that turned a NaN into a
# value or a value into a NaN would give the same pairs with the operands exchanged, and the
# equality is symmetric.
nan_field=$(awk '{ for (i = 4; i <= 7; i++) if ($i == 2143289344) { print NR, i; exit } }' out/vectors.txt)
zero_field=$(awk '{ for (i = 4; i <= 7; i++) if ($i == "0") { print NR, i; exit } }' out/vectors.txt)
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

step "negative control: six mutated copies of the emitted Rust each fail vectors_cpu.rs"
# mutate NAME FROM TO: a copy of the emitted Rust with the fixed text FROM, which must occur
# exactly once, replaced by TO, which must compile and make vectors_cpu exit with 1 with
# mismatches.
mutants=0
mutate() {
  local name="$1" dir="out/mutants/$1" code
  mkdir -p "$dir"
  python3 - "$2" "$3" out/forward_dual.rs "$dir/forward_dual.rs" <<'PY'
import sys
old, new, src, dst = sys.argv[1:]
text = open(src).read()
if text.count(old) != 1:
    sys.exit(f"the text to mutate occurs {text.count(old)} times: {old}")
open(dst, "w").write(text.replace(old, new))
PY
  rustc --edition=2021 --crate-type lib -Dwarnings --crate-name forward_dual "$dir/forward_dual.rs" -o "$dir/libforward_dual.rlib"
  rustc --edition=2021 -Dwarnings -O vectors_cpu.rs --extern forward_dual="$dir/libforward_dual.rlib" -o "$dir/vectors_cpu"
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
  echo "mutant $name: $(grep -m1 '^vectors:' "$dir/log")"
}
# The product rule of (x * x) * x with the wrong sign: (x * x)' * x - (x * x) * x'.
mutate product-sign '* (x)) + (((x) * (x)) * (dx)))' '* (x)) - (((x) * (x)) * (dx)))'
# The product rule of x * x with a term dropped: x' * x alone.
mutate product-term-dropped '((((((dx) * (x)) + ((x) * (dx))) * (x))' '(((((dx) * (x)) * (x))'
# The quotient rule with the wrong sign: a' * b + a * b'.
mutate quotient-sign '(((dx) * (((x) * (x)) - (1.))) - ((x) *' '(((dx) * (((x) * (x)) - (1.))) + ((x) *'
# The quotient rule with the denominator not squared.
mutate quotient-denominator '/ ((((x) * (x)) - (1.)) * (((x) * (x)) - (1.)))' '/ (((x) * (x)) - (1.))'
# The tangent of the constant factor 2 taken as 1 instead of 0.
mutate constant-tangent '((0.) * (x)) + ((2.) * (dx))' '((1.) * (x)) + ((2.) * (dx))'
# A constant of the value function changed.
mutate value-constant '- ((2.) * (x))) + (1.)' '- ((3.) * (x))) + (1.)'
python3 "$tc" set "$rec" mutants.count "$mutants"

step "tested claims: the manifest states what the checks above observed"
python3 "$tc" verify "$rec" tested-claims.txt out/manifest.json
# Teeth: the manifest with a wrong count of the input pairs must fail.
n=$(sed -n 's/^vectors: \([0-9]*\) inputs.*/\1/p' out/vectors_cpu.log)
python3 "$tc" teeth "$rec" tested-claims.txt out/manifest.json cpu_matches_vectors \
  "on the $n input pairs" "on the $((n + 1)) input pairs"

current=""
echo "All forward-dual checks passed."
