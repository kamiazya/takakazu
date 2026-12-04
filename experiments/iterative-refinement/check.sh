#!/usr/bin/env bash
# Run the checks of the iterative-refinement experiment.
# Exit code 0 means every check passed. On the first failure, print which check failed
# and exit with a nonzero code.
#
# Steps: evident-std and the shared evidentc library each on its own; the mathlib build cache;
# the definitions (IterativeRefinement.Defs, Lean core and evidentc only) and the generator
# executable, every Lean process under a bound of 4 GiB of virtual memory; the proofs
# (IterativeRefinement.Proof.*, with mathlib and experiments/binary32-real), every Lean process
# under 8 GiB of virtual memory (as experiments/runtime-interval); no native_decide; axioms of
# the theorems (none may trust Lean.ofReduceBool), and every theorem that a proven claim of the
# manifest names must be among them; the vectors and the manifest; rustc on the hand-written
# Rust prototype (through the shared checker); the prototype against the vectors, its accepted
# results against the exact solution on pseudo-random systems, and the measured cost
# (vectors_cpu.rs), which must equal the committed cost.json (a copy with one count changed must
# not); its negative control (nine mutated copies of the prototype must each fail
# vectors_cpu.rs). The negative controls of the model are theorems
# (IterativeRefinement/Proof/Controls.lean), checked by the build. Last, tested claims: the
# manifest must state what these checks observe (tool versions, counts;
# out/tested-claims.json), by scripts/tested-claims.py verify with the rules in
# tested-claims.txt; a copy with a wrong count must fail that verification.
#
# Usage: bash experiments/iterative-refinement/check.sh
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
# reserves address space, which counts against the bounds of ulimit -v below. Two arenas keep
# the reservation within the bounds without limiting the threads.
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

for tool in lake python3 rustc; do
  command -v "$tool" >/dev/null || { echo "FAIL: required tool not found: $tool" >&2; exit 127; }
done

checker=../../scripts/check-generated.sh
# What the checks observe, for the tested claims of the manifest (scripts/tested-claims.py).
tc=../../scripts/tested-claims.py
rec=out/tested-claims.json
mkdir -p out
rm -f "$rec"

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

# The memory bounds of every Lean process (ulimit -v, in KiB).
mem_core_kib=4194304
mem_mathlib_kib=8388608
step "the definitions and the generator (no mathlib), every process under $((mem_core_kib / 1048576)) GiB of virtual memory"
(ulimit -v "$mem_core_kib" && lake build IterativeRefinement.Defs generate)

step "lake build (checks the proofs), every process under $((mem_mathlib_kib / 1048576)) GiB of virtual memory"
(ulimit -v "$mem_mathlib_kib" && lake build)

step "no native_decide in the sources"
if grep -rn "native_decide" IterativeRefinement IterativeRefinement.lean Main.lean; then
  echo "native_decide is not allowed (the kernel must decide concrete statements)" >&2
  exit 1
fi

step "axioms of the theorems"
axioms=$(ulimit -v "$mem_mathlib_kib" && lake env lean Axioms.lean)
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
if [ "$reports" -ne 24 ]; then
  echo "expected axiom reports for 24 theorems, got $reports" >&2
  exit 1
fi

step "vectors and manifest"
lake exe generate vectors > out/vectors.txt
lake exe generate manifest > out/manifest.json
for f in out/vectors.txt out/manifest.json; do
  [ -s "$f" ] || { echo "generated file is empty: $f" >&2; exit 1; }
done
python3 "$tc" set "$rec" vectors.solves "$(grep -c '^solve ' out/vectors.txt)"

step "every theorem named by a proven claim is listed in Axioms.lean"
# The generator does not import the proofs (it would compile mathlib), so the names in the
# manifest are checked here: every IterativeRefinement.<name> in the evidence of a proven claim,
# other than a definition marked "(definition)", must have an axiom report.
python3 - out/manifest.json Axioms.lean <<'PY'
import json, re, sys
manifest, axioms = sys.argv[1:]
listed = set(re.findall(r"^#print axioms (\S+)$", open(axioms).read(), re.M))
missing, named = [], 0
for c in json.load(open(manifest))["claims"]:
    if c["status"] != "proven":
        continue
    for name in re.findall(r"(IterativeRefinement\.[A-Za-z0-9_.]+?)(?=[,; )]|$)( \(definition\))?", c["evidence"]):
        if name[1]:
            continue
        named += 1
        if name[0] not in listed:
            missing.append(name[0])
if missing or named == 0:
    sys.exit(f"theorems named by proven claims but not in Axioms.lean: {missing} (named: {named})")
print(f"theorems named by proven claims, all in Axioms.lean: {named}")
PY

step "rustc compiles the Rust prototype (shared checker)"
bash "$checker" rust out prototype/iterative_refinement.rs
python3 "$tc" set "$rec" rustc "$(rustc --version | cut -d' ' -f2)"
python3 "$tc" set "$rec" host "$(uname -m) $(uname -s)"

step "the Rust prototype against the vectors, its accepted results against the exact solution, and the measured cost"
rustc --edition=2021 -Dwarnings -O vectors_cpu.rs --extern iterative_refinement=out/libiterative_refinement.rlib -o out/vectors_cpu
./out/vectors_cpu out/vectors.txt out/cost.json | tee out/vectors_cpu.log
python3 "$tc" grab "$rec" vectors_cpu.rs.systems out/vectors_cpu.log '^vectors: ([0-9]+) systems, [0-9]+ mismatched$'
python3 "$tc" grab "$rec" vectors_cpu.rs.mismatched out/vectors_cpu.log '^vectors: [0-9]+ systems, ([0-9]+) mismatched$'
python3 "$tc" grab "$rec" random.systems out/vectors_cpu.log '^random: ([0-9]+) systems, [0-9]+ accepted, [0-9]+ accepted beyond tol$'
python3 "$tc" grab "$rec" random.accepted out/vectors_cpu.log '^random: [0-9]+ systems, ([0-9]+) accepted, [0-9]+ accepted beyond tol$'
python3 "$tc" grab "$rec" random.beyond out/vectors_cpu.log '^random: [0-9]+ systems, [0-9]+ accepted, ([0-9]+) accepted beyond tol$'
python3 "$tc" grab-all "$rec" cost. out/vectors_cpu.log '^cost (?P<key>[a-z0-9_]+): (?P<text>[0-9]+ systems; budget 8: [0-9]+ accepted, [0-9]+ budget exhausted, [0-9]+ not converging, [0-9]+ factorization failed, [0-9]+ invalid; budget 1: [0-9]+ accepted, [0-9]+ budget exhausted, [0-9]+ not converging)$'
python3 "$tc" grab-all "$rec" work. out/vectors_cpu.log '^work (?P<key>[a-z0-9_]+): (?P<text>budget 8: [0-9]+ inner solves, [0-9]+ exact residuals, [0-9]+ limb products; budget 1: [0-9]+ inner solves, [0-9]+ exact residuals, [0-9]+ limb products; always exact: [0-9]+ exact solves, [0-9]+ limb products)$'

step "the measured cost equals the committed cost.json"
# same COMMITTED MEASURED: exit code 1 unless the two files have the same text.
same_cost() {
  python3 - "$1" "$2" <<'PY'
import difflib, sys
a, b = (open(p).read() for p in sys.argv[1:])
if a != b:
    sys.stdout.writelines(difflib.unified_diff(a.splitlines(True), b.splitlines(True), "committed", "measured"))
    sys.exit(1)
PY
}
same_cost cost.json out/cost.json
# Teeth: the committed cost with its first count of accepted systems increased by one must differ.
python3 - cost.json out/cost-teeth.json <<'PY'
import re, sys
text = open(sys.argv[1]).read()
new, n = re.subn(r'"accepted": ([0-9]+)', lambda m: f'"accepted": {int(m.group(1)) + 1}', text, count=1)
if n != 1:
    sys.exit("no accepted count to change")
open(sys.argv[2], "w").write(new)
PY
if same_cost out/cost-teeth.json out/cost.json > /dev/null; then
  echo "a cost.json with a changed count passed the comparison" >&2
  exit 1
fi
echo "a cost.json with a changed count is rejected"

step "negative control: nine mutated Rust prototypes each fail vectors_cpu.rs"
# mutate NAME FROM TO: a copy of the prototype with the fixed text FROM replaced by TO, which
# must compile and make vectors_cpu exit with 1.
mutants=0
mutate() {
  local name="$1" dir="out/mutants/$1" code
  mkdir -p "$dir"
  python3 - "$2" "$3" prototype/iterative_refinement.rs "$dir/iterative_refinement.rs" <<'PY'
import sys
old, new, src, dst = sys.argv[1:]
text = open(src).read()
if text.count(old) != 1:
    sys.exit(f"the text to mutate occurs {text.count(old)} times: {old}")
open(dst, "w").write(text.replace(old, new))
PY
  rustc --edition=2021 --crate-type lib -Dwarnings --crate-name iterative_refinement "$dir/iterative_refinement.rs" -o "$dir/libiterative_refinement.rlib"
  rustc --edition=2021 -Dwarnings -O vectors_cpu.rs --extern iterative_refinement="$dir/libiterative_refinement.rlib" -o "$dir/vectors_cpu"
  set +e
  "$dir/vectors_cpu" out/vectors.txt "$dir/cost.json" > "$dir/log" 2>&1
  code=$?
  set -e
  if [ "$code" != 1 ]; then
    cat "$dir/log" >&2
    echo "mutant $name: exit code $code, expected 1" >&2
    exit 1
  fi
  mutants=$((mutants + 1))
  echo "mutant $name: $(grep -m1 -E 'mismatch' "$dir/log")"
}
mutate no-conditioning "max_abs(r).mul(&e.inv_norm, ops)" "max_abs(r).mul(&Int::of_f32(1.0, 0), ops)"
mutate residual-truncated "let m = if half && (rest || m0 % 2 == 1) { m0 + 1 } else { m0 };" "let m = if half && rest && false { m0 + 1 } else { m0 };"
mutate no-pivoting "let swap = s.a11.abs() < s.a21.abs();" "let swap = s.a11.abs() < s.a21.abs() && false;"
mutate stagnation-strict "if p.cmp_abs(&n) != Ordering::Greater {" "if p.cmp_abs(&n) == Ordering::Less {"
mutate exhausted-as-accepted "return done(Outcome::BudgetExhausted, x1, x2, k);" "return done(Outcome::Accepted, x1, x2, k);"
mutate zero-pivot-accepted "u22.is_finite() && u22 != 0.0" "u22.is_finite()"
mutate carry-dropped "carry = t >> 64;" "carry = t >> 65;"
mutate borrow-dropped "borrow = (b1 | b2) as u64;" "borrow = (b1 & b2) as u64;"
# The residual evaluated in binary64 (each value read exactly, the products exact, the sum and
# the difference rounded) and read back as an integer, instead of computed exactly.
residual_exact=$(cat <<'RS'
        let r1 = self.b[0].sub(&self.a[0].mul(&x1, ops).add(&self.a[1].mul(&x2, ops), ops), ops);
        let r2 = self.b[1].sub(&self.a[2].mul(&x1, ops).add(&self.a[3].mul(&x2, ops), ops), ops);
RS
)
residual_f64=$(cat <<'RS'
        let f = |v: &Int, s: i32| -> f64 {
            let m: f64 = v.mag.iter().enumerate().map(|(i, &l)| l as f64 * 2f64.powi(64 * i as i32)).sum();
            (if v.neg { -m } else { m }) * 2f64.powi(s)
        };
        let g = |y: f64| -> Int {
            let y = y * 2f64.powi(298);
            let b = y.to_bits();
            let e = ((b >> 52) & 0x7FF) as i32;
            let m = (b & ((1u64 << 52) - 1)) | if e == 0 { 0 } else { 1u64 << 52 };
            let k = e.max(1) - 1075;
            let mut mag = [0u64; W];
            if k >= 0 {
                let (q, o) = ((k / 64) as usize, (k % 64) as u32);
                mag[q] = m << o;
                if o > 0 {
                    mag[q + 1] = m >> (64 - o);
                }
            } else if k > -64 {
                mag[0] = m >> (-k) as u32;
            }
            Int { neg: y < 0.0, mag }
        };
        let (fx1, fx2) = (f(&x1, -149), f(&x2, -149));
        let r1 = g(f(&self.b[0], -298) - (f(&self.a[0], -149) * fx1 + f(&self.a[1], -149) * fx2));
        let r2 = g(f(&self.b[1], -298) - (f(&self.a[2], -149) * fx1 + f(&self.a[3], -149) * fx2));
RS
)
mutate residual-f64 "$residual_exact" "$residual_f64"
python3 "$tc" set "$rec" mutants.count "$mutants"

step "tested claims: the manifest states what the checks above observed"
python3 "$tc" verify "$rec" tested-claims.txt out/manifest.json
# Teeth: the manifest with a wrong count of the systems that vectors_cpu.rs matched must fail.
n=$(sed -n 's/^vectors: \([0-9]*\) systems.*/\1/p' out/vectors_cpu.log)
python3 "$tc" teeth "$rec" tested-claims.txt out/manifest.json prototype_matches_reference \
  "the vectors on the $n systems" "the vectors on the $((n + 1)) systems"

current=""
echo "All iterative-refinement checks passed."
