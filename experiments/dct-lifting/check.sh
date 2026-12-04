#!/usr/bin/env bash
# Run the checks of the dct-lifting experiment.
# Exit code 0 means every check passed. On the first failure, print which check failed
# and exit with a nonzero code.
#
# Steps: evident-std and the shared evidentc library each on its own; the mathlib build cache;
# the modules without mathlib (the lifting transforms, the kernel, the exact DCT, the
# fixed-point DCT, the negative controls) and the generator executable, every Lean process under
# a bound of 4 GiB of virtual memory; the proof over ℝ (DctLifting.Proof.Real, with mathlib),
# every Lean process under 8 GiB of virtual memory; no native_decide in the sources; axioms of
# the theorems (none may trust Lean.ofReduceBool), and every theorem that a proven claim of the
# manifest names must be among them; code generation; the static cost of the emitted functions
# against the committed cost.json; rustc and naga on the emitted Rust and WESL (through the
# shared checker); the text of the emitted WESL read by a script (wesl_eval.py) against the
# vectors, and a mutated text that must mismatch; the table of the fixed-point DCT against the
# DCT matrix in floating point;
# `generate check` on a met and on an unmet requirement; the emitted Rust against the vectors
# and the measurements (vectors_cpu.rs), whose lines the README must quote; its negative control
# (eight mutated copies of the emitted Rust must each fail vectors_cpu.rs). The negative
# controls of the models are theorems (DctLifting/Controls.lean, DctLifting/Dct.lean), checked
# by the build. Last, tested claims: the manifest must state what these checks observe (tool
# versions, counts, measured values; out/tested-claims.json), by scripts/tested-claims.py verify
# with the rules in tested-claims.txt; a copy with a wrong count must fail that verification.
#
# Usage: bash experiments/dct-lifting/check.sh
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

for tool in lake python3 rustc naga; do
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
step "the modules without mathlib and the generator, every process under $((mem_core_kib / 1048576)) GiB of virtual memory"
(ulimit -v "$mem_core_kib" && lake build DctLifting.Kernel DctLifting.Controls DctLifting.Filters \
  DctLifting.Dct DctLifting.FixedDct generate)

step "the modules without mathlib import no mathlib module"
if grep -ln "^import Mathlib" DctLifting/*.lean Main.lean; then
  echo "a module outside DctLifting/Proof imports mathlib" >&2
  exit 1
fi

step "lake build (checks the proof over the reals), every process under $((mem_mathlib_kib / 1048576)) GiB of virtual memory"
(ulimit -v "$mem_mathlib_kib" && lake build)

step "no native_decide in the sources"
if grep -rn "native_decide" DctLifting DctLifting.lean Main.lean; then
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
if [ "$reports" -ne 72 ]; then
  echo "expected axiom reports for 72 theorems, got $reports" >&2
  exit 1
fi

step "code generation (rust, wesl, vectors, manifest)"
lake exe generate rust > out/dct_lifting.rs
lake exe generate wesl > out/dct_lifting.wesl
lake exe generate vectors > out/vectors.txt
lake exe generate manifest > out/manifest.json
for f in out/dct_lifting.rs out/dct_lifting.wesl out/vectors.txt out/manifest.json; do
  [ -s "$f" ] || { echo "generated file is empty: $f" >&2; exit 1; }
done

step "every theorem named by a proven claim is listed in Axioms.lean"
# The generator does not import the proof over the reals (it would compile mathlib), so the
# names in the manifest are checked here: every DctLifting.<name> or Evidentc.<name> in the
# evidence of a proven claim must have an axiom report.
python3 - out/manifest.json Axioms.lean <<'PY'
import json, re, sys
manifest, axioms = sys.argv[1:]
listed = set(re.findall(r"^#print axioms (\S+)$", open(axioms).read(), re.M))
missing, named = [], 0
for c in json.load(open(manifest))["claims"]:
    if c["status"] != "proven":
        continue
    for name in re.findall(r"((?:DctLifting|Evidentc)\.[A-Za-z0-9_.?]+?)(?=[,; )]|$)", c["evidence"]):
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
bash "$checker" rust out out/dct_lifting.rs
python3 "$tc" set "$rec" rustc "$(rustc --version | cut -d' ' -f2)"
python3 "$tc" set "$rec" host "$(uname -m) $(uname -s)"

step "naga validates the emitted WESL as WGSL (printed from the WGSL AST; shared checker)"
bash "$checker" wgsl out/dct_lifting.wesl
python3 "$tc" set "$rec" naga-cli "$(naga --version)"

step "the text of the emitted WESL, read by a script, against the vectors"
# naga validates the module and nothing in this check executes it. This step reads the printed
# expressions on their own: every `let` and every element of the returned array is evaluated as
# written, with u32 +, ^ and >>, and compared with the words of the IR programs.
python3 wesl_eval.py out/dct_lifting.wesl out/vectors.txt | tee out/wesl_eval.log
python3 "$tc" grab "$rec" wesl.blocks out/wesl_eval.log '^wesl text: ([0-9]+) blocks, [0-9]+ mismatches$'
python3 "$tc" grab "$rec" wesl.mismatches out/wesl_eval.log '^wesl text: [0-9]+ blocks, ([0-9]+) mismatches$'
# Teeth: the text with the rounding offset of the update changed must mismatch.
sed 's/ + 2u) + 2147483648u/ + 1u) + 2147483648u/' out/dct_lifting.wesl > out/dct_lifting_teeth.wesl
if cmp -s out/dct_lifting.wesl out/dct_lifting_teeth.wesl; then
  echo "the text to mutate does not occur in the emitted WESL" >&2
  exit 1
fi
if python3 wesl_eval.py out/dct_lifting_teeth.wesl out/vectors.txt > out/wesl_eval_teeth.log; then
  echo "wesl_eval.py accepted a WESL text with another rounding offset" >&2
  exit 1
fi
grep -q '^wesl text: [0-9]* blocks, [1-9][0-9]* mismatches$' out/wesl_eval_teeth.log \
  || { cat out/wesl_eval_teeth.log >&2; echo "wesl_eval.py failed for another reason" >&2; exit 1; }
echo "a WESL text with another rounding offset is rejected"

step "the table of the fixed-point DCT holds the integers nearest to 2^13 C (floating point)"
python3 - DctLifting/FixedDct.lean vectors_cpu.rs > out/qtable.log <<'PY'
import math, re, sys

def table(text, start, end):
    """The 8 rows of 8 integers between the markers `start` and `end`."""
    body = text[text.index(start) + len(start):]
    body = body[:body.index(end)]
    rows = [[int(v) for v in re.findall(r"-?\d+", row)] for row in re.findall(r"\[([^\[\]]*)\]", body)]
    if len(rows) != 8 or any(len(r) != 8 for r in rows):
        sys.exit(f"no 8 x 8 table after {start!r}")
    return rows

lean = table(open(sys.argv[1]).read(), "def qTable : List (List Int) := [", "/-- The transpose")
rust = table(open(sys.argv[2]).read(), "const Q: [[i64; 8]; 8] = [", "];")
ok, margin = 0, 1.0
for k in range(8):
    for n in range(8):
        v = 8192 * (math.sqrt(1 / 8) if k == 0 else 0.5) * math.cos((2 * n + 1) * k * math.pi / 16)
        margin = min(margin, abs(abs(v - round(v)) - 0.5))
        ok += lean[k][n] == round(v) and rust[k][n] == round(v)
print(f"qtable: {ok} of 64 entries are the nearest integers, in both tables")
if ok != 64 or margin < 0.01:
    sys.exit(f"qtable: {ok} of 64 entries, least distance to a half-integer {margin}")
PY
cat out/qtable.log
python3 "$tc" grab "$rec" qtable.ok out/qtable.log '^qtable: ([0-9]+) of 64 entries'

step "generate check: the proven claims are met; binary32_dct_error_bound, which is not proven, is not"
lake exe generate check legall53_reconstruction=proven,word_reconstruction=proven,word_no_overflow=proven,dct_orthonormal_real=proven,fixed_dct_roundtrip=proven,negative_controls=proven,rust_lowering_exact=proven,wgsl_lowering_exact=proven
set +e
lake exe generate check dct_orthonormal_real=proven,binary32_dct_error_bound=proven > out/check_unmet.log 2>&1
rc=$?
set -e
cat out/check_unmet.log
if [ "$rc" -ne 1 ] || ! grep -qF 'binary32_dct_error_bound: required proven, actual unknown' out/check_unmet.log \
  || [ "$(grep -c '^  [a-z_0-9]*: required' out/check_unmet.log || true)" -ne 1 ]; then
  echo "generate check did not report exactly binary32_dct_error_bound as unmet with exit code 1 (exit code $rc)" >&2
  exit 1
fi
echo "generate check: binary32_dct_error_bound unmet (exit code 1), as expected"

step "the emitted Rust against the vectors, and the measurements"
rustc --edition=2021 -Dwarnings -O vectors_cpu.rs --extern dct_lifting=out/libdct_lifting.rlib -o out/vectors_cpu
./out/vectors_cpu out/vectors.txt | tee out/vectors_cpu.log
python3 "$tc" grab "$rec" tables out/vectors_cpu.log '^tables: (.*)$'
python3 "$tc" grab "$rec" vectors.blocks out/vectors_cpu.log '^vectors: ([0-9]+) blocks,'
python3 "$tc" grab "$rec" vectors.words out/vectors_cpu.log '^vectors: [0-9]+ blocks, ([0-9]+) blocks of arbitrary words,'
python3 "$tc" grab "$rec" vectors.general out/vectors_cpu.log ' ([0-9]+) signals of other lengths,'
python3 "$tc" grab "$rec" vectors.fixed out/vectors_cpu.log ' ([0-9]+) fixed-point DCT blocks,'
python3 "$tc" grab "$rec" vectors.mismatches out/vectors_cpu.log ' fixed-point DCT blocks, ([0-9]+) mismatches$'
python3 "$tc" grab "$rec" roundtrip.count out/vectors_cpu.log '^roundtrip: ([0-9]+) blocks in'
python3 "$tc" grab "$rec" roundtrip.lifting out/vectors_cpu.log '^roundtrip lifting: (.*)$'
python3 "$tc" grab "$rec" roundtrip.fixed out/vectors_cpu.log '^roundtrip fixed-point DCT: (.*)$'
python3 "$tc" grab "$rec" roundtrip.f32 out/vectors_cpu.log '^roundtrip binary32 DCT: (.*)$'
python3 "$tc" grab-all "$rec" sparse. out/vectors_cpu.log '^sparse (?P<key>[a-z]+): (?P<text>.*)$'
python3 "$tc" grab "$rec" ops out/vectors_cpu.log '^ops direct: (.*)$'

step "the README quotes the measured lines"
python3 - README.md out/vectors_cpu.log <<'PY'
import sys
readme = open(sys.argv[1]).read()
lines = [l for l in open(sys.argv[2]).read().splitlines() if l.startswith(("roundtrip", "sparse ", "ops "))]
missing = [l for l in lines if l not in readme]
if missing or len(lines) != 11:
    sys.exit(f"README.md does not quote {len(missing)} of {len(lines)} measured lines: {missing}")
print(f"README.md quotes the {len(lines)} measured lines")
PY

step "negative control: eight mutated copies of the emitted Rust each fail vectors_cpu.rs"
# mutate NAME FROM TO COUNT: a copy of the emitted Rust with the COUNT occurrences of the fixed
# text FROM replaced by TO, which must compile and make vectors_cpu exit with 1 with mismatches.
mutants=0
mutate() {
  local name="$1" dir="out/mutants/$1" code
  mkdir -p "$dir"
  python3 - "$2" "$3" "$4" out/dct_lifting.rs "$dir/dct_lifting.rs" <<'PY'
import sys
old, new, count, src, dst = sys.argv[1:]
text = open(src).read()
if text.count(old) != int(count):
    sys.exit(f"the text to mutate occurs {text.count(old)} times, expected {count}: {old}")
open(dst, "w").write(text.replace(old, new))
PY
  rustc --edition=2021 --crate-type lib -Dwarnings --crate-name dct_lifting "$dir/dct_lifting.rs" -o "$dir/libdct_lifting.rlib"
  rustc --edition=2021 -Dwarnings -O vectors_cpu.rs --extern dct_lifting="$dir/libdct_lifting.rlib" -o "$dir/vectors_cpu"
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
mutate predict-shift '>> 1u32' '>> 2u32' 8
mutate predict-bias '.wrapping_add(3221225472u32)' '.wrapping_add(3221225473u32)' 8
mutate update-shift '>> 2u32' '>> 1u32' 8
mutate update-offset '.wrapping_add(2u32).wrapping_add(2147483648u32)' '.wrapping_add(1u32).wrapping_add(2147483648u32)' 8
mutate right-extension 'x6.wrapping_add(x6)' 'x6.wrapping_add(x4)' 2
mutate left-extension 'd0.wrapping_add(d0)' 'd0.wrapping_add(d1)' 2
mutate subtraction ' ^ 4294967295u32).wrapping_add(1u32)' ' ^ 4294967295u32).wrapping_add(0u32)' 8
# The inverse alone, with another rounding offset in its first sample than the forward transform.
mutate inverse-offset 'let x0 = s0.wrapping_add((d0.wrapping_add(d0).wrapping_add(2u32)' \
  'let x0 = s0.wrapping_add((d0.wrapping_add(d0).wrapping_add(1u32)' 1
python3 "$tc" set "$rec" mutants.count "$mutants"

step "tested claims: the manifest states what the checks above observed"
python3 "$tc" verify "$rec" tested-claims.txt out/manifest.json
# Teeth: the manifest with a wrong count of the blocks must fail.
n=$(sed -n 's/^vectors: \([0-9]*\) blocks,.*/\1/p' out/vectors_cpu.log)
python3 "$tc" teeth "$rec" tested-claims.txt out/manifest.json cpu_matches_vectors \
  "on the $n blocks" "on the $((n + 1)) blocks"

current=""
echo "All dct-lifting checks passed."
