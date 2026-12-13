#!/usr/bin/env bash
# Run the checks of the binary-format experiment.
# Exit code 0 means every check passed. On the first failure, print which check failed
# and exit with a nonzero code.
#
# Steps: evident-std and the shared evidentc library each on its own; the proofs (Lean core and
# evidentc, no mathlib), every Lean process under a bound of 3 GiB of resident memory; the
# model modules import neither evidentc nor mathlib; rustc rejects f16; no native_decide in the sources; axioms
# of the theorems (none may trust Lean.ofReduceBool), and every theorem that a proven claim of
# the manifest names must be among them; the vectors and the manifest; Rust's f64 and f32 and
# the binary16 reference against the vectors (vectors_cpu.rs; bit equality up to NaN, the equality
# of scripts/f32_results.rs at each width, with the counts of NaN results and of those with other
# bits than the model's NaN); the equality's own control: a NaN for another NaN passes, a NaN
# against a value fails both ways; two negative controls of that comparison: the vectors of each
# deliberately wrong model must fail it, and each mutated copy of vectors_cpu.rs must fail on the
# vectors. The negative controls of the model are theorems
# (BinaryFormat/Examples.lean), checked by the build. Last, tested claims: the manifest must
# state what these checks observe (tool versions, counts; out/tested-claims.json), by
# scripts/tested-claims.py verify with the rules in tested-claims.txt; a copy with a wrong count
# must fail that verification.
#
# Usage: bash experiments/binary-format/check.sh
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

for tool in lake python3 rustc; do
  command -v "$tool" >/dev/null || { echo "FAIL: required tool not found: $tool" >&2; exit 127; }
done

# What the checks observe, for the tested claims of the manifest (scripts/tested-claims.py).
tc=../../scripts/tested-claims.py
rec=out/tested-claims.json
mkdir -p out
rm -f "$rec"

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
step "lake build (checks the proofs), every process under $((rss_kib / 1048576)) GiB of resident memory"
$lean_mem "$rss_kib" --vm-kib "$vm_kib" -- lake build

step "the model modules import Lean core and each other only"
# The five model modules import nothing outside this package. BinaryFormat/Agree.lean and
# BinaryFormat/Examples.lean, which compare with Evidentc.Binary32, and Main.lean, which prints
# the claims with Evidentc.Claim, import evidentc.
generic="Format Round Encoding Ops Laws"
for m in $generic; do
  [ -f "BinaryFormat/$m.lean" ] || { echo "missing module: BinaryFormat/$m.lean" >&2; exit 1; }
  if grep -n '^import' "BinaryFormat/$m.lean" | grep -v '^[0-9]*:import BinaryFormat\.'; then
    echo "BinaryFormat/$m.lean imports a module outside this package" >&2
    exit 1
  fi
done
if grep -rn '^import Mathlib' BinaryFormat BinaryFormat.lean Main.lean; then
  echo "mathlib is not allowed in this package" >&2
  exit 1
fi

step "no native_decide in the sources"
if grep -rn "native_decide" BinaryFormat BinaryFormat.lean Main.lean; then
  echo "native_decide is not allowed (the kernel must decide concrete statements)" >&2
  exit 1
fi

step "axioms of the theorems"
axioms=$($lean_mem "$rss_kib" --vm-kib "$vm_kib" -- lake env lean Axioms.lean)
echo "$axioms"
# No proof here may trust the compiler (Lean.ofReduceBool).
python3 -I ../../scripts/check-axioms.py check --count 51 <<<"$axioms"

step "vectors and manifest"
lake exe generate vectors > out/vectors.txt
lake exe generate manifest > out/manifest.json
for f in out/vectors.txt out/manifest.json; do
  [ -s "$f" ] || { echo "generated file is empty: $f" >&2; exit 1; }
done
python3 "$tc" set "$rec" vectors.count "$(wc -l < out/vectors.txt | tr -d ' ')"

step "every theorem named by a proven claim is listed in Axioms.lean"
# Every BinaryFormat.<name> in the evidence of a proven claim, other than a definition marked
# "(definition)" or "(definitions)", must have an axiom report.
python3 - out/manifest.json Axioms.lean <<'PY'
import json, re, sys
manifest, axioms = sys.argv[1:]
listed = set(re.findall(r"^#print axioms (\S+)$", open(axioms).read(), re.M))
missing, named = [], 0
for c in json.load(open(manifest))["claims"]:
    if c["status"] != "proven":
        continue
    for part in c["evidence"].split(";"):
        if "(definition" in part:
            continue
        for name in re.findall(r"(BinaryFormat\.[A-Za-z0-9_.]+?)(?=[,; )]|$)", part):
            named += 1
            if name not in listed:
                missing.append(name)
if missing or named == 0:
    sys.exit(f"theorems named by proven claims but not in Axioms.lean: {missing} (named: {named})")
print(f"theorems named by proven claims, all in Axioms.lean: {named}")
PY

step "rustc rejects the type f16 as unstable (why the binary16 reference is written on bits)"
printf 'fn main() {\n    let x: f16 = 1.0;\n    let _ = x;\n}\n' > out/f16.rs
if rustc --edition=2021 out/f16.rs -o out/f16 2> out/f16.log; then
  echo "rustc compiles the type f16: the claim binary16_reference says it does not" >&2
  exit 1
fi
grep -q 'E0658' out/f16.log || { cat out/f16.log >&2; echo "expected error E0658" >&2; exit 1; }

step "Rust's f64 and f32 and the binary16 reference against the vectors"
rustc --edition=2021 -Dwarnings -O vectors_cpu.rs -o out/vectors_cpu
python3 "$tc" set "$rec" rustc "$(rustc --version | cut -d' ' -f2)"
python3 "$tc" set "$rec" host "$(uname -m) $(uname -s)"
./out/vectors_cpu out/vectors.txt | tee out/vectors_cpu.log
python3 "$tc" grab "$rec" vectors_cpu.rs.lines out/vectors_cpu.log '^vectors: ([0-9]+) lines, [0-9]+ functions, [0-9]+ mismatched$'
python3 "$tc" grab "$rec" vectors_cpu.rs.mismatched out/vectors_cpu.log '^vectors: [0-9]+ lines, [0-9]+ functions, ([0-9]+) mismatched$'
python3 "$tc" grab "$rec" vectors_cpu.rs.nan out/vectors_cpu.log '^NaN results: ([0-9]+) both NaN \([0-9]+ of them with different bits\)$'
python3 "$tc" grab-all "$rec" vectors_cpu.rs.agree. out/vectors_cpu.log \
  '^(?P<key>binary16 results|binary32 results|binary64 results): (?P<compared>[0-9]+) results compared, (?P<nan>[0-9]+) both NaN \((?P<nan_differ>[0-9]+) of them with different bits\), (?P<mismatched>[0-9]+) mismatched$'

step "the equality of scripts/f32_results.rs: a NaN for a NaN passes, a NaN against a value fails both ways"
# nan_control NAME WIDTH LINE VALUE CODE WANT: the vectors with line LINE's result set to VALUE
# must make vectors_cpu exit with CODE, and its line for the results of width WIDTH must match the
# extended regular expression WANT.
nan_control() {
  local name="$1" width="$2" line="$3" value="$4" want_rc="$5" want="$6" rc
  awk -v l="$line" -v v="$value" 'NR == l { $4 = v } { print }' out/vectors.txt > "out/vectors_$name.txt"
  set +e
  ./out/vectors_cpu "out/vectors_$name.txt" > "out/vectors_cpu_$name.log" 2>&1
  rc=$?
  set -e
  grep "^binary$width results: " "out/vectors_cpu_$name.log"
  if [ "$rc" -ne "$want_rc" ]; then
    echo "vectors_cpu on $name: exit code $rc, expected $want_rc" >&2
    exit 1
  fi
  grep -qxE "binary$width results: $want" "out/vectors_cpu_$name.log" \
    || { echo "$name: expected 'binary$width results: $want' in out/vectors_cpu_$name.log" >&2; exit 1; }
}
# For each width, three copies of the vectors with one result changed: the model's NaN to a NaN of
# the other sign and another payload, which must still match with as many NaN results; the model's
# NaN to +0, and a +0 to the model's NaN, which must each give exactly one mismatched result and
# make vectors_cpu fail. A Rust result that turned a NaN into a value, or a value into a NaN, gives
# the same pairs with the sides exchanged, and the equality is symmetric.
for width in 16 32 64; do
  case $width in
    16) fns='f16_[a-z]+|f32_to_f16|f64_to_f16'; zero=0000; other=fe01 ;;
    32) fns='f32_[a-z]+|f16_to_f32|f64_to_f32|u64_to_f32'; zero=00000000; other=ffc00001 ;;
    64) fns='f64_[a-z]+|f16_to_f64|f32_to_f64|u64_to_f64'; zero=0000000000000000; other=fff8000000000001 ;;
  esac
  nan_line=$(grep -n -m1 -E "^($fns) [0-9a-f]+ [-0-9a-f]+ nan\$" out/vectors.txt | cut -d: -f1)
  zero_line=$(grep -n -m1 -E "^($fns) [0-9a-f]+ [-0-9a-f]+ $zero\$" out/vectors.txt | cut -d: -f1)
  [ -n "$nan_line" ] && [ -n "$zero_line" ] || { echo "no binary$width vector whose result is the model's NaN or +0" >&2; exit 1; }
  read -r n nan differ < <(sed -nE "s/^binary$width results: ([0-9]+) results compared, ([0-9]+) both NaN \(([0-9]+) of them with different bits\), 0 mismatched\$/\1 \2 \3/p" out/vectors_cpu.log)
  [ -n "${differ:-}" ] || { echo "no counts for binary$width in out/vectors_cpu.log" >&2; exit 1; }
  # Rust's bits at that line are not the new NaN, so the count of NaN results with other bits
  # grows by one if they were the model's NaN and stays otherwise.
  nan_control "other_nan$width" $width "$nan_line" $other 0 \
    "$n results compared, $nan both NaN \\(($differ|$((differ + 1))) of them with different bits\\), 0 mismatched"
  # The NaN removed from both sides had Rust's bits, which were the model's NaN or not, so the
  # count of NaN results with other bits stays or drops by one.
  nan_control "nan_to_value$width" $width "$nan_line" $zero 1 \
    "$n results compared, $((nan - 1)) both NaN \\(($differ|$((differ - 1))) of them with different bits\\), 1 mismatched"
  nan_control "value_to_nan$width" $width "$zero_line" nan 1 \
    "$n results compared, $nan both NaN \\($differ of them with different bits\\), 1 mismatched"
done

# failing LOG CODE WHAT: the run that wrote LOG must have exited with 1 and reported mismatched
# lines.
failing() {
  if [ "$2" != 1 ] || ! grep -qE '^vectors: [0-9]+ lines, [0-9]+ functions, [1-9][0-9]* mismatched$' "$1"; then
    cat "$1" >&2
    echo "$3: exit code $2, expected 1 with mismatched lines" >&2
    exit 1
  fi
  echo "$3: $(grep -m1 '^vectors:' "$1")"
}

step "negative control: the vectors of each deliberately wrong model fail vectors_cpu.rs"
model_mutants=0
mkdir -p out/model-mutants
for name in $(lake exe generate mutants); do
  lake exe generate vectors-mutant "$name" > "out/model-mutants/$name.txt"
  set +e
  ./out/vectors_cpu "out/model-mutants/$name.txt" > "out/model-mutants/$name.log" 2>&1
  code=$?
  set -e
  failing "out/model-mutants/$name.log" "$code" "wrong model $name"
  model_mutants=$((model_mutants + 1))
done
python3 "$tc" set "$rec" model_mutants.count "$model_mutants"

step "negative control: six mutated copies of vectors_cpu.rs each fail on the vectors"
# mutate NAME FROM TO: a copy of vectors_cpu.rs with the fixed text FROM replaced by TO, which
# must compile and exit with 1 on the vectors, with mismatched lines.
reference_mutants=0
mutate() {
  local name="$1" dir="out/mutants/$1" code
  mkdir -p "$dir"
  python3 - "$2" "$3" vectors_cpu.rs "$dir/vectors_cpu.rs" <<'PY'
import os, sys
old, new, src, dst = sys.argv[1:]
text = open(src).read()
if text.count(old) != 1:
    sys.exit(f"the text to mutate occurs {text.count(old)} times: {old}")
# The copy lives in out/mutants/NAME, so the shared equality is included by its absolute path.
include = '#[path = "../../scripts/f32_results.rs"]'
shared = os.path.abspath("../../scripts/f32_results.rs")
text = text.replace(include, f'#[path = "{shared}"]')
open(dst, "w").write(text.replace(old, new))
PY
  rustc --edition=2021 -Dwarnings -O "$dir/vectors_cpu.rs" -o "$dir/vectors_cpu"
  set +e
  "$dir/vectors_cpu" out/vectors.txt > "$dir/log" 2>&1
  code=$?
  set -e
  failing "$dir/log" "$code" "mutant $name"
  reference_mutants=$((reference_mutants + 1))
}
mutate ties-away "let up = rem > half || (rem == half && q & 1 == 1);" "let up = rem >= half;"
mutate truncate "let up = rem > half || (rem == half && q & 1 == 1);" "let up = rem > half && q > u64::MAX;"
mutate subnormal-threshold "let shift = if he >= -14 { 42 }" "let shift = if he >= -15 { 42 }"
mutate subnormal-as-normal "return sign * t * 2f64.powi(-24);" "return sign * (1024.0 + t) * 2f64.powi(-25);"
mutate div-through-f32 "    a / b" "    f64::from(a as f32 / b as f32)"
mutate u64-through-i64 "    w as f64" "    w as i64 as f64"
python3 "$tc" set "$rec" reference_mutants.count "$reference_mutants"

step "tested claims: the manifest states what the checks above observed"
python3 "$tc" verify "$rec" tested-claims.txt out/manifest.json
# Teeth: the manifest with a wrong count of the lines that vectors_cpu.rs matched must fail.
n=$(sed -n 's/^vectors: \([0-9]*\) lines.*/\1/p' out/vectors_cpu.log)
python3 "$tc" teeth "$rec" tested-claims.txt out/manifest.json rust_matches_vectors \
  "every one of the $n vector lines" "every one of the $((n + 1)) vector lines"

current=""
echo "All binary-format checks passed."
