#!/usr/bin/env bash
# Run the checks of the exact-sum experiment.
# Exit code 0 means every check passed. On the first failure, print which check failed
# and exit with a nonzero code.
#
# Steps: evident-std and the shared evidentc library each on its own, proofs (every Lean process
# under a bound of 3 GiB of resident memory), the negative control of two theorems (a rounding
# with ties away from zero, and a policy that gives -0 when any input is -0, are each refuted by
# evaluation in the kernel on a known input, where ExactSum.roundBits_eq and
# ExactSum.reproSum_pair hold on every input), axioms of the theorems (none may trust
# Lean.ofReduceBool), the vectors and the manifest (`generate vectors` fails unless the bounded
# accumulator rounds to the policy on every list), the vectors against a Python implementation
# and its negative control (a copy of the vectors with one result changed must fail), rustc on
# the hand-written Rust prototype and naga on the hand-written WGSL prototype, the prototype
# against the vectors, the host's f32 arithmetic (bit equality up to NaN, scripts/f32_results.rs,
# with the counts of NaN results and of those with different bits) and ordinary summation
# (vectors_cpu.rs), a control of that equality (a NaN of other bits passes; a NaN result of the
# host changed to +0, and a result that is not a NaN changed to a NaN, each fail with exactly
# one mismatch), and its negative control (three mutated copies of the prototype must each fail
# vectors_cpu.rs).
# Last, tested claims: the manifest must state what these checks observe (tool versions,
# counts; out/tested-claims.json) and the committed record of
# experiments/gpu-conformance/run-exact-sum.sh (records/exact-sum.json), by
# scripts/tested-claims.py verify with the rules in tested-claims.txt; a copy with a wrong count
# must fail that verification.
#
# Usage: bash experiments/exact-sum/check.sh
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

# The memory bound of every Lean process that builds this package: resident memory, in KiB
# (scripts/lean-mem.py, which stops the command as soon as one of its processes is over it). The
# bound of virtual memory only stops a runaway allocation between two readings of the resident
# memory.
rss_kib=3145728
vm_kib=67108864
lean_mem="python3 -I $PWD/../../scripts/lean-mem.py"
step "lake build (checks the proofs), every process under $((rss_kib / 1048576)) GiB of resident memory"
$lean_mem "$rss_kib" --vm-kib "$vm_kib" -- lake build

step "the theorems have teeth: a ties-away rounding and an any-(-0) zero policy are refuted on known inputs"
cat > out/teeth-mutants.lean <<'LEAN'
import ExactSum
open Evidentc Evidentc.Binary32 ExactSum

/-- `roundBits` with ties rounded away from zero: the test of the last significand bit dropped. -/
def roundAway (p : Nat) : Nat :=
  let s := log2 p - 23
  let m₀ := p / 2 ^ s
  let roundBit := s ≠ 0 ∧ p / 2 ^ (s - 1) % 2 = 1
  min (s * 2 ^ 23 + (if roundBit then m₀ + 1 else m₀)) infMag

/-- The policy with an exact zero sum `-0` when any input is `-0`. -/
def anyNegZero (xs : List (BitVec 32)) : BitVec 32 :=
  if decide (exactUnits xs = 0) && xs.any isNegZero && !xs.any (fun x => !isFinite x) then zero true
  else reproSum xs

-- 2^24 + 1 units is a tie between 2^24 and 2^24 + 2: to even is 2^24, away is 2^24 + 2.
example : roundAway (2 ^ 24 + 1) ≠ roundMag (2 ^ 24 + 1) 1 := by decide +kernel
-- IEEE 754 gives +0 for +0 + -0 under round-to-nearest-even.
example : anyNegZero [0x00000000, 0x80000000] ≠ Binary32.add 0x00000000 0x80000000 := by
  decide +kernel
-- The definitions of the model are not refuted there (ExactSum.roundBits_eq and
-- ExactSum.reproSum_pair hold on every input).
example : roundBits (2 ^ 24 + 1) = roundMag (2 ^ 24 + 1) 1 := roundBits_eq _
example : reproSum [0x00000000, 0x80000000] = Binary32.add 0x00000000 0x80000000 := reproSum_pair _ _
LEAN
if ! $lean_mem "$rss_kib" --vm-kib "$vm_kib" -- lake env lean out/teeth-mutants.lean > out/teeth-mutants.log 2>&1; then
  cat out/teeth-mutants.log >&2
  echo "the mutated definitions were not refuted on the known inputs" >&2
  exit 1
fi

step "axioms of the theorems"
axioms=$(lake env lean Axioms.lean)
echo "$axioms"
# Lean's three standard axioms only: no proof here may trust Lean.ofReduceBool.
python3 -I ../../scripts/check-axioms.py check --count 27 <<<"$axioms"

step "vectors and manifest"
lake exe generate vectors > out/vectors.txt
lake exe generate manifest > out/manifest.json
for f in out/vectors.txt out/manifest.json; do
  [ -s "$f" ] || { echo "generated file is empty: $f" >&2; exit 1; }
done
python3 "$tc" set "$rec" vectors.count "$(wc -l < out/vectors.txt | tr -d ' ')"
python3 "$tc" set "$rec" vectors.inputs "$(awk '{s += $1} END {print s}' out/vectors.txt)"

step "the vectors against a Python implementation of the policy"
python3 check_vectors.py out/vectors.txt | tee out/check_vectors.log
python3 "$tc" grab "$rec" check_vectors.py.count out/check_vectors.log '^Lean vectors equal to .*: ([0-9]+)$'
# Negative control: the result of the vector 2^24 + 1 (a tie, 0x4b800000) changed to the
# result of ties away from zero must fail.
sed 's/^\(2 4b800000 3f800000 = .*\) 4b800000$/\1 4b800001/' out/vectors.txt > out/vectors_tiesaway.txt
if cmp -s out/vectors.txt out/vectors_tiesaway.txt; then
  echo "negative control of check_vectors.py: the substitution did not apply" >&2
  exit 1
fi
if python3 check_vectors.py out/vectors_tiesaway.txt > out/check_vectors_tiesaway.log; then
  echo "negative control of check_vectors.py: a changed result was accepted" >&2
  exit 1
fi

step "rustc compiles the Rust prototype, naga validates the WGSL prototype (shared checker)"
bash "$checker" rust out prototype/exact_sum.rs
python3 "$tc" set "$rec" rustc "$(rustc --version | cut -d' ' -f2)"
python3 "$tc" set "$rec" host "$(uname -m) $(uname -s)"
bash "$checker" wgsl prototype/exact_sum.wesl
python3 "$tc" set "$rec" naga-cli "$(naga --version)"

step "the Rust prototype against the vectors, the host's f32 arithmetic and ordinary summation"
rustc --edition=2021 -Dwarnings -O vectors_cpu.rs --extern exact_sum=out/libexact_sum.rlib -o out/vectors_cpu
./out/vectors_cpu out/vectors.txt | tee out/vectors_cpu.log
python3 "$tc" grab "$rec" vectors_cpu.rs.count out/vectors_cpu.log '^reference vectors matched in 6 orders and partitions: ([0-9]+)$'
python3 "$tc" grab "$rec" vectors_cpu.rs.pairs out/vectors_cpu.log '^pairs equal to the host f32 sum: ([0-9]+), 0 mismatched$'
python3 "$tc" grab "$rec" vectors_cpu.rs.short out/vectors_cpu.log '^short lists equal to the host f64 sum converted to f32: ([0-9]+), 0 mismatched$'
python3 "$tc" grab-all "$rec" ordinary. out/vectors_cpu.log \
  '^ordinary sums, (?P<key>[a-z]+) lists: (?P<lists>[0-9]+) lists, (?P<differ>[0-9]+) with different ordinary sums across 4 orders, (?P<from_exact>[0-9]+) with the ordinary sum in order different from the exact sum, (?P<exact_differ>[0-9]+) with different exact sums across 4 orders$'
python3 "$tc" grab-all "$rec" vectors_cpu.rs.agree. out/vectors_cpu.log \
  '^(?P<key>pairs|short lists): (?P<compared>[0-9]+) results compared, (?P<nan>[0-9]+) both NaN \((?P<nan_differ>[0-9]+) of them with different bits\), (?P<mismatched>[0-9]+) mismatched$'

step "the equality of scripts/f32_results.rs: a NaN for a NaN passes, a NaN against a value fails both ways"
# The comparison identifies NaNs and nothing else. The pairs run three more times, each with one
# result of the host changed: a NaN to another NaN (sign and payload changed), which must pass
# with as many NaN pairs as before; a NaN to +0, and a result that is not a NaN to a NaN, which
# must each fail with exactly one mismatch. (Random bit patterns almost never sum to +0, so the
# last control changes the first result that is not a NaN, whatever it is.) A prototype that
# turned a NaN into a value or a value into a NaN would give the same pairs with the operands
# exchanged, and the equality is symmetric.
base_nan=$(sed -n 's/^pairs: [0-9]* results compared, \([0-9]*\) both NaN.*/\1/p' out/vectors_cpu.log)
nan_control() {
  local name="$1" want_rc="$2" want="$3" rc
  set +e
  ./out/vectors_cpu --pairs-control "$name" > "out/vectors_cpu_$name.log" 2>&1
  rc=$?
  set -e
  grep '^pairs: ' "out/vectors_cpu_$name.log"
  if [ "$rc" -ne "$want_rc" ]; then
    echo "vectors_cpu --pairs-control $name: exit code $rc, expected $want_rc" >&2
    exit 1
  fi
  grep -qE "^pairs: [0-9]+ results compared, $want mismatched\$" "out/vectors_cpu_$name.log" \
    || { echo "$name: expected '$want mismatched' in out/vectors_cpu_$name.log" >&2; exit 1; }
}
nan_control other_nan 0 "$base_nan both NaN \\([0-9]+ of them with different bits\\), 0"
nan_control nan_to_value 1 "$((base_nan - 1)) both NaN \\([0-9]+ of them with different bits\\), 1"
nan_control value_to_nan 1 "$base_nan both NaN \\([0-9]+ of them with different bits\\), 1"
echo "a NaN of other bits passes; a NaN result changed to +0 and a value changed to a NaN each fail"

step "negative control: three mutated Rust prototypes each fail vectors_cpu.rs"
# mutate NAME FROM TO: a copy of the prototype with the fixed text FROM replaced by TO, which
# must compile and make vectors_cpu exit with 1.
mutate() {
  local name="$1" dir="out/mutants/$1" code
  mkdir -p "$dir"
  python3 - "$2" "$3" prototype/exact_sum.rs "$dir/exact_sum.rs" <<'PY'
import sys
old, new, src, dst = sys.argv[1:]
text = open(src).read()
if text.count(old) != 1:
    sys.exit(f"the text to mutate occurs {text.count(old)} times: {old}")
open(dst, "w").write(text.replace(old, new))
PY
  rustc --edition=2021 --crate-type lib -Dwarnings --crate-name exact_sum "$dir/exact_sum.rs" -o "$dir/libexact_sum.rlib"
  rustc --edition=2021 -Dwarnings -O vectors_cpu.rs --extern exact_sum="$dir/libexact_sum.rlib" -o "$dir/vectors_cpu"
  set +e
  "$dir/vectors_cpu" out/vectors.txt > "$dir/log" 2>&1
  code=$?
  set -e
  if [ "$code" != 1 ]; then
    cat "$dir/log" >&2
    echo "mutant $name: exit code $code, expected 1" >&2
    exit 1
  fi
  echo "mutant $name: $(grep -m1 -E 'mismatch|differ' "$dir/log")"
}
mutate nocarry "other.words[k] as u64 + carry;" "other.words[k] as u64 + carry * 0;"
mutate tiesaway "round_bit && (sticky || m0 & 1 == 1)" "round_bit && (sticky || m0 & 1 == 1 || round_bit)"
mutate negzero "let neg_zero = f & SEEN_FLAG != 0 && f & NON_NEG_ZERO_FLAG == 0;" "let neg_zero = f & NON_NEG_ZERO_FLAG == 0;"

step "tested claims: the manifest states what the checks above and the record of run-exact-sum.sh observed"
python3 "$tc" verify "$rec" tested-claims.txt out/manifest.json
# Teeth: the manifest with a wrong count of the vectors that vectors_cpu.rs matched must fail.
n=$(sed -n 's/^reference vectors matched in 6 orders and partitions: //p' out/vectors_cpu.log)
python3 "$tc" teeth "$rec" tested-claims.txt out/manifest.json prototype_matches_reference \
  "the vectors on the $n input lists" "the vectors on the $((n + 1)) input lists"

current=""
echo "All exact-sum checks passed."
