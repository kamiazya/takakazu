#!/usr/bin/env bash
# Run the fuzz of the checked lowerings of the IR.
# Exit code 0 means every check passed. On the first failure, print which check failed
# and exit with a nonzero code.
#
# Steps: the shared evidentc library on its own (its #guard tests run during the build), the
# theorems about a named rewritten Ir.Program (Evidentc.Ir.U64.mixHiRewritten) checked under a
# bound of 3 GiB of resident memory (scripts/lean-mem.py), with the negative control that
# evaluating that rewrite in the kernel exceeds it, the fuzz generator, the teeth (programs
# that the checks reject for scope, printed without the check, which rustc and naga must
# reject: an assignment to a parameter, to a loop counter and to a loaded value, and reads of
# unbound names, each in a loop of count 0), and the fuzz:
# ROUNDS rounds from a fixed seed, each with a random program of every kind (Ir.Program,
# Ir.ArrayProgram as an array and in place, Ir.F32Program, Ir.IndexedProgram,
# Ir.F32IndexedProgram); the Rust and WGSL printed for every program that the checks accept
# must compile with rustc -D warnings and validate with naga, apart from the allowances listed
# in compile.py (an unread parameter or loop counter), and every kind must have at least
# MIN_ACCEPTED accepted programs. Every accepted Ir.Program and Ir.ArrayProgram that the
# rewrites of Evidentc.Ir.Rewrite (constant folding, shared subexpressions) change, every
# accepted in-place program, Ir.IndexedProgram and Ir.F32IndexedProgram that the rewrites of
# Evidentc.Ir.IndexedRewrite change (for Ir.F32IndexedProgram, F32IndexedProgram.rewriteDivPow2:
# the folding of the indices and the division by a power of two), and every accepted
# Ir.F32Program that F32Program.rewriteDivPow2 of Evidentc.Ir.F32Rewrite changes (the division
# by a power of two, then powers as product trees and shared subexpressions), is written once
# more, rewritten, and must pass the same way; so is every accepted Ir.F32Program that
# F32Program.rewriteDivRecip of Evidentc.Ir.F32DivRecip changes (the division by a literal as a
# multiplication by its rounded reciprocal, which changes the rounding, then the same exact
# rewrites). Indexed programs come from two generators
# counted apart (statements of genIStmts, and loops over runs of loads and stores from
# genRun); at least MIN_ACCEPTED programs of each of these seven kinds (the indexed ones from
# each generator) must have been rewritten, and at least MIN_ACCEPTED Ir.F32Program and
# Ir.F32IndexedProgram each must have had a division by a power of two replaced, and at least
# MIN_ACCEPTED Ir.F32Program must have been rewritten by F32Program.rewriteDivRecip with a
# reciprocal that is not exact (the rounding changed), and at least MIN_ACCEPTED accepted
# Ir.Program and Ir.ArrayProgram together must use each of /, << by an expression and >> by
# an expression. Each round also draws, from a stream of its own, an Ir.ArrayProgram with a
# polynomial in one variable written as a sum of terms (genPoly); it is written as is, and,
# where the rewrite of Evidentc.Ir.Rewrite keeps Horner's form, rewritten too, after the
# generator has checked that the rewritten program is checked, returns the same words on six
# argument lists and is below the program as written in the static cost measure; at least
# MIN_ACCEPTED such programs must be accepted, as many rewritten in Horner's form, and as many
# in which Horner's form applies but is not kept. The run is
# deterministic: the same seed gives the same programs.
#
# With --oracle (8000 rounds, as without a flag; not run by any workflow), the generator also
# writes, for every u32 program in scope (Ir.Program, Ir.ArrayProgram as an array and in place,
# the polynomial programs, and their rewrites), the words that the IR's eval of the program as
# generated returns on boundary and random argument tuples (from a stream of its own, so the
# programs are those of the same seed), and two more steps run: `compile.py run` compiles those
# programs with a generated main, runs them and compares the words (every program in scope must
# have an outcome; at least 6000 executed programs, 60000 executed vectors and 200 executed
# programs with each of /, << and >> by an expression, -, rotl, select and a loop of count at
# least 1), and `compile.py controls`, the negative controls of the oracle (a flipped expected
# word, a panic, a deleted call, an infinite loop: each exactly one failure).
# The generator also writes, from a stream of its own, one `orc_*` program per round to
# out/fuzz/orc (valid by construction, Rust only; see orcRound in Main.lean), which must pass
# rustc -D warnings (`compile.py check-rust`) and which `compile.py run` runs as a population of
# its own: the minimum counts above apply to it alone, with, per construct, also 200 executed
# programs in which the construct's counterpart mutant changes a word of eval and 100 with a
# boundary word in its operand, and every orc_* program must be accepted by the checks. The
# other programs are reported with the same minimum counts, which do not fail the run.
#
# Usage: bash tests/ir-fuzz/check.sh [--exhaustive | --oracle]
set -euo pipefail

# Pull requests and pushes to main run 8000 rounds, in a few minutes; --exhaustive (the daily
# scheduled run and manual runs, by the job ir-fuzz of the experiments workflow) runs 60000. Both run every step above, the teeth and
# the negative control included. The minimum counts scale with the rounds: the rarest count,
# rewritten Ir.IndexedProgram, was 138 in 60000 rounds (about 18 in 8000).
SEED=1
ORACLE=0
case "${1:-}" in
  "") ROUNDS=8000; MIN_ACCEPTED=10 ;;
  --exhaustive) ROUNDS=60000; MIN_ACCEPTED=100 ;;
  --oracle) ROUNDS=8000; MIN_ACCEPTED=10; ORACLE=1 ;;
  *) echo "usage: check.sh [--exhaustive | --oracle]" >&2; exit 2 ;;
esac

cd "$(dirname "$0")"
if [ -d "$HOME/.elan/bin" ]; then
  export PATH="$HOME/.elan/bin:$PATH"
fi
# Lean elaborates the theorems of a module in parallel threads; each thread's malloc arena
# reserves address space, which counts against the bound of virtual memory below. Two arenas keep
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

for tool in lake python3 rustc naga; do
  command -v "$tool" >/dev/null || { echo "FAIL: required tool not found: $tool" >&2; exit 127; }
done
rustc --version
echo "naga $(naga --version)"

step "lake build of the shared evidentc library alone (repository root, no mathlib)"
(cd ../.. && lake build)

# The memory bound of the Lean processes of the next two steps: 3 GiB of resident memory per
# process, with 16 GiB of virtual memory against a runaway allocation (scripts/lean-mem.py, which
# stops the command as soon as one of its processes is over the resident bound; in KiB).
# `Evidentc.Ir.U64.mixHiRewritten` names the rewrite of an `Ir.Program` and theorems state facts
# about the name; with a rewrite whose first component the kernel could only reach by evaluating
# the whole rewrite, checking them ran out of 8 GiB.
# The theorems are stated again in a file of their own: Evidentc/Ir/U64.lean also evaluates the
# rewrite of `sharedProducts` in the kernel.
rss_kib=3145728
vm_kib=67108864  # 64 GiB of virtual memory: only a stop for a runaway allocation
lean_mem="python3 -I $PWD/../../scripts/lean-mem.py"
step "self-test of scripts/lean-mem.py (the resident bound stops a process over it)"
$lean_mem self-test
step "named rewrite of an Ir.Program: the theorems about mixHiRewritten checked under $((rss_kib / 1048576)) GiB of resident memory"
mkdir -p out
cat > out/named-rewrite.lean <<'LEAN'
import Evidentc.Ir.U64
open Evidentc.Ir in
example : U64.mixHiRewritten.checked = true := Program.rewrite_checked _ (by decide)
open Evidentc.Ir in
example (args : List (BitVec 32)) : U64.mixHiRewritten.eval args = U64.mixHi.eval args :=
  Program.rewrite_eval _ _
LEAN
(cd ../.. && $lean_mem "$rss_kib" --vm-kib "$vm_kib" -- lake env lean "tests/ir-fuzz/out/named-rewrite.lean")

step "memory bound has teeth: deciding mixHiRewritten.checked by evaluation in the kernel exceeds it"
cat > out/kernel-decide.lean <<'LEAN'
import Evidentc.Ir.U64
example : Evidentc.Ir.U64.mixHiRewritten.checked = true := by decide +kernel
LEAN
# Exit code 3 and its line: lean-mem.py stopped the command over the resident bound (the
# measurements of 2026-12-12 saw 4.6 GiB with Lean 4.36 and more than 11 GiB with Lean 4.19).
control=0
(cd ../.. && $lean_mem "$rss_kib" --vm-kib "$vm_kib" -- lake env lean "tests/ir-fuzz/out/kernel-decide.lean") \
    > out/kernel-decide.log 2>&1 || control=$?
if [ "$control" -eq 0 ]; then
  echo "decide +kernel on mixHiRewritten.checked succeeded within the bound; the negative control has no teeth" >&2
  exit 1
fi
if [ "$control" -ne 3 ] || ! grep -q "^lean-mem: the largest process used .* over the bound" out/kernel-decide.log; then
  cat out/kernel-decide.log >&2
  echo "decide +kernel on mixHiRewritten.checked failed (exit code $control), but not by exceeding the resident bound" >&2
  exit 1
fi

step "lake build (the fuzz generator)"
lake build

step "teeth: rustc and naga reject programs that the checks reject for scope"
rm -rf out/teeth
mkdir -p out/teeth
lake exe fuzz --teeth out/teeth
python3 compile.py teeth out/teeth

step "fuzz: $ROUNDS rounds from seed $SEED, every accepted program through rustc and naga"
rm -rf out/fuzz
mkdir -p out/fuzz
if [ "$ORACLE" -eq 1 ]; then
  lake exe fuzz --oracle out/fuzz "$ROUNDS" "$SEED" | tee out/accepted.txt
else
  lake exe fuzz out/fuzz "$ROUNDS" "$SEED" | tee out/accepted.txt
fi
python3 compile.py check out/fuzz

step "fuzz: at least $MIN_ACCEPTED accepted programs of every kind"
counts=$(sed -n 's/^accepted: //p' out/accepted.txt | grep -o ' [0-9][0-9]*' | tr -d ' ')
[ "$(echo "$counts" | wc -l)" -eq 7 ] || { echo "expected seven counts" >&2; exit 1; }
for c in $counts; do
  [ "$c" -ge "$MIN_ACCEPTED" ] || { echo "a kind has $c accepted programs" >&2; exit 1; }
done

step "fuzz: at least $MIN_ACCEPTED rewritten programs of each of seven kinds, through rustc and naga above"
rewritten=$(sed -n 's/^rewritten: //p' out/accepted.txt | grep -o ' [0-9][0-9]*' | tr -d ' ')
[ "$(echo "$rewritten" | wc -l)" -eq 7 ] || { echo "expected seven counts of rewritten programs" >&2; exit 1; }
for c in $rewritten; do
  [ "$c" -ge "$MIN_ACCEPTED" ] || { echo "only $c programs of a kind were rewritten" >&2; exit 1; }
done

step "fuzz: at least $MIN_ACCEPTED f32 and f32 indexed programs with a division by a power of two replaced"
divided=$(sed -n 's/^divided by a power of two: //p' out/accepted.txt | grep -o ' [0-9][0-9]*' | tr -d ' ')
[ "$(echo "$divided" | wc -l)" -eq 2 ] || { echo "expected two counts of divided programs" >&2; exit 1; }
for c in $divided; do
  [ "$c" -ge "$MIN_ACCEPTED" ] || { echo "only $c programs of a kind had a division replaced" >&2; exit 1; }
done

step "fuzz: at least $MIN_ACCEPTED f32 programs changed by rewriteDivRecip (any of its rewrites), and as many with a division replaced by a rounded reciprocal that changes the rounding"
recip=$(sed -n 's/^divided by a rounded reciprocal: //p' out/accepted.txt | grep -o ' [0-9][0-9]*' | tr -d ' ')
[ "$(echo "$recip" | wc -l)" -eq 2 ] || { echo "expected two counts of programs with a rounded reciprocal" >&2; exit 1; }
for c in $recip; do
  [ "$c" -ge "$MIN_ACCEPTED" ] || { echo "only $c f32 programs were rewritten with a rounded reciprocal" >&2; exit 1; }
done

step "fuzz: at least $MIN_ACCEPTED accepted programs and arrays with each of /, << and >> by an expression, and -"
newops=$(sed -n 's/^accepted u32 programs and arrays with: //p' out/accepted.txt | grep -o ' [0-9][0-9]*' | tr -d ' ')
[ "$(echo "$newops" | wc -l)" -eq 4 ] || { echo "expected four counts of programs with /, shifts by an expression and -" >&2; exit 1; }
for c in $newops; do
  [ "$c" -ge "$MIN_ACCEPTED" ] || { echo "only $c accepted programs use one of /, << or >> by an expression, or -" >&2; exit 1; }
done

step "fuzz: at least $MIN_ACCEPTED accepted polynomial programs, as many rewritten in Horner's form (through rustc and naga above), and as many in which Horner's form applies but is not kept"
poly=$(sed -n 's/^polynomials: //p' out/accepted.txt | grep -o ' [0-9][0-9]*' | tr -d ' ')
[ "$(echo "$poly" | wc -l)" -eq 3 ] || { echo "expected three counts of polynomial programs" >&2; exit 1; }
for c in $poly; do
  [ "$c" -ge "$MIN_ACCEPTED" ] || { echo "only $c polynomial programs in one of the counts" >&2; exit 1; }
done

if [ "$ORACLE" -eq 1 ]; then
  step "oracle: every orc_* program through rustc -D warnings"
  python3 compile.py check-rust out/fuzz/orc
  # The controls run even when the run fails, so that a failing run is reported in full.
  step "oracle: every u32 program in scope run on its vectors, with the words of the IR's eval"
  run_status=0
  python3 compile.py run out/fuzz --rounds "$ROUNDS" --min-programs 6000 --min-vectors 60000 \
    --min-construct 200 || run_status=$?
  step "oracle: negative controls (a flipped word, a panic, a deleted call, an infinite loop)"
  python3 compile.py controls out/fuzz
  current="oracle: every u32 program in scope run on its vectors, with the words of the IR's eval"
  [ "$run_status" -eq 0 ] || exit "$run_status"
fi

current=""
echo "All ir-fuzz checks passed."
