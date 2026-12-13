#!/usr/bin/env bash
# Run the checks of the f32-mix-smoothstep experiment.
# Exit code 0 means every check passed. On the first failure, print which check failed
# and exit with a nonzero code.
#
# Steps: evident-std and the shared evidentc library each on its own; the proofs (Lean core
# and evidentc, no mathlib, every Lean process under a bound of 3 GiB of resident memory), with
# the wall-clock time of each build written to out/build.json (never to records/); no
# native_decide; the axioms of the theorems (none may trust Lean.ofReduceBool); the printed Rust
# and WGSL (rustc and naga through the shared checker), with no call of a built-in mix or
# smoothstep (a search, with teeth); the Rust check check_mix_smoothstep.rs (H4, H5) and its
# negative control; and the tested claims of the manifest against what these observed.
#
# Requires lake, python3, rustc 1.97.1 (for example RUSTUP_TOOLCHAIN=1.97.1) and naga-cli.
#
# Usage: bash experiments/f32-mix-smoothstep/check.sh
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

# rustc and naga are required too; the self-test of the shared checker fails with exit code
# 127 if either is missing.
for tool in lake python3; do
  command -v "$tool" >/dev/null || { echo "FAIL: required tool not found: $tool" >&2; exit 127; }
done

checker=../../scripts/check-generated.sh
# What the checks observe, for the tested claims of the manifest (scripts/tested-claims.py).
tc=../../scripts/tested-claims.py
rec=out/tested-claims.json
if [ -d .lake/build ]; then before=present; else before=none; fi
mkdir -p out
rm -f "$rec"
now() { python3 -I -c 'import time; print(f"{time.time():.1f}")'; }

step "lake build of evident-std alone (std/, Lean core only)"
t0=$(now)
(cd ../../std && lake build)
t1=$(now)

# The memory bound of every Lean process: resident memory, in KiB (scripts/lean-mem.py, which
# stops the command as soon as one of its processes is over it). The bound of virtual memory
# only stops a runaway allocation between two readings of the resident memory.
rss_kib=3145728
vm_kib=67108864
lean_mem="python3 -I $PWD/../../scripts/lean-mem.py"
step "lake build of the shared evidentc library alone (repository root, no mathlib), every process under $((rss_kib / 1048576)) GiB of resident memory"
(cd ../.. && $lean_mem "$rss_kib" --vm-kib "$vm_kib" -- lake build)
t2=$(now)

step "lake build (checks the proofs), every process under $((rss_kib / 1048576)) GiB of resident memory"
$lean_mem "$rss_kib" --vm-kib "$vm_kib" -- lake build
t3=$(now)

step "build measurements to out/build.json (not to records/)"
python3 -I - out/build.json "$before" "$t0" "$t1" "$t2" "$t3" <<'PY'
import datetime, json, platform, sys
path, before, t0, t1, t2, t3 = sys.argv[1], sys.argv[2], *map(float, sys.argv[3:])
rec = {
    "date": datetime.date.today().isoformat(),
    "host": f"{platform.machine()} {platform.system()}",
    "lean_toolchain": open("lean-toolchain").read().strip(),
    "package_build_output_before": before,
    "seconds.std": f"{t1 - t0:.1f}",
    "seconds.evidentc": f"{t2 - t1:.1f}",
    "seconds.package": f"{t3 - t2:.1f}",
    "resident_memory_bound_kib": "3145728",
    "note": "wall-clock seconds of one run on a machine shared with other work; an observation, not a tested claim",
}
with open(path, "w") as f:
    json.dump(rec, f, indent=2, sort_keys=True)
    f.write("\n")
print(json.dumps(rec, indent=2, sort_keys=True))
PY

step "no native_decide in the sources"
# Every Lean file of the experiment, also a module directory or a Main.lean added later.
if grep -rn "native_decide" --include='*.lean' --exclude-dir=.lake .; then
  echo "native_decide is not allowed (the kernel must decide concrete statements)" >&2
  exit 1
fi

step "axioms of the theorems"
axioms=$($lean_mem "$rss_kib" --vm-kib "$vm_kib" -- lake env lean Axioms.lean)
echo "$axioms"
# --count is the number of `#print axioms` lines of Axioms.lean. No proof here may trust the
# compiler (Lean.ofReduceBool).
python3 -I ../../scripts/check-axioms.py check --count 8 <<<"$axioms"

step "shared checker self-test: rustc and naga present"
bash "$checker" self-test out/check-generated-self-test

step "code generation; rustc and naga on the printed Rust and WGSL"
lake exe generate rust > out/mix_smoothstep.rs
lake exe generate wesl > out/mix_smoothstep.wesl
lake exe generate manifest > out/manifest.json
for f in out/mix_smoothstep.rs out/mix_smoothstep.wesl out/manifest.json; do
  [ -s "$f" ] || { echo "generated file is empty: $f" >&2; exit 1; }
done
python3 -I -c 'import json, sys; json.load(open(sys.argv[1]))' out/manifest.json
bash "$checker" rust out out/mix_smoothstep.rs
python3 "$tc" set "$rec" rustc "$(rustc --version | cut -d' ' -f2)"
python3 "$tc" set "$rec" host "$(uname -m) $(uname -s)"
bash "$checker" wgsl out/mix_smoothstep.wesl
python3 "$tc" set "$rec" naga-cli "$(naga --version)"

step "no call of a built-in mix or smoothstep in the printed code (a search, not a proof)"
# A call is the name followed by `(` and not preceded by an identifier character; comment lines
# are skipped. mix_of( and smoothstep_of( are not calls of the built-ins.
builtin_calls() {
  grep -nE '(^|[^A-Za-z0-9_])(mix|smoothstep)\(' "$@" | grep -vE '^([^:]*:)?[0-9]+: *//'
}
if builtin_calls out/mix_smoothstep.rs out/mix_smoothstep.wesl; then
  echo "the printed code calls a built-in mix or smoothstep" >&2
  exit 1
fi
# Teeth: the same WGSL with one call of the built-in mix must be found.
sed 's/return ((a)/return mix(a, b, t) + ((a)/' out/mix_smoothstep.wesl > out/teeth-builtin.wesl
cmp -s out/mix_smoothstep.wesl out/teeth-builtin.wesl && { echo "the teeth changed nothing" >&2; exit 1; }
builtin_calls out/teeth-builtin.wesl >/dev/null \
  || { echo "the search missed a call of the built-in mix" >&2; exit 1; }

step "the printed Rust against a hand-written Rust of the formulas, and against two alternatives (H4, H5)"
rustc --edition=2021 -Dwarnings -O check_mix_smoothstep.rs --extern mix_smoothstep=out/libmix_smoothstep.rlib -o out/check_mix_smoothstep
./out/check_mix_smoothstep | tee out/check_mix_smoothstep.log
python3 "$tc" grab-all "$rec" rust. out/check_mix_smoothstep.log \
  '^(?P<key>mix|smoothstep): (?P<inputs>[0-9]+) inputs, (?P<differ>[0-9]+) differ from the hand-written formula, (?P<nan>[0-9]+) both NaN \((?P<nan_differ>[0-9]+) of them with different bits\)$'
python3 "$tc" grab "$rec" alt.mix out/check_mix_smoothstep.log '^mix differs from a \+ t \* \(b - a\) on ([0-9]+) of [0-9]+ inputs$'
python3 "$tc" grab "$rec" alt.smoothstep out/check_mix_smoothstep.log '^smoothstep differs from u \* \(u \* \(3 - 2u\)\) on ([0-9]+) of [0-9]+ inputs$'

step "negative control: the alternatives in place of the hand-written formulas must fail the H4 comparison"
set +e
./out/check_mix_smoothstep --mutant > out/check_mix_smoothstep_mutant.log 2>&1
rc=$?
set -e
if [ "$rc" -ne 1 ] || ! grep -qE '^mix: [0-9]+ inputs, [1-9][0-9]* differ ' out/check_mix_smoothstep_mutant.log \
  || ! grep -qE '^smoothstep: [0-9]+ inputs, [1-9][0-9]* differ ' out/check_mix_smoothstep_mutant.log; then
  cat out/check_mix_smoothstep_mutant.log >&2
  echo "the H4 comparison did not reject the alternatives (exit code $rc)" >&2
  exit 1
fi

step "tested claims: the manifest states what the checks above observed"
python3 "$tc" verify "$rec" tested-claims.txt out/manifest.json
# Teeth: the manifest with a wrong count of differing inputs must fail.
n=$(sed -n 's/^mix differs from a + t \* (b - a) on \([0-9]*\) of.*/\1/p' out/check_mix_smoothstep.log)
python3 "$tc" teeth "$rec" tested-claims.txt out/manifest.json mix_smoothstep_told_apart \
  "on $n of the" "on $((n + 1)) of the"

current=""
echo "All f32-mix-smoothstep checks passed."
