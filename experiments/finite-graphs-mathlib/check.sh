#!/usr/bin/env bash
# Run the checks of the finite-graphs-mathlib experiment (the bridge to mathlib).
# Exit code 0 means every check passed. On the first failure, print which check failed
# and exit with a nonzero code.
#
# Steps: evident-std and the shared evidentc library each on its own; the direction of the
# dependency (the executable model, experiments/finite-graphs, requires neither mathlib nor this
# package); the executable model's own build; the mathlib build cache; the bridge's proofs (every
# Lean process under a bound of 3 GiB of resident memory); no native_decide; the axioms of the
# theorems.
#
# Usage: bash experiments/finite-graphs-mathlib/check.sh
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

for tool in lake python3; do
  command -v "$tool" >/dev/null || { echo "FAIL: required tool not found: $tool" >&2; exit 127; }
done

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

step "the executable model requires neither mathlib nor this package"
# A dependency is named by `name = "..."` in a lakefile.toml and by `"name": "..."` in a
# lake-manifest.json; comments that mention mathlib do not count.
for f in ../finite-graphs/lakefile.toml ../../lakefile.toml ../../std/lakefile.toml; do
  if grep -qE '^[[:space:]]*name[[:space:]]*=[[:space:]]*"(mathlib|finite-graphs-mathlib)"' "$f"; then
    echo "$f requires mathlib or the bridge" >&2
    exit 1
  fi
done
for f in ../finite-graphs/lake-manifest.json ../../lake-manifest.json ../../std/lake-manifest.json; do
  [ -f "$f" ] || continue
  if grep -qE '"name":[[:space:]]*"(mathlib|«finite-graphs-mathlib»)"' "$f"; then
    echo "$f lists mathlib or the bridge" >&2
    exit 1
  fi
done
# The patterns must match this package's own mathlib requirement (a check that cannot fail is
# no check).
grep -qE '^[[:space:]]*name[[:space:]]*=[[:space:]]*"(mathlib|finite-graphs-mathlib)"' lakefile.toml \
  || { echo "the dependency pattern does not match this package's own mathlib requirement" >&2; exit 1; }
grep -qE '"name":[[:space:]]*"(mathlib|«finite-graphs-mathlib»)"' lake-manifest.json \
  || { echo "the manifest pattern does not match this package's own mathlib entry" >&2; exit 1; }
if grep -rn "FiniteGraphsMathlib\|^import Mathlib" --include='*.lean' --exclude-dir=.lake ../finite-graphs; then
  echo "the executable model imports the bridge or mathlib" >&2
  exit 1
fi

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

step "lake build (checks the proofs), every process under $((rss_kib / 1048576)) GiB of resident memory"
$lean_mem "$rss_kib" --vm-kib "$vm_kib" -- lake build

step "no native_decide in the sources"
if grep -rn "native_decide" --include='*.lean' --exclude-dir=.lake .; then
  echo "native_decide is not allowed (the kernel must decide concrete statements)" >&2
  exit 1
fi

step "axioms of the theorems"
axioms=$($lean_mem "$rss_kib" --vm-kib "$vm_kib" -- lake env lean Axioms.lean)
echo "$axioms"
# --count is the number of `#print axioms` lines of Axioms.lean. No proof here may trust the
# compiler (Lean.ofReduceBool).
python3 -I ../../scripts/check-axioms.py check --count 18 <<<"$axioms"

current=""
echo "All finite-graphs-mathlib checks passed."
