#!/usr/bin/env bash
# Run the checks of the Binary32Real package (experiments/binary32-real).
# Exit code 0 means every check passed. On the first failure, print which check failed
# and exit with a nonzero code.
#
# Steps: build evident-std and the shared evidentc library each on its own (Lean core only),
# check that neither requires mathlib or this package, fetch the mathlib build cache, build
# the Binary32Real library (checks the proofs, including the example models
# Binary32Real/Example/IdealGas.lean and Binary32Real/Example/RecipDiv.lean and their controls),
# and check the axioms of the theorems.
#
# Usage: bash experiments/binary32-real/check.sh
set -euo pipefail

case "${1:-}" in
  "") ;;
  *) echo "usage: check.sh" >&2; exit 2 ;;
esac

cd "$(dirname "$0")"
if [ -d "$HOME/.elan/bin" ]; then
  export PATH="$HOME/.elan/bin:$PATH"
fi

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

command -v lake >/dev/null || { echo "FAIL: required tool not found: lake" >&2; exit 127; }

step "lake build of evident-std alone (std/, Lean core only)"
(cd ../../std && lake build)

step "lake build of the shared evidentc library alone (repository root, no mathlib)"
(cd ../.. && lake build)

step "evidentc and evident-std require neither mathlib nor this package"
# A dependency is named by `name = "..."` in a lakefile.toml and by `"name": "..."` in a
# lake-manifest.json; comments that mention mathlib do not count.
for f in ../../lakefile.toml ../../std/lakefile.toml; do
  [ -f "$f" ] || { echo "missing $f" >&2; exit 1; }
  if grep -qE '^[[:space:]]*name[[:space:]]*=[[:space:]]*"(mathlib|binary32_real)"' "$f"; then
    echo "$f requires mathlib or the Binary32Real package" >&2
    exit 1
  fi
done
for f in ../../lake-manifest.json ../../std/lake-manifest.json; do
  [ -f "$f" ] || continue
  if grep -qE '"name":[[:space:]]*"(mathlib|binary32_real)"' "$f"; then
    echo "$f lists mathlib or the Binary32Real package" >&2
    exit 1
  fi
done
# The pattern itself must match a requirement of mathlib (a check that cannot fail is no check).
grep -qE '^[[:space:]]*name[[:space:]]*=[[:space:]]*"(mathlib|binary32_real)"' lakefile.toml \
  || { echo "the dependency pattern does not match this package's own mathlib requirement" >&2; exit 1; }
grep -qE '"name":[[:space:]]*"(mathlib|binary32_real)"' lake-manifest.json \
  || { echo "the manifest pattern does not match this package's own mathlib entry" >&2; exit 1; }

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

step "lake build (checks the proofs)"
lake build

step "axioms of the theorems"
axioms=$(lake env lean Axioms.lean)
echo "$axioms"
if echo "$axioms" | grep -q sorryAx; then
  echo "a theorem depends on sorryAx" >&2
  exit 1
fi
allowed='propext|Classical.choice|Quot.sound'
unexpected=$(echo "$axioms" | sed -n 's/.*depends on axioms: \[\(.*\)\]/\1/p' | tr ',' '\n' | tr -d ' ' | grep -Ev "^($allowed)$" || true)
if [ -n "$unexpected" ]; then
  echo "unexpected axioms: $unexpected" >&2
  exit 1
fi
reports=$(echo "$axioms" | grep -c -e 'depends on axioms' -e 'does not depend on any axioms' || true)
if [ "$reports" -ne 63 ]; then
  echo "expected axiom reports for 63 theorems, got $reports" >&2
  exit 1
fi

current=""
echo "All binary32-real checks passed."
