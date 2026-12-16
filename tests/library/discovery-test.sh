#!/usr/bin/env bash
# End-to-end regression of module discovery in the library suite, with real Lean and Lake.
#
# Each case runs tests/library/check.sh in a scratch copy of the libraries (the lakefiles, std/,
# Evidentc/, tests/library/, the two scripts check.sh uses, and the build directories, so that
# only the fixture is compiled), with one fixture of tests/library/fixtures/discovery/ added as
# Evidentc/DiscoveryFixture/<Name>.lean. No module imports a fixture, not even the root module
# Evidentc. The repository itself, its modules and its axiom inventory are never changed.
#
#   1. an unimported module is built, and its theorem is listed: check.sh --update succeeds and
#      the inventory then names the theorem, and check.sh then passes;
#   2. an unregistered theorem is rejected: check.sh with the committed shards fails on the
#      missing shard of the fixture's module;
#   3. a forbidden axiom is rejected although the inventory is updated: check.sh --update fails
#      in scripts/check-axioms.py, naming the axiom;
#   4. an unimported module that does not compile fails the build;
#   after each failure, the copy has no aggregate axioms.txt (no evidence of a failed run);
#   5. teeth: without the library's globs, case 1 fails (the boundary rejects the module), and
#      without the generated imports of the axiom listing, case 1 fails too (the module is
#      built but its theorem is not listed).
#
# Run by check.sh as its last step, unless DISCOVERY_TEST_INNER is set (the runs below set it,
# so that a run inside a copy does not start this test again).
# Usage: tests/library/discovery-test.sh
set -euo pipefail

here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../.." && pwd)
fixtures="$here/fixtures/discovery"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

# copy NAME [FIXTURE]: a scratch copy of the libraries in $work/NAME, with the fixture added.
copy() {
  local dest="$work/$1"
  mkdir -p "$dest/tests" "$dest/scripts"
  (cd "$root" && cp -a lakefile.toml lake-manifest.json lean-toolchain Evidentc.lean Evidentc std "$dest/")
  [ -d "$root/.lake" ] && cp -a "$root/.lake" "$dest/"
  cp -a "$root/tests/library" "$dest/tests/"
  # The outer run's candidate and aggregate are not the copy's.
  rm -f "$dest/tests/library/axioms.txt" "$dest"/tests/library/.axioms.txt.*
  cp -a "$root/scripts/lean-mem.py" "$root/scripts/check-axioms.py" "$dest/scripts/"
  if [ -n "${2:-}" ]; then
    mkdir -p "$dest/Evidentc/DiscoveryFixture"
    cp "$fixtures/$2.lean" "$dest/Evidentc/DiscoveryFixture/$2.lean"
  fi
  echo "$dest"
}

# run DIR [ARG]: check.sh of the copy; its output goes to DIR.log, its exit code is returned.
run() {
  local rc=0
  DISCOVERY_TEST_INNER=1 bash "$1/tests/library/check.sh" ${2:+"$2"} > "$1.log" 2>&1 || rc=$?
  return "$rc"
}

# The theorem is in the copy's inventory (one file, or the shards of each module).
listed() {
  grep -rqsF "'Evidentc.DiscoveryFixture.$2'" "$1/tests/library/axioms.txt" \
    "$1/tests/library/axioms"
}

fail() { echo "FAIL: $*" >&2; [ -n "${log:-}" ] && tail -n 30 "$log" >&2; exit 1; }

# expect_failure DIR PATTERN [ARG]: check.sh fails, not for a missing tool, and says PATTERN.
expect_failure() {
  local rc=0
  log="$1.log"
  run "$1" "${3:-}" || rc=$?
  { [ "$rc" -ne 0 ] && [ "$rc" -ne 127 ] && grep -qF -- "$2" "$1.log"; } \
    || fail "check.sh in $(basename "$1") ${3:-} exited $rc, expected a failure that says: $2"
  [ ! -e "$1/tests/library/axioms.txt" ] \
    || fail "check.sh in $(basename "$1") failed but left axioms.txt"
}

# Case 1, as a function so that the teeth can run it on a copy with discovery disabled.
unimported_is_listed() {
  run "$1" --update || return 1
  listed "$1" fixture_discovered || return 1
  run "$1" || return 1
}

echo "-- 1. an unimported module is built and its theorem listed"
d=$(copy listed Good)
log="$d.log"
unimported_is_listed "$d" || fail "the theorem of an unimported module was not built and listed"
rm -rf "$d"

echo "-- 2. an unregistered theorem is rejected"
d=$(copy unregistered Good)
expect_failure "$d" "missing shard tests/library/axioms/Evidentc.DiscoveryFixture.Good.txt"
rm -rf "$d"

echo "-- 3. a forbidden axiom is rejected although the inventory is updated"
d=$(copy unsound Unsound)
expect_failure "$d" "Evidentc.DiscoveryFixture.fixture_unsound" --update
rm -rf "$d"

echo "-- 4. an unimported module that does not compile fails the build"
d=$(copy broken Broken)
expect_failure "$d" "Broken.lean"
rm -rf "$d"

echo "-- 5. teeth: case 1 fails with either half of discovery disabled"
d=$(copy no-globs Good)
sed -i '/^globs = /d' "$d/lakefile.toml"
grep -q '^globs' "$d/lakefile.toml" && fail "the globs were not removed"
if unimported_is_listed "$d"; then fail "case 1 passed without the library's globs"; fi
grep -qF "Evidentc.DiscoveryFixture.Good is not imported" "$d.log" \
  || { log="$d.log"; fail "without the globs, case 1 did not fail at the boundary"; }
rm -rf "$d"
d=$(copy no-imports Good)
sed -i 's#python3 -I "$here/boundary.py" modules "$root" | sed .s/^/import /.#true#' \
  "$d/tests/library/check.sh"
cmp -s "$d/tests/library/check.sh" "$root/tests/library/check.sh" \
  && fail "the generated imports were not disabled"
if unimported_is_listed "$d"; then fail "case 1 passed without the generated imports"; fi
listed "$d" fixture_discovered && fail "without the generated imports, the theorem is still listed"
rm -rf "$d"

echo "discovery: an unimported module is built and listed, an unregistered theorem, a forbidden" \
  "axiom and a module that does not compile are rejected, and case 1 fails with either half of" \
  "discovery disabled"
