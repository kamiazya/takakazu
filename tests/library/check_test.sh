#!/usr/bin/env bash
# Tests that check.sh publishes the aggregate axioms.txt fail-closed, end to end: check.sh
# itself runs, with the real axioms_shards.py, scripts/check-axioms.py and scripts/lean-mem.py,
# in a temporary copy of the repository's layout. Only Lean and the boundary check are stubs:
# a fake `lake` on PATH prints a prepared Axioms.lean output, or fails at a chosen step.
#
# Every case starts with an aggregate left by an earlier run at the canonical path. A case that
# fails at any step (boundary, build, a module that Lake did not build, entry modules, the Lean
# run of Axioms.lean, the shard comparison, a forbidden axiom, native evaluation outside
# native.txt, a theorem of evident in native.txt, the discovery test) must exit nonzero and
# leave neither axioms.txt nor a candidate. The passing case
# must exit 0 and publish exactly the aggregate of its output, with mode 0644.
#
# Usage: tests/library/check_test.sh   (check.sh runs it in step 1)
set -euo pipefail

here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../.." && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

# The fake Lean toolchain. FAKE_FAIL names the step that fails; FAKE_OUTPUT is what
# `lake env lean Axioms.lean` prints.
mkdir -p "$work/bin"
cat > "$work/bin/lake" <<'LAKE'
#!/usr/bin/env bash
case "$*" in
  build) step=build ;;
  "env lean "*EntryModules.lean) step=entry ;;
  "env lean "*Axioms.lean) step=axioms ;;
  *) echo "fake lake: unexpected arguments: $*" >&2; exit 2 ;;
esac
if [ "${FAKE_FAIL-}" = "$step" ]; then echo "fake lake: $step fails" >&2; exit 1; fi
if [ "$step" = axioms ]; then cat "$FAKE_OUTPUT"; fi
LAKE
chmod +x "$work/bin/lake"

good=$(printf '%s\n' \
  $'@@module\tEvident.A\tEvident.A.one' \
  "'Evident.A.one' depends on axioms: [propext, Classical.choice, Quot.sound]" \
  $'@@module\tEvidentc.B\tEvidentc.B.two' \
  "'Evidentc.B.two' does not depend on any axioms")

# Builds a fresh copy of the layout in $work/root, with the shards of $1 (a Lean output), the
# native allowlist $2, and an earlier run's aggregate.
setup() {
  local r="$work/root"
  rm -rf "$r"
  mkdir -p "$r/std" "$r/scripts" "$r/tests/library/axioms"
  cp "$root/scripts/check-axioms.py" "$root/scripts/lean-mem.py" "$r/scripts/"
  cp "$here/check.sh" "$here/axioms_shards.py" "$here/Axioms.lean" "$r/tests/library/"
  printf '%s\n' "$2" > "$r/tests/library/native.txt"
  # The boundary check (`check`, and `built`, which fails as the step `built`; `modules` lists
  # no module), this test and the discovery test inside the copy are stubs.
  printf '%s\n' 'import os, sys' \
    'step = {"check": "boundary", "built": "built"}.get(sys.argv[1])' \
    'sys.exit(1 if step and os.environ.get("FAKE_FAIL") == step else 0)' \
    > "$r/tests/library/boundary.py"
  printf 'exit 0\n' > "$r/tests/library/check_test.sh"
  printf '[ "${FAKE_FAIL-}" != discovery ]\n' > "$r/tests/library/discovery-test.sh"
  printf '%s\n' "$1" > "$work/output"
  python3 -I "$r/tests/library/axioms_shards.py" run --output "$work/output" \
    --shards "$r/tests/library/axioms" --aggregate "$work/expected" --update > /dev/null 2> "$work/setup.log"
  printf "an earlier run's aggregate\n" > "$r/tests/library/axioms.txt"
}

failures=0
cases=0
fail() { echo "FAIL: $1: $2" >&2; failures=$((failures + 1)); }

# expect CASE FAIL_AT OUTPUT_FOR_SHARDS OUTPUT_FOR_RUN NATIVE WANT(pass|fail)
expect() {
  local name=$1 at=$2 shards=$3 run=$4 native=$5 want=$6 code=0
  cases=$((cases + 1))
  setup "$shards" "$native"
  printf '%s\n' "$run" > "$work/output"
  env -u DISCOVERY_TEST_INNER PATH="$work/bin:$PATH" FAKE_FAIL="$at" FAKE_OUTPUT="$work/output" \
    bash "$work/root/tests/library/check.sh" > "$work/log" 2>&1 || code=$?
  local lib="$work/root/tests/library"
  if compgen -G "$lib/.axioms.txt.*" > /dev/null; then fail "$name" "a candidate was left"; fi
  if [ "$want" = pass ]; then
    if [ "$code" != 0 ]; then fail "$name" "exit $code"; sed 's/^/  /' "$work/log" >&2; return; fi
    if ! cmp -s "$lib/axioms.txt" "$work/expected"; then fail "$name" "wrong aggregate"; fi
    if [ "$(stat -c %a "$lib/axioms.txt")" != 644 ]; then fail "$name" "mode is not 0644"; fi
  else
    if [ "$code" = 0 ]; then fail "$name" "exit 0"; fi
    if [ -e "$lib/axioms.txt" ]; then fail "$name" "axioms.txt left after the failure"; fi
  fi
}

sorry=${good/"[propext, Classical.choice, Quot.sound]"/"[propext, sorryAx]"}
native=${good/"'Evidentc.B.two' does not depend on any axioms"/"'Evidentc.B.two' depends on axioms: [Lean.ofReduceBool]"}
changed=${good/"Classical.choice, "/}

expect "passes and publishes"              ""         "$good"    "$good"    ""                pass
expect "native evaluation in native.txt"   ""         "$native"  "$native"  "Evidentc.B.two"  pass
expect "boundary fails"                    boundary   "$good"    "$good"    ""                fail
expect "build fails"                       build      "$good"    "$good"    ""                fail
expect "a module that Lake did not build"  built      "$good"    "$good"    ""                fail
expect "entry modules fail"                entry      "$good"    "$good"    ""                fail
expect "Lean fails on Axioms.lean"         axioms     "$good"    "$good"    ""                fail
expect "output differs from the shards"    ""         "$good"    "$changed" ""                fail
expect "sorryAx"                           ""         "$sorry"   "$sorry"   ""                fail
expect "native evaluation not allowed"     ""         "$native"  "$native"  ""                fail
expect "a theorem of evident in native.txt" ""        "$good"    "$good"    "Evident.A.one"   fail
expect "the discovery test fails"          discovery  "$good"    "$good"    ""                fail

if [ "$failures" -gt 0 ]; then
  echo "check_test: $failures of $cases cases failed" >&2
  exit 1
fi
echo "check_test: $cases cases passed"
