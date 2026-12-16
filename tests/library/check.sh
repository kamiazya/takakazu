#!/usr/bin/env bash
# Checks the shared libraries on their own, without any experiment: evident (std/) and
# evidentc (the repository root).
#
#   1. The import and package boundary, and that each root module imports every module
#      (boundary.py, after its self-test).
#   2. lake build of evident, then of evidentc: every module and every proof.
#   2b. EntryModules.lean: each short name that an entry module of Evident exports, and each
#      sampled deprecated alias in EvidentStd, is the canonical declaration.
#   3. The axioms of every theorem of both libraries (Axioms.lean lists them all, from the
#      environment, each after a marker naming its declaring module). The output is split by
#      module into shards: axioms/<module>.txt holds the reports of the theorems that <module>
#      declares, in the order of their names. The generated shards must equal the committed
#      ones, file by file, with no shard missing (a new module) or left over (a module removed,
#      renamed or without theorems). The output without the markers is the aggregate, written to
#      axioms.txt (generated, not committed; the evidence that the workflow uploads), and
#      scripts/check-axioms.py must accept it: sorryAx never, and Lean.ofReduceBool only for the
#      theorems of evidentc named in native.txt (never for evident). The comparison with the
#      shards is what catches a theorem that disappears or moves; the count given to
#      check-axioms.py is taken from the same output and only guards against a report read
#      twice or cut short. A theorem added, renamed, moved or removed, or a change of its axioms,
#      therefore changes a shard in the same pull request.
#
# Usage: tests/library/check.sh [--update]
#   --update  rewrites the shards from the current output instead of comparing with them, and
#             removes the shards of modules without theorems; the checks of step 3 still run.
set -euo pipefail

here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../.." && pwd)
update=no
case "${1-}" in
  "") ;;
  --update) update=yes ;;
  *) echo "usage: $0 [--update]" >&2; exit 2 ;;
esac

# The memory bound of every Lean process, as in the experiments (scripts/lean-mem.py).
mem() { python3 -I "$root/scripts/lean-mem.py" 3145728 --vm-kib 67108864 -- "$@"; }

echo "== 1. boundary"
python3 -I "$here/boundary.py" self-test
python3 -I "$here/boundary.py" check "$root"

echo "== 2. build"
(cd "$root/std" && mem lake build)
(cd "$root" && mem lake build)

echo "== 2b. entry modules and deprecated aliases"
(cd "$root" && mem lake env lean "$here/EntryModules.lean")

echo "== 3. axioms"
shards="$here/axioms"
aggregate="$here/axioms.txt"
# A previous run's aggregate is never left to stand for this one.
rm -f "$aggregate"
out=$(mktemp)
gen=$(mktemp -d)
trap 'rm -rf "$out" "$gen"' EXIT
(cd "$root" && mem lake env lean "$here/Axioms.lean") > "$out"
count=$(grep -c "^'" "$out" || true)
# Non-vacuity: the libraries have theorems, so an empty list means the listing broke.
if [ "$count" -eq 0 ]; then
  echo "Axioms.lean reported no theorem" >&2
  exit 1
fi
# Split by the markers: each marker is followed by exactly one report (a line that starts with
# ', then the lines of a wrapped report, which start with a space). The report goes to the shard
# of the marker's module; the lines other than markers, in order, are the aggregate.
mkdir "$gen/shards"
awk -F '\t' -v dir="$gen/shards" -v agg="$gen/axioms.txt" '
  function fail(msg) { print "Axioms.lean output, line " NR ": " msg > "/dev/stderr"; bad = 1; exit 1 }
  /^@@module\t/ {
    if (expect) fail("a marker without a report")
    if (NF != 3 || $2 == "" || $2 ~ /\// || $2 ~ /^\./) fail("a malformed marker: " $0)
    if (cur != "") close(cur)
    cur = dir "/" $2 ".txt"; expect = 1; next
  }
  /^\047/ { if (!expect) fail("a report without a marker") ; expect = 0; print >> cur; print > agg; next }
  /^ / { if (cur == "" || expect) fail("a line outside a report: " $0); print >> cur; print > agg; next }
  { fail("a line outside a report: " $0) }
  END { if (!bad && expect) fail("a marker without a report") }
' "$out"
if [ "$update" = yes ]; then
  mkdir -p "$shards"
  removed=0
  for f in "$shards"/*; do
    [ -e "$f" ] || continue
    if [ ! -e "$gen/shards/${f##*/}" ]; then rm -f "$f"; removed=$((removed + 1)); fi
  done
  cp "$gen/shards"/*.txt "$shards"/
  echo "wrote $(ls "$gen/shards" | wc -l) shards in tests/library/axioms/ ($count theorems)," \
    "removed $removed"
else
  differ=no
  committed=$(cd "$shards" 2>/dev/null && LC_ALL=C ls -A || true)
  generated=$(cd "$gen/shards" && LC_ALL=C ls -A)
  while IFS= read -r f; do
    [ -n "$f" ] || continue
    echo "missing shard tests/library/axioms/$f: a module declares theorems but has no shard" >&2
    differ=yes
  done < <(LC_ALL=C comm -13 <(printf '%s\n' "$committed") <(printf '%s\n' "$generated"))
  while IFS= read -r f; do
    [ -n "$f" ] || continue
    echo "stale shard tests/library/axioms/$f: no module of that name declares a listed theorem" >&2
    differ=yes
  done < <(LC_ALL=C comm -23 <(printf '%s\n' "$committed") <(printf '%s\n' "$generated"))
  while IFS= read -r f; do
    [ -n "$f" ] || continue
    if ! diff -u --label "tests/library/axioms/$f (committed)" --label "tests/library/axioms/$f (now)" \
      "$shards/$f" "$gen/shards/$f"; then
      echo "shard tests/library/axioms/$f differs (above, - committed, + now)" >&2
      differ=yes
    fi
  done < <(LC_ALL=C comm -12 <(printf '%s\n' "$committed") <(printf '%s\n' "$generated"))
  if [ "$differ" = yes ]; then
    echo "The axioms of the libraries differ from the shards in tests/library/axioms/ (above)." \
      "Review the change, then run tests/library/check.sh --update." >&2
    exit 1
  fi
fi
cp "$gen/axioms.txt" "$aggregate"
# Native evaluation (native_decide, bv_decide: Lean.ofReduceBool) is never allowed in
# evident, the library of the namespace Evident: its theorems are checked by the kernel alone.
# native.txt may name theorems of evidentc only.
native=()
while IFS= read -r name; do
  case "$name" in ''|'#'*) continue ;; esac
  case "$name" in
    EvidentStd.*|_private.EvidentStd.*|Evident.*|_private.Evident.*)
      echo "native.txt names $name: a theorem of evident may not depend on Lean.ofReduceBool" >&2
      exit 1 ;;
  esac
  native+=(--native "$name")
done < "$here/native.txt"
python3 -I "$root/scripts/check-axioms.py" check --count "$count" "${native[@]}" "$aggregate"

echo "library: boundary, build and the axioms of $count theorems checked"
