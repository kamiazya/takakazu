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
#      environment, in the order of their names, each report after a marker line naming its
#      declaring module and the theorem). axioms_shards.py (after its self-test, in step 1) reads
#      the output strictly: a malformed marker, a marker without a report or a report without a
#      marker, a line outside a report, a malformed report, a marker whose theorem is not the one
#      named in its report (a misplaced report), a theorem reported twice, or no theorem at all
#      is a failure. It splits the output by module into the committed shards: axioms/<module>.txt
#      holds the reports of the theorems that <module> declares, in the order of their names. The
#      generated shards must equal the committed ones, file by file: no shard missing (a new
#      module), none left over (a module removed, renamed or without theorems), no other file in
#      axioms/, and each committed shard in the form the generator writes. The output without the
#      markers is the aggregate axioms.txt (generated, not committed; the evidence that the
#      workflow uploads). native.txt may name theorems of evidentc only, and
#      scripts/check-axioms.py must accept the aggregate: sorryAx never, and Lean.ofReduceBool
#      only for the theorems of evidentc named in native.txt (never for evident), with the count
#      of theorems that axioms_shards.py read. A theorem added, renamed, moved or removed, or a
#      change of its axioms, therefore changes a shard in the same pull request.
#
# The aggregate is published fail-closed. Before step 1, any aggregate of an earlier run is
# deleted. Step 3 writes a candidate next to it (same file system), and every check of step 3
# reads that candidate. Only when all of them have passed is the candidate renamed to axioms.txt
# (atomically). A failed run, at any step, therefore leaves no axioms.txt, and the candidate and
# the Lean output are deleted on every exit. check_test.sh tests this end to end in step 1.
#
# Usage: tests/library/check.sh [--update]
#   --update  rewrites the shards from the current output instead of comparing with them, and
#             removes the shards of modules without theorems; the other checks of step 3 still
#             run and the aggregate is still published only when they pass.
set -euo pipefail

here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../.." && pwd)
update=no
case "${1-}" in
  "") ;;
  --update) update=yes ;;
  *) echo "usage: $0 [--update]" >&2; exit 2 ;;
esac

aggregate="$here/axioms.txt"
# Before anything that can fail: an earlier run's aggregate never stands for this one.
rm -f "$aggregate"
out=
candidate=
trap 'rm -f ${out:+"$out"} ${candidate:+"$candidate"}' EXIT

# The memory bound of every Lean process, as in the experiments (scripts/lean-mem.py).
mem() { python3 -I "$root/scripts/lean-mem.py" 3145728 --vm-kib 67108864 -- "$@"; }

echo "== 1. boundary"
python3 -I "$here/boundary.py" self-test
python3 -I "$here/axioms_shards.py" self-test
bash "$here/check_test.sh"
python3 -I "$here/boundary.py" check "$root"

echo "== 2. build"
(cd "$root/std" && mem lake build)
(cd "$root" && mem lake build)

echo "== 2b. entry modules and deprecated aliases"
(cd "$root" && mem lake env lean "$here/EntryModules.lean")

echo "== 3. axioms"
out=$(mktemp)
candidate=$(mktemp "$here/.axioms.txt.XXXXXX")
(cd "$root" && mem lake env lean "$here/Axioms.lean") > "$out"
flag=()
if [ "$update" = yes ]; then flag=(--update); fi
count=$(cd "$root" && python3 -I "$here/axioms_shards.py" run --output "$out" \
  --shards tests/library/axioms --aggregate "$candidate" ${flag[@]+"${flag[@]}"})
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
python3 -I "$root/scripts/check-axioms.py" check --count "$count" ${native[@]+"${native[@]}"} \
  "$candidate"
# Every check has passed: publish the candidate under the name that the workflow uploads.
mv -f "$candidate" "$aggregate"
candidate=

echo "library: boundary, build and the axioms of $count theorems checked"
