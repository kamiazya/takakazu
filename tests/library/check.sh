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
#      environment; it is run with an import of every module file of evidentc added before its
#      own imports, so a module that the root module Evidentc does not import, built by the
#      library's glob, is listed too): the output must equal axioms.txt, and scripts/check-axioms.py must accept
#      it: sorryAx never, and Lean.ofReduceBool only for the theorems of evidentc named in
#      native.txt (never for evident). The
#      comparison with axioms.txt is what catches a theorem that disappears; the count given to
#      check-axioms.py is taken from the same output and only guards against a report read
#      twice or cut short. A theorem added, renamed or removed, or a change of its axioms, therefore
#      changes axioms.txt in the same pull request.
#
# Usage: tests/library/check.sh [--update]
#   --update  rewrites axioms.txt from the current output instead of comparing with it; the
#             checks of step 3 still run on the new file.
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
out=$(mktemp)
every=$(mktemp -d)
trap 'rm -rf "$out" "$every"' EXIT
# Every module file of evidentc, then Axioms.lean as it is. Lean reads the imports before the
# first command, so they must come first in one file.
(cd "$root" && find Evidentc -name '*.lean' | LC_ALL=C sort | sed 's/\.lean$//; s#/#.#g; s/^/import /'
  cat "$here/Axioms.lean") > "$every/Axioms.lean"
(cd "$root" && mem lake env lean "$every/Axioms.lean") > "$out"
count=$(grep -c "^'" "$out" || true)
# Non-vacuity: the libraries have theorems, so an empty list means the listing broke.
if [ "$count" -eq 0 ]; then
  echo "Axioms.lean reported no theorem" >&2
  exit 1
fi
if [ "$update" = yes ]; then
  cp "$out" "$here/axioms.txt"
  echo "wrote axioms.txt ($count theorems)"
elif ! diff -u "$here/axioms.txt" "$out"; then
  echo "The axioms of the libraries differ from tests/library/axioms.txt (above, - committed," \
    "+ now). Review the change, then run tests/library/check.sh --update." >&2
  exit 1
fi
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
python3 -I "$root/scripts/check-axioms.py" check --count "$count" "${native[@]}" "$here/axioms.txt"

echo "library: boundary, build and the axioms of $count theorems checked"
