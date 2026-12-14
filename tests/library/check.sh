#!/usr/bin/env bash
# Checks the shared libraries on their own, without any experiment: evident-std (std/) and
# evidentc (the repository root).
#
#   1. The import and package boundary, and that each root module imports every module
#      (boundary.py, after its self-test).
#   2. lake build of evident-std, then of evidentc: every module and every proof.
#   3. The axioms of every theorem of both libraries (Axioms.lean lists them all, from the
#      environment): the output must equal axioms.txt, and scripts/check-axioms.py must accept
#      it: sorryAx never, and Lean.ofReduceBool only for the theorems in native.txt. The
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

echo "== 3. axioms"
out=$(mktemp)
trap 'rm -f "$out"' EXIT
(cd "$root" && mem lake env lean "$here/Axioms.lean") > "$out"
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
native=()
while IFS= read -r name; do
  case "$name" in ''|'#'*) continue ;; esac
  native+=(--native "$name")
done < "$here/native.txt"
python3 -I "$root/scripts/check-axioms.py" check --count "$count" "${native[@]}" "$here/axioms.txt"

echo "library: boundary, build and the axioms of $count theorems checked"
