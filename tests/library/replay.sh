#!/usr/bin/env bash
# Replays the built shared libraries with the kernel: every constant of every module of evident
# and evidentc (boundary.py modules, the list that check.sh builds and reports) is sent to the
# kernel again, in the environment of the module's imports (replay/Replay.lean, the steps of
# leanchecker, once per module). The axiom check of check.sh does not see a theorem that meta
# code added with the kernel check turned off: it depends on no axiom. The replay rejects it.
#
#   1. Negative control: replay/KernelSkipControl.lean, compiled on its own into a temporary
#      directory (no library and no Lake target has it), adds the false theorem `0 = 1` with the
#      kernel check turned off by an option named at run time. scripts/check-axioms.py must
#      accept its axiom report (the gap), and the replay must reject
#      `KernelSkipControl.forged`. Either outcome otherwise fails this script.
#   2. The replay of every module of the libraries; one rejected module fails this script.
#
# Run after tests/library/check.sh, which builds the libraries.
# Usage: tests/library/replay.sh
set -euo pipefail

here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../.." && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

# The memory bound of every Lean process, as in check.sh (scripts/lean-mem.py).
mem() { python3 -I "$root/scripts/lean-mem.py" 3145728 --vm-kib 67108864 -- "$@"; }
replay() { (cd "$root" && mem lake env lean --run "$here/replay/Replay.lean" "$1"); }

echo "== 1. negative control: a theorem added without the kernel check"
(cd "$root" && mem lake env lean -o "$work/KernelSkipControl.olean" \
  "$here/replay/KernelSkipControl.lean") > "$work/control-axioms.txt"
cat "$work/control-axioms.txt"
python3 -I "$root/scripts/check-axioms.py" check --count 1 "$work/control-axioms.txt"
rc=0
LEAN_PATH="$work" replay KernelSkipControl > "$work/control-replay.txt" 2>&1 || rc=$?
cat "$work/control-replay.txt"
if [ "$rc" -ne 1 ] || ! grep -q "while replaying declaration 'KernelSkipControl.forged'" \
    "$work/control-replay.txt"; then
  echo "replay: the negative control was not rejected as expected (exit code $rc)" >&2
  exit 1
fi
echo "replay: the negative control is rejected"

echo "== 2. replay of every module of the libraries"
python3 -I "$here/boundary.py" modules "$root" > "$work/modules.txt"
count=$(wc -l < "$work/modules.txt")
[ "$count" -gt 0 ] || { echo "replay: no module found" >&2; exit 1; }
while IFS= read -r module; do
  replay "$module"
done < "$work/modules.txt"

echo "replay: the kernel accepts every constant of $count modules"
