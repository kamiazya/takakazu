#!/usr/bin/env bash
# Replays the built shared libraries with the kernel: every constant of every module of evident
# and evidentc (boundary.py modules, the list that check.sh builds and reports) is sent to the
# kernel again, in the environment of the module's imports (replay/Replay.lean, the steps of
# leanchecker, once per module). The axiom check of check.sh does not see a theorem that meta
# code added with the kernel check turned off: it depends on no axiom. The replay rejects it.
#
#   1. Controls, each compiled on its own into a temporary directory (no library and no Lake
#      target has them), each adding one theorem with the kernel check turned off by an option
#      named at run time.
#      a. Negative: replay/KernelSkipControl.lean adds the false theorem `0 = 1`.
#         scripts/check-axioms.py must accept its axiom report (the gap), and the replay must
#         exit with code 1 and reject `KernelSkipControl.forged`.
#      b. Positive: replay/KernelSkipPositive.lean adds the true theorem `0 = 0` the same way.
#         The replay must exit with code 0 after reading its one constant.
#      Any other outcome fails this script.
#   2. The replay of every module of the libraries; one rejected module fails this script, and
#      so does a number of replayed modules other than the number listed.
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
# Standard input is /dev/null, so that no Lean process reads the list of modules, which the
# loop of step 2 reads from its own standard input.
replay() { (cd "$root" && mem lake env lean --run "$here/replay/Replay.lean" "$1") < /dev/null; }

echo "== 1a. negative control: a false theorem added without the kernel check"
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

echo "== 1b. positive control: a true theorem added the same way"
(cd "$root" && mem lake env lean -o "$work/KernelSkipPositive.olean" \
  "$here/replay/KernelSkipPositive.lean") > "$work/positive-axioms.txt"
cat "$work/positive-axioms.txt"
rc=0
LEAN_PATH="$work" replay KernelSkipPositive > "$work/positive-replay.txt" 2>&1 || rc=$?
cat "$work/positive-replay.txt"
if [ "$rc" -ne 0 ] || ! grep -qx "replay: KernelSkipPositive: 1 constants read, none rejected" \
    "$work/positive-replay.txt"; then
  echo "replay: the positive control was not accepted as expected (exit code $rc)" >&2
  exit 1
fi
echo "replay: the positive control is accepted"

echo "== 2. replay of every module of the libraries"
python3 -I "$here/boundary.py" modules "$root" > "$work/modules.txt"
count=$(wc -l < "$work/modules.txt")
[ "$count" -gt 0 ] || { echo "replay: no module found" >&2; exit 1; }
replayed=0
while IFS= read -r module; do
  replay "$module"
  replayed=$((replayed + 1))
done < "$work/modules.txt"
if [ "$replayed" -ne "$count" ]; then
  echo "replay: replayed $replayed modules of the $count listed" >&2
  exit 1
fi

echo "replay: the kernel accepts every constant of $replayed modules"
