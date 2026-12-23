#!/usr/bin/env bash
# Tool E's self-test in P1c (PROBLEMS.md 5.3; DECISIONS.md 1), as trial 6's check.sh:283-320 at
# 8c213a9: ENV_A = the built worktree of main; ENV_B = main with the scratch change at
# Select.lean:1340, with a copy of ENV_A's root build and a link to its std build.
# Usage: toole_selftest.sh MAIN_WT SCRATCH_WT T4_DIR T5_DIR REPO
set -u
a=$1; b=$2; t4=$3; t5=$4; repo=$5
df -B1M --output=avail "$TRIAL_TMPDIR" | tail -1 | awk '{print "disk: " $1 " MB free"; if ($1 < 350) exit 3}' || exit 3
git -C "$repo" worktree add --detach "$b" fee578cefa04ec2d875954e787448a3b29d0167f >/dev/null 2>&1 || { echo "cannot create $b"; exit 2; }
cp -a "$a/.lake" "$b/.lake"; ln -s "$a/std/.lake" "$b/std/.lake"
f="$b/Evidentc/Realization/Select.lean"
sed -i 's/^    (ks : List Candidate) : (selectWith p q ks).profile = some p := by$/    (ks : List Candidate) : some p = (selectWith p q ks).profile := by/' "$f"
git -C "$b" diff --stat
git -C "$b" diff --quiet && { echo "INCOMPLETE: the scratch change did not apply"; exit 1; }
touch "$TRIAL_TMPDIR/selftest-marker"
(cd "$b" && lake build Evidentc.Realization.Select) > "$TRIAL_TMPDIR/selftest-scratch-build.log" 2>&1 \
  || { tail "$TRIAL_TMPDIR/selftest-scratch-build.log"; echo "INCOMPLETE: the scratch change does not build"; exit 1; }
tail -1 "$TRIAL_TMPDIR/selftest-scratch-build.log"
echo "files of ENV_A's build changed by ENV_B's build: $(find "$a/.lake" "$a/std/.lake/" -newer "$TRIAL_TMPDIR/selftest-marker" -type f | wc -l)"
if bash "$t4/oracle/stmtdiff/selftest.sh" "$a" "$b" "$t5/expected/stmtdiff_selftest.diff" Evidentc.Realization.Select; then
  echo "PASS tool E self-test"; rc=0
else
  echo "FAIL tool E self-test"; rc=1
fi
rm -rf "$b/.lake" "$b/std/.lake" "$TRIAL_TMPDIR/selftest-marker"
git -C "$repo" worktree remove --force "$b" >/dev/null 2>&1 || rm -rf "${b:?}"
git -C "$repo" worktree prune
exit "$rc"
