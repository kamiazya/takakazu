#!/usr/bin/env bash
# F1 H1.3: for each edit under h13/<edit>/ (written by tools/h13_edits.py), copy its files over
# the package, build, run h13/<edit>/test.lean, record out/h13/<edit>.{build,test}.log and the
# diff against h13/pristine (out/h13/<edit>.diff), then restore the pristine files. At the end the
# package is rebuilt pristine and the restored files are compared with h13/pristine.
# Usage: tools/h13_run.sh [edit ...]
set -u
F1=$(cd "$(dirname "$0")/.." && pwd); cd "$F1"
export PATH=$HOME/.elan/bin:$PATH MALLOC_ARENA_MAX=2 LEAN_NUM_THREADS=1
mkdir -p out/h13
edits=${*:-A-op A-type B-op B-type Cp-op Cp-type}
restore() { (cd h13/pristine && find . -type f) | while read -r f; do cp "h13/pristine/$f" "$f"; done; }
# Review fix: restore base/ and vendor/ from h13/pristine on any exit (error, interrupt, kill by
# signal), not only after each edit, so an interrupted run cannot leave an edited trusted file.
trap restore EXIT INT TERM
for e in $edits; do
  files=$(cd "h13/$e" && find . -type f ! -name test.lean | sort)
  : > "out/h13/$e.diff"
  for f in $files; do
    diff -u --label "a/${f#./}" --label "b/${f#./}" "h13/pristine/$f" "h13/$e/$f" >> "out/h13/$e.diff"
    cp "h13/$e/$f" "$f"
  done
  (ulimit -v 8388608; lake build > "out/h13/$e.build.log" 2>&1); echo "build $e: exit $?"
  LP=$(lake env printenv LEAN_PATH)
  (ulimit -v 8388608; LEAN_PATH=$LP lean --tstack=8192 "h13/$e/test.lean" > "out/h13/$e.test.log" 2>&1); echo "test $e: exit $?"
  grep -h 'F1RESULT\|error' "out/h13/$e.test.log" | cut -c1-160
  restore
done
(ulimit -v 8388608; lake build > out/h13/pristine-rebuild.log 2>&1); echo "pristine rebuild: exit $?"
(cd h13/pristine && find . -type f | sort | while read -r f; do cmp -s "$f" "$F1/$f" || echo "NOT RESTORED $f"; done)
