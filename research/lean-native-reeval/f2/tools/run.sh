#!/usr/bin/env bash
# Research tool for F2. Checks the pre-registration hash and that the read-only evidentc checkout
# is unchanged, then builds the package from a clean build directory twice (every control is a
# theorem or a pinned `#guard_msgs`, so a build error fails the run), and records per run:
# the build's info messages, the sha256 of every .olean of this package, and the output of the
# two import-order modules. It then compares run 1 with run 2, and the import order AB with BA.
# The `Review` library (the reviewer's counterexamples, v1 results pinned, and the post-hoc v2
# runs) and the `RV2` library (the re-review's v2 counterexamples) are built with the package, so
# a changed result there also fails the run.
set -euo pipefail
. "$(dirname "$0")/env.sh"; cd "$F2_DIR"
EV=$(sed -n 's/^path = "\(.*\)"/\1/p' lakefile.toml)
snap() { find "$EV" -path '*/.lake/*' -type f -printf '%p %s %T@\n' | sort | sha256sum | cut -d' ' -f1; }
# Capture the whole output, then print its first line: a `| head -1` can kill `sha256sum` with
# SIGPIPE, which `pipefail` turns into a failure of this script.
echo "== pre-registration"; prereg=$(cd .. && sha256sum -c PREREG-SHA256.txt 2>&1); echo "${prereg%%$'\n'*}"
echo "== dependency snapshot"; before=$(snap); echo "$before (recorded: $(cut -d' ' -f1 out/dep-snapshot-before.txt))"
for i in 1 2; do
  rm -rf "$F2_DIR/.lake/build"
  start=$(date +%s)
  if ! lk build F2 Review RV2 > "out/build-run$i.log" 2>&1; then tail -30 "out/build-run$i.log"; echo "BUILD FAILED (run $i)"; exit 1; fi
  echo "== run $i: build ok in $(( $(date +%s) - start )) s; $(tail -1 out/build-run$i.log)"
  grep -E '^info: (F2|review)/' "out/build-run$i.log" | sort > "out/info-run$i.txt"
  (cd .lake/build/lib/lean && find . -name '*.olean' -print0 | sort -z | xargs -0 sha256sum) > "out/olean-run$i.sha256"
  for o in AB BA; do lnv "F2/Order/$o.lean" > "out/order-$o-run$i.txt" 2>&1; done
done
echo "== dependency snapshot after"; after=$(snap); [ "$before" = "$after" ] && echo "unchanged" || { echo "CHANGED"; exit 1; }
echo "== run 1 vs run 2"
for f in info olean order-AB order-BA; do
  ext=$([ $f = olean ] && echo sha256 || echo txt)
  if cmp -s "out/$f-run1.$ext" "out/$f-run2.$ext"; then echo "$f: identical ($(wc -l < out/$f-run1.$ext) lines, sha256 $(sha256sum < out/$f-run1.$ext | cut -c1-16))"; else echo "$f: DIFFERENT"; diff "out/$f-run1.$ext" "out/$f-run2.$ext" | head; fi
done
echo "== import order AB vs BA (run 1), after removing the module name"
sed 's/AB/<M>/g' out/order-AB-run1.txt > out/order-AB.norm; sed 's/BA/<M>/g' out/order-BA-run1.txt > out/order-BA.norm
diff out/order-AB.norm out/order-BA.norm > out/order-diff.txt && echo "no difference" || cat out/order-diff.txt
echo "== review controls (v1) and v2 runs: pinned messages per file"
for f in review/*.lean review/F2/Review/*.lean review/V2/*.lean review/v2/RV2/*.lean; do
  printf '%s: %s guards, %s pinned refusals\n' "$f" "$(grep -c '^#guard_msgs' "$f")" "$(grep -c '^error: refused' "$f")"
done
echo "== guards and theorems"
echo "#guard_msgs: $(grep -c '^#guard_msgs' F2/*.lean F2/*/*.lean review/*.lean review/*/*.lean review/F2/Review/*.lean review/v2/RV2/*.lean | awk -F: '{s+=$2} END {print s}')"
echo "theorems: $(grep -cE '^(@\[[^]]*\] )?theorem ' F2/*.lean F2/*/*.lean | awk -F: '{s+=$2} END {print s}')"
echo "== disk"; df -m /tmp | tail -1; du -sh .lake | cut -f1
