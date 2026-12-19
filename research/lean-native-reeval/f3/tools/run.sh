#!/usr/bin/env bash
# Research tool for F3. Checks the pre-registration hash, that the read-only p1 checkout is
# unchanged and that the vendored evidentc sources equal p1's, then builds the F3 package from a
# clean build directory twice (every control is a theorem or a pinned `#guard_msgs`, so a build
# error fails the run). Per run it records the info messages, the sha256 of every F3 .olean and
# the generated texts; it compares run 1 with run 2. It then compiles and tests the generated
# Rust (cargo +1.97.1, hand-written harness rust/gen-skel), validates the WGSL with naga, counts
# the shared items per Layout, and runs the case D edit-site check (Export 2's plan changed;
# Export 1 must not change). The dependency (vendor/evidentc) build is kept between runs.
set -euo pipefail
. "$(dirname "$0")/env.sh"; cd "$F3_DIR"
S=$(cd ../.. && pwd)
P1=$S/p1/.lake/packages/evidentc
snap() { find "$P1" -path '*/.lake/*' -type f -printf '%p %s %T@\n' | sort | sha256sum | cut -d' ' -f1; }
echo "== pre-registration"; (cd .. && sha256sum -c PREREG-SHA256.txt 2>&1 | head -1)
echo "== p1 checkout (read-only)"; before=$(snap); echo "$before (recorded at F3 start: $(cat out/p1-snapshot-before.txt))"
echo "== vendored evidentc sources vs p1 (lakefiles excluded: out/vendor-lakefile.diff)"
(cd vendor/evidentc && find . -type f ! -path './.lake/*' ! -path './std/.lake/*' | sort | xargs sha256sum) | grep -v 'lakefile.toml$' > out/vendor-now.sha256
grep -v 'lakefile.toml$' out/p1-files.sha256 | cmp -s - out/vendor-now.sha256 && echo "identical ($(wc -l < out/vendor-now.sha256) files)" || { echo "DIFFERENT"; exit 1; }

emit() { lnv tools/lean/EmitAll.lean > "out/emit-$1.txt" 2>&1; rm -rf "out/gen/$1"; python3 tools/split.py "out/gen/$1" < "out/emit-$1.txt"; }
olean() { (cd .lake/build/lib/lean && find F3 F3.olean -name '*.olean' -print0 | sort -z | xargs -0 sha256sum) > "$1"; }
for i in 1 2; do
  rm -rf "$F3_DIR/.lake/build"
  start=$(date +%s)
  if ! lk build > "out/build-run$i.log" 2>&1; then tail -30 "out/build-run$i.log"; echo "BUILD FAILED (run $i)"; exit 1; fi
  echo "== run $i: build ok in $(( $(date +%s) - start )) s; $(tail -1 out/build-run$i.log)"
  { grep -E '^(info|warning): F3/' "out/build-run$i.log" || true; } | sort > "out/info-run$i.txt"
  olean "out/olean-run$i.sha256"
  emit "run$i"
done
echo "== p1 checkout after"; after=$(snap); [ "$before" = "$after" ] && echo "unchanged" || { echo "CHANGED"; exit 1; }
echo "== run 1 vs run 2"
for f in info-run olean-run; do
  ext=$([ $f = olean-run ] && echo sha256 || echo txt)
  if cmp -s "out/${f}1.$ext" "out/${f}2.$ext"; then echo "$f: identical ($(wc -l < out/${f}1.$ext) lines, sha256 $(sha256sum < out/${f}1.$ext | cut -c1-16))"; else echo "$f: DIFFERENT"; diff "out/${f}1.$ext" "out/${f}2.$ext" | head; fi
done
diff -r out/gen/run1 out/gen/run2 > /dev/null && echo "generated texts: identical ($(find out/gen/run1 -type f | wc -l) files, sha256 $(cat out/emit-run1.txt | sha256sum | cut -c1-16))" || echo "generated texts: DIFFERENT"

echo "== Rust: compile and test the generated code (hand-written harness)"
WS=out/rust-ws; rm -rf "$WS"; cp -r rust/gen-skel "$WS"; cp -r out/gen/run1/caseA out/gen/run1/caseB out/gen/run1/L1 out/gen/run1/L2 "$WS"/
export CARGO_TARGET_DIR=$S/rkmain/target CARGO_INCREMENTAL=0 CARGO_PROFILE_DEV_DEBUG=0
(cd "$WS" && cargo +1.97.1 test -q 2>&1 | grep -E '^test result|error|warning: unused' ) | tee out/cargo-test.txt
echo "== WGSL: naga $(naga --version)"
for w in $(cd out/gen/run1 && find . -name '*.wgsl' | sort); do
  printf '%s: ' "$w"; naga "out/gen/run1/$w" > /dev/null 2>&1 && echo "valid" || echo "INVALID"
done | tee out/naga.txt
echo "== shared items per Layout (count of definitions in the generated files)"
for L in L1 L2; do
  echo "$L: struct Px (Rust) $(cat $(find out/gen/run1/$L -name '*.rs') | grep -c 'pub struct Px'), fn luma_kernel (Rust) $(cat $(find out/gen/run1/$L -name '*.rs') | grep -c 'fn luma_kernel'), struct Px (WGSL) $(cat $(find out/gen/run1/$L -name '*.wgsl') | grep -c '^struct Px'), fn luma_kernel (WGSL) $(cat $(find out/gen/run1/$L -name '*.wgsl') | grep -c 'fn luma_kernel')"
done | tee out/layout-counts.txt

echo "== case D edit-site check: Export 2's plan line changed (tools/Export2.edited.lean)"
diff F3/CaseD/Export2.lean tools/Export2.edited.lean > out/edit-export2.diff || true
echo "edit: $(grep -c '^>' out/edit-export2.diff) changed lines in Export2.lean (1 plan line + pinned messages)"
cp F3/CaseD/Export2.lean out/Export2.orig.lean
cp tools/Export2.edited.lean F3/CaseD/Export2.lean
lk build > out/build-edit.log 2>&1 || { cp out/Export2.orig.lean F3/CaseD/Export2.lean; tail -20 out/build-edit.log; echo "EDIT BUILD FAILED"; exit 1; }
olean out/olean-edit.sha256; grep -E '^info: F3/' out/build-edit.log | sort > out/info-edit.txt || true
emit edit
cp out/Export2.orig.lean F3/CaseD/Export2.lean
echo "rebuilt modules: $(grep -cE 'Built F3' out/build-edit.log) ($(grep -oE 'Built F3[^ ]*' out/build-edit.log | tr '\n' ' '))"
diff out/olean-run2.sha256 out/olean-edit.sha256 | grep '^>' | sed 's/.*  /changed olean: /' || true
for m in F3/CaseD/Export1.olean F3/CaseD/Lib.olean; do
  [ "$(grep " $m\$" out/olean-run2.sha256)" = "$(grep " $m\$" out/olean-edit.sha256)" ] && echo "$m: unchanged" || echo "$m: CHANGED"
done
diff -r out/gen/run2 out/gen/edit > out/gen-edit.diff && echo "generated texts: unchanged" || echo "generated texts changed in: $(grep -E '^diff' out/gen-edit.diff | awk '{print $NF}' | tr '\n' ' ')"
lk build > /dev/null 2>&1 && olean out/olean-restored.sha256 && cmp -s out/olean-run2.sha256 out/olean-restored.sha256 && echo "restored: oleans equal run 2" || echo "restored: oleans DIFFER from run 2"

echo "== case C measurements (compiled Float)"; lnv tools/lean/MeasureC.lean 2>&1 | tee out/caseC-measure.txt
echo "== case B: implemented_by / extern in the evaluators and lowerings used"
grep -n 'implemented_by\|@\[extern' vendor/evidentc/Evidentc/Target/Rust.lean vendor/evidentc/Evidentc/Target/Wgsl.lean vendor/evidentc/Evidentc/Ir.lean vendor/evidentc/Evidentc/Ir/RustLower.lean vendor/evidentc/Evidentc/Ir/WgslLower.lean F3/CaseB.lean > out/caseB-extern.txt || true
echo "matches: $(wc -l < out/caseB-extern.txt)"
echo "== the copied F2 files and their F3 edits"; { diff -u ../f2/F2/Base.lean F3/Base.lean; diff -u ../f2/F2/Registry.lean F3/Registry.lean; } > out/f2-copy.diff || true
echo "f2-copy.diff: +$(grep -c '^+[^+]' out/f2-copy.diff) -$(grep -c '^-[^-]' out/f2-copy.diff) lines"
echo "== axioms"; tools/axioms.sh | tee out/axioms-summary.txt
echo "== review controls (F3/Review, pinned; earliest kept pins: out/review-v1/, -v2/ (re-review), -v3/ (second re-review))"
for f in F3/Review/*.lean; do
  for v in out/review-v1 out/review-v2 out/review-v3; do [ -f "$v/$(basename $f)" ] && break; done
  echo "$f: $(grep -c '^#guard_msgs' $f) guards; changed since ${v#out/review-}: $(diff $v/$(basename $f) $f | grep -c '^>') lines"; done
echo "== guards and theorems"
echo "#guard_msgs: $(grep -rc '^#guard_msgs' F3 | awk -F: '{s+=$2} END {print s}')"
echo "theorems: $(grep -rcE '^(@\[[^]]*\] )?theorem ' F3 | awk -F: '{s+=$2} END {print s}')"
echo "== lines (non-blank, non-comment-only; auxiliary)"
for f in F3/Registry.lean F3/Emit.lean F3/Tools.lean F3/CaseD/Layout.lean F3/Base.lean F3/CaseA.lean F3/CaseB.lean F3/CaseC.lean F3/CaseD/Lib.lean F3/CaseD/Export1.lean F3/CaseD/Export2.lean; do
  printf '%s %s\n' "$f" "$(grep -cvE '^\s*$|^\s*--' $f)"; done | tee out/lines.txt
echo "== disk"; free=$(df -m /tmp | awk 'NR==2{print $4}'); echo "free: $free MB"; [ "$free" -ge 180 ] || echo "BELOW 180 MB"; du -sh .lake vendor/evidentc/.lake vendor/evidentc/std/.lake out | tr '\n' ' '; echo
