#!/usr/bin/env bash
# F4 research run. Steps (each output in out/):
#  0. pre-registration hash; snapshot of the read-only evidentc build directory
#  1. clean build of the package (every pinned selection is a `#guard_msgs`; a build error fails)
#  2. selection: tools/lean/Select.lean reads F2's registry (`planFor`) per Export -> selection.jsonl
#  3. kernel graph: the M8 extractor binary (m8-extract-dyn, read only, reused) over F4.Exports,
#     filtered to the F4 modules -> kernel/F4.jsonl; M8 closures -> kcl/
#  4. compiler IR: M9 IRDump.lean (vendor/m9, byte-identical) -> ir.jsonl.gz, icl/
#  5. M9 compare.py and extra.py (vendor/m9) on the runtime roots -> m9-compare.json, m9-*.txt
#  6. tools/f4.py: stages, artefacts, layout, T1-T5 and controls -> f4-report.json, f4.log, art/
#  7. tools/mulhi_check.py; #print axioms of every F4 declaration; disk use
set -euo pipefail
. "$(dirname "$0")/env.sh"; cd "$F4_DIR"
S=$(cd ../.. && pwd)
export CARGO_TARGET_DIR="$S/rkmain/target" CARGO_INCREMENTAL=0 PYTHONDONTWRITEBYTECODE=1
EV=$(sed -n 's/^path = "\(.*\)"/\1/p' lakefile.toml)
snap() { find "$EV" -path '*/.lake/*' -type f -printf '%p %s %T@\n' | sort | sha256sum | cut -d' ' -f1; }
echo "== pre-registration"; (cd .. && sha256sum -c PREREG-SHA256.txt 2>&1 | head -1)
echo "== vendor copies"; sha256sum F2/Base.lean F2/Registry.lean vendor/m9/IRDump.lean vendor/m9/compare.py vendor/m9/extra.py vendor/m9/why.py | cut -c1-16,65-
before=$(snap); echo "dependency snapshot $before"
echo "== 1 build"; rm -rf .lake/build; start=$(date +%s)
lk build > out/build.log 2>&1 || { tail -30 out/build.log; echo BUILD FAILED; exit 1; }
echo "build ok in $(( $(date +%s) - start )) s; $(tail -1 out/build.log)"
(cd .lake/build/lib/lean && find F2 F4 -name '*.olean' -print0 | sort -z | xargs -0 sha256sum) > out/olean.sha256
echo "== 2 selection"; disk_guard
(ulimit -v 8388608 && lake env lean --tstack=65536 --run tools/lean/Select.lean) > out/selection.jsonl 2> out/selection.err
wc -l < out/selection.jsonl
python3 -I - <<'PY'
import json
sel=[json.loads(l) for l in open('out/selection.jsonl')]
with open('out/roots.txt','w') as f:
    for e in sel:
        f.write(f"PRE_{e['export']} {','.join([e['model']]+e['claims'])}\n")
        f.write(f"RT_{e['export']} {','.join(e['runtime_roots'])}\n")
PY
grep '^RT_' out/roots.txt > out/roots-rt.txt
echo "== 3 kernel graph (M8 extractor)"; disk_guard; rm -rf out/kcl out/kernel; mkdir -p out/kcl out/kernel
(ulimit -v 8388608 && lake env "$S/m8/m8-extract-dyn" graph F4.Exports out/roots.txt out/kcl) 2> out/kernel.err \
  | { grep '"mod":"F4\.' || true; } > out/kernel/F4.jsonl
grep -v '^closure' out/kernel.err; echo "F4 nodes: $(wc -l < out/kernel/F4.jsonl)"
echo "== 4 compiler IR (M9 IRDump)"; disk_guard; rm -rf out/icl; mkdir -p out/icl
(ulimit -v 8388608 && lake env lean --tstack=65536 --run vendor/m9/IRDump.lean F4.Exports out/roots-rt.txt out/icl) \
  2> out/ir.err | gzip -n > out/ir.jsonl.gz
cat out/ir.err; sha256sum out/ir.jsonl.gz | cut -c1-16
echo "== 5 M9 compare.py / extra.py"
python3 -I vendor/m9/compare.py out/kernel out/ir.jsonl.gz out/roots-rt.txt out/icl out/m9-compare --fixtures 1 | tee out/m9-compare.txt
python3 -I vendor/m9/extra.py out/ir.jsonl.gz out/roots-rt.txt out/icl out/m9-compare.json > out/m9-extra.txt
echo "== 6 F4 stages and checks"; disk_guard; rm -rf out/art
rc=0; python3 -I tools/f4.py "$F4_DIR" > out/f4.log 2>&1 || rc=$?
grep -E '^(PASS|FAIL|== summary)' out/f4.log; echo "f4.py exit $rc"
echo "== 7 mul_hi formula, axioms"
python3 -I tools/mulhi_check.py | tee out/mulhi.txt
lnv tools/lean/ListDecls.lean > out/axioms-list.txt
{ echo "import F4.Reg"; grep '^#print axioms' out/axioms-list.txt; } > out/Axioms.lean
lnv out/Axioms.lean > out/axioms-raw.txt 2>&1 || true
python3 -I - <<'PY'
import re
from collections import Counter
raw = open('out/axioms-raw.txt').read().replace('\n', ' ')
items = [(n, re.sub(r'\s+', ' ', a)) for n, a in re.findall(r"'([^']+)' (depends on axioms: \[[^\]]*\]|does not depend on any axioms)", raw)]
open('out/axioms.txt', 'w').write(''.join(f"{n}: {a}\n" for n, a in items))
print(f"declarations: {len(items)}")
for a, k in sorted(Counter(a for _, a in items).items(), key=lambda x: -x[1]): print(f"{k:4d}  {a}")
PY
after=$(snap); [ "$before" = "$after" ] && echo "dependency snapshot unchanged" || { echo "DEPENDENCY CHANGED"; exit 1; }
echo "== disk"; df -m /tmp | tail -1; du -sh .lake out | tr '\n' ' '; echo
exit $rc
