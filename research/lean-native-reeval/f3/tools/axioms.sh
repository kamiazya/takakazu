#!/usr/bin/env bash
# Research tool (adapted from F2): `#print axioms` for every theorem/definition of the F3 modules.
# Output: out/axioms.txt (one line per declaration) and a count per axiom set.
set -euo pipefail
. "$(dirname "$0")/env.sh"; cd "$F3_DIR"
lnv tools/lean/ListDecls.lean > out/axioms-list.txt
{ echo "import F3"; grep '^#print axioms' out/axioms-list.txt; } > out/Axioms.lean
lnv out/Axioms.lean > out/axioms-raw.txt 2>&1 || true
python3 - <<'PY'
import re
from collections import Counter
raw = open('out/axioms-raw.txt').read()
items = re.findall(r"'([^']+)' (depends on axioms: \[[^\]]*\]|does not depend on any axioms)", raw.replace('\n', ' '))
items = [(n, re.sub(r'\s+', ' ', a)) for n, a in items]
with open('out/axioms.txt', 'w') as f:
    for n, a in items: f.write(f"{n}: {a}\n")
print(f"declarations: {len(items)}")
for a, k in sorted(Counter(a for _, a in items).items(), key=lambda x: -x[1]): print(f"{k:4d}  {a}")
PY
