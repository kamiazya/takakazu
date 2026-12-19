#!/usr/bin/env bash
# Research tool: list every theorem/definition/axiom of the F2 modules, then run `#print axioms`
# on each. Output: out/axioms.txt (one line per declaration) and a count per axiom set.
set -euo pipefail
. "$(dirname "$0")/env.sh"; cd "$F2_DIR"
lnv tools/lean/ListDecls.lean > out/axioms-list.txt
{ echo "import F2"; grep '^#print axioms' out/axioms-list.txt; } > out/Axioms.lean
lnv out/Axioms.lean > out/axioms-raw.txt 2>&1 || true
# join multi-line messages into one line per declaration
python3 - <<'PY'
import re
raw = open('out/axioms-raw.txt').read()
items = re.findall(r"'([^']+)' (depends on axioms: \[[^\]]*\]|does not depend on any axioms)", raw.replace('\n', ' '))
with open('out/axioms.txt', 'w') as f:
    for n, a in items:
        f.write(f"{n}: {re.sub(r'\s+', ' ', a)}\n")
from collections import Counter
c = Counter(a for _, a in [(n, re.sub(r'\s+', ' ', a)) for n, a in items])
print(f"declarations: {len(items)}")
for a, k in sorted(c.items(), key=lambda x: -x[1]): print(f"{k:4d}  {a}")
PY
