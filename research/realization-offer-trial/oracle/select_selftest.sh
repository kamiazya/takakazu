#!/usr/bin/env bash
# Self-test of select_oracle.py: 24 cells whose expected lines were worked out
# by hand from SELECT_SPEC.md before the oracle was first run, plus checks of
# the line count (102,400), the uniqueness of the cells and the enumeration order.
# Usage: bash select_selftest.sh   (exit 0 = all pass)
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
out="$(mktemp)"
exp="$(mktemp)"
trap 'rm -f "$out" "$exp"' EXIT

python3 -I "$here/select_oracle.py" > "$out"

# One expected line per case. Each comment gives the hand derivation.
cat > "$exp" <<'EOF'
# 1 plain L1 sites[] R0 QA {}: all kept, no claim meets any own requirement -> refused.
{"check":null,"claims":[],"decision":"refused","label":null,"list":"L1","mode":"plain","names":[],"offer":null,"quality":"QA","request":"R0","sites":[],"subjects":[],"tieRule":null}
# 2 plain L1 sites[] R0 QA {K1}: only direct met (K1) -> chosen; rust not available.
{"check":["siteUnavailable:rust"],"claims":["K1"],"decision":"chosen","label":"TD","list":"L1","mode":"plain","names":["direct"],"offer":"direct","quality":"QA","request":"R0","sites":[],"subjects":[],"tieRule":null}
# 3 plain L1 [rust] R1 QA {K1,K7}: direct chosen; site available, scale.reviewed met by K7 -> passes.
{"check":"passes","claims":["K1","K7"],"decision":"chosen","label":"TD","list":"L1","mode":"plain","names":["direct"],"offer":"direct","quality":"QA","request":"R1","sites":["rust"],"subjects":[],"tieRule":null}
# 4 plain L1 [rust] R1 QA {K1}: plain ignores R1 for choosing; check reports scale.reviewed unmet.
{"check":["unmet:scale.reviewed"],"claims":["K1"],"decision":"chosen","label":"TD","list":"L1","mode":"plain","names":["direct"],"offer":"direct","quality":"QA","request":"R1","sites":["rust"],"subjects":[],"tieRule":null}
# 5 plain L1 [] R1 QA {K1}: both reasons, site first.
{"check":["siteUnavailable:rust","unmet:scale.reviewed"],"claims":["K1"],"decision":"chosen","label":"TD","list":"L1","mode":"plain","names":["direct"],"offer":"direct","quality":"QA","request":"R1","sites":[],"subjects":[],"tieRule":null}
# 6 feasible L1 [rust] R0 QA {K1,K4}: K4 reads direct's requirement over the same range at level tested -> unmet; split unmet -> refused.
{"check":null,"claims":["K1","K4"],"decision":"refused","label":null,"list":"L1","mode":"feasible","names":[],"offer":null,"quality":"QA","request":"R0","sites":["rust"],"subjects":[],"tieRule":null}
# 7 feasible L1 [rust,wgsl] R0 QT {K1,K2}: direct and split met, both maxError 0 -> tie.
{"check":null,"claims":["K1","K2"],"decision":"tie","label":null,"list":"L1","mode":"feasible","names":["direct","split"],"offer":null,"quality":"QT","request":"R0","sites":["rust","wgsl"],"subjects":[],"tieRule":null}
# 8 feasible L1 [rust,wgsl] R0 QL {K1,K2}: same, leastName -> tieBroken, offer direct.
{"check":null,"claims":["K1","K2"],"decision":"tieBroken","label":"TD","list":"L1","mode":"feasible","names":["direct","split"],"offer":"direct","quality":"QL","request":"R0","sites":["rust","wgsl"],"subjects":[],"tieRule":"leastName"}
# 9 plain L1 [rust,wgsl] R0 QL {K1,K2}: tieBroken in plain returns no offer and no tieRule.
{"check":null,"claims":["K1","K2"],"decision":"tieBroken","label":null,"list":"L1","mode":"plain","names":["direct","split"],"offer":null,"quality":"QL","request":"R0","sites":["rust","wgsl"],"subjects":[],"tieRule":null}
# 10 feasible L1 [rust,wgsl] R0 QA {K1,K2}: maxError ties at 0, divisions 1 < 3 -> direct.
{"check":null,"claims":["K1","K2"],"decision":"chosen","label":"TD","list":"L1","mode":"feasible","names":["direct"],"offer":"direct","quality":"QA","request":"R0","sites":["rust","wgsl"],"subjects":[],"tieRule":null}
# 11 feasible L2 [wgsl] R0 QC0 {K3}: only fixed kept, maxError 2 > 0 -> refused.
{"check":null,"claims":["K3"],"decision":"refused","label":null,"list":"L2","mode":"feasible","names":[],"offer":null,"quality":"QC0","request":"R0","sites":["wgsl"],"subjects":[],"tieRule":null}
# 12 feasible L2 [wgsl] R0 QC2 {K3}: fixed within bound and met -> chosen.
{"check":null,"claims":["K3"],"decision":"chosen","label":"TF","list":"L2","mode":"feasible","names":["fixed"],"offer":"fixed","quality":"QC2","request":"R0","sites":["wgsl"],"subjects":[],"tieRule":null}
# 13 feasible L2 [wgsl] R0 QC2 {K3,K8}: K8's range differs from K3's, so it does not block -> chosen.
{"check":null,"claims":["K3","K8"],"decision":"chosen","label":"TF","list":"L2","mode":"feasible","names":["fixed"],"offer":"fixed","quality":"QC2","request":"R0","sites":["wgsl"],"subjects":[],"tieRule":null}
# 14 feasible L2 [wgsl] R0 QC2 {K8}: K8's [0,65534] does not cover [0,65535] -> refused.
{"check":null,"claims":["K8"],"decision":"refused","label":null,"list":"L2","mode":"feasible","names":[],"offer":null,"quality":"QC2","request":"R0","sites":["wgsl"],"subjects":[],"tieRule":null}
# 15 feasible L2 [wgsl] R1 QC2 {K3}: scale.reviewed unmet (no K7) -> refused.
{"check":null,"claims":["K3"],"decision":"refused","label":null,"list":"L2","mode":"feasible","names":[],"offer":null,"quality":"QC2","request":"R1","sites":["wgsl"],"subjects":[],"tieRule":null}
# 16 feasible L2 [wgsl] R1 QC2 {K3,K7}: both met -> chosen fixed.
{"check":null,"claims":["K3","K7"],"decision":"chosen","label":"TF","list":"L2","mode":"feasible","names":["fixed"],"offer":"fixed","quality":"QC2","request":"R1","sites":["wgsl"],"subjects":[],"tieRule":null}
# 17 plain L5 [] R0 QA {}: direct repeated -> duplicateNames (before duplicateSubjects).
{"check":null,"claims":[],"decision":"duplicateNames","label":null,"list":"L5","mode":"plain","names":["direct"],"offer":null,"quality":"QA","request":"R0","sites":[],"subjects":[],"tieRule":null}
# 18 feasible L5 [wgsl] R0 QA {all}: no rust offer kept -> refused.
{"check":null,"claims":["K1","K2","K3","K4","K5","K6","K7","K8"],"decision":"refused","label":null,"list":"L5","mode":"feasible","names":[],"offer":null,"quality":"QA","request":"R0","sites":["wgsl"],"subjects":[],"tieRule":null}
# 19 feasible L4 [rust] R0 QA {}: direct and impostor share rust:TD -> duplicateSubjects.
{"check":null,"claims":[],"decision":"duplicateSubjects","label":null,"list":"L4","mode":"feasible","names":[],"offer":null,"quality":"QA","request":"R0","sites":["rust"],"subjects":["rust:TD"],"tieRule":null}
# 20 feasible L4 [wgsl] R0 QA {K3}: only fixed kept, no duplicate -> chosen.
{"check":null,"claims":["K3"],"decision":"chosen","label":"TF","list":"L4","mode":"feasible","names":["fixed"],"offer":"fixed","quality":"QA","request":"R0","sites":["wgsl"],"subjects":[],"tieRule":null}
# 21 feasible L3 [rust] R0 QA {K5}: impostor's requirement (scale.split.realizes, rust:TD) met by K5; split unmet -> impostor.
{"check":null,"claims":["K5"],"decision":"chosen","label":"TD","list":"L3","mode":"feasible","names":["impostor"],"offer":"impostor","quality":"QA","request":"R0","sites":["rust"],"subjects":[],"tieRule":null}
# 22 feasible L3 [rust] R0 QA {K2,K5}: both met, maxError 0/0, divisions 1 < 3 -> impostor.
{"check":null,"claims":["K2","K5"],"decision":"chosen","label":"TD","list":"L3","mode":"feasible","names":["impostor"],"offer":"impostor","quality":"QA","request":"R0","sites":["rust"],"subjects":[],"tieRule":null}
# 23 feasible L1 [rust] R0 QA {K6}: K6 has subject rust:TS, does not read direct's requirement -> refused.
{"check":null,"claims":["K6"],"decision":"refused","label":null,"list":"L1","mode":"feasible","names":[],"offer":null,"quality":"QA","request":"R0","sites":["rust"],"subjects":[],"tieRule":null}
# 24 feasible L1 [] R0 QA {all}: nothing kept -> refused.
{"check":null,"claims":["K1","K2","K3","K4","K5","K6","K7","K8"],"decision":"refused","label":null,"list":"L1","mode":"feasible","names":[],"offer":null,"quality":"QA","request":"R0","sites":[],"subjects":[],"tieRule":null}
EOF

python3 -I - "$out" "$exp" <<'PY'
import json, sys
out_path, exp_path = sys.argv[1], sys.argv[2]
lines = open(out_path, encoding="utf-8").read().split("\n")
assert lines[-1] == "", "output must end with a newline"
lines = lines[:-1]
fail = 0
# The grid as defined has 2*5*4*2*5*256 = 102,400 cells; the specification's
# stated total "51,200" is an arithmetic slip (see README.md, ambiguity A1).
if len(lines) != 102400:
    print(f"FAIL line count {len(lines)} != 102400"); fail += 1

MODES = ["plain", "feasible"]
LISTS = ["L1", "L2", "L3", "L4", "L5"]
SITES = [[], ["rust"], ["wgsl"], ["rust", "wgsl"]]
REQS = ["R0", "R1"]
QS = ["QA", "QC2", "QC0", "QT", "QL"]
KEYS = {"mode", "list", "sites", "request", "quality", "claims", "decision",
        "names", "subjects", "offer", "label", "tieRule", "check"}

def index(o):
    m = sum(1 << (int(k[1:]) - 1) for k in o["claims"])
    i = MODES.index(o["mode"])
    i = i * 5 + LISTS.index(o["list"])
    i = i * 4 + SITES.index(o["sites"])
    i = i * 2 + REQS.index(o["request"])
    i = i * 5 + QS.index(o["quality"])
    return i * 256 + m

# Every line: exact key set, canonical serialization, position = enumeration order.
for n, line in enumerate(lines):
    o = json.loads(line)
    if set(o) != KEYS:
        print(f"FAIL keys at line {n}"); fail += 1; break
    if json.dumps(o, sort_keys=True, separators=(",", ":")) != line:
        print(f"FAIL serialization at line {n}"); fail += 1; break
    if index(o) != n:
        print(f"FAIL order at line {n}"); fail += 1; break

cases = 0
for raw in open(exp_path, encoding="utf-8"):
    raw = raw.rstrip("\n")
    if not raw or raw.startswith("#"):
        continue
    cases += 1
    want = raw
    got = lines[index(json.loads(want))]
    if got != want:
        print(f"FAIL case {cases}\n  want {want}\n  got  {got}"); fail += 1
    else:
        print(f"ok   case {cases}")
print(f"{cases} hand-worked cases, {fail} failure(s)")
sys.exit(1 if fail or cases < 12 else 0)
PY
