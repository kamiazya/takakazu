#!/usr/bin/env python3
"""bodycmp.py SELECT.lean K3.lean: compare the body of `selectWith` in SELECT.lean with the body
of `selectWithVia` in K3.lean after two textual substitutions (`Candidate.facts p` -> `F p`,
`{ select q` -> `{ (priv% Evidentc.Realization.select) q`). Exit 0 iff identical."""
import sys
def body(path, start):
    lines = open(path, encoding="utf-8").read().split("\n")
    i = next(k for k, l in enumerate(lines) if l.startswith(start))
    j = next(k for k in range(i, len(lines)) if lines[k].rstrip().endswith(":=")) + 1
    out = []
    while j < len(lines) and lines[j].strip():
        out.append(lines[j]); j += 1
    return out
a = [l.replace("Candidate.facts p", "F p").replace("{ select q", "{ (priv% Evidentc.Realization.select) q")
     for l in body(sys.argv[1], "def selectWith ")]
b = body(sys.argv[2], "def selectWithVia ")
print(f"{len(a)} lines; identical after the two substitutions: {a == b}")
sys.exit(0 if a == b else 1)
