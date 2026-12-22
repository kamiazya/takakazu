#!/usr/bin/env python3
"""sections.py A.log B.log: split two run logs at '### ' headers, drop clock times and 'disk:'
lines, and print for each section whether the two are byte-equal, with SHA-256 of each."""
import hashlib, re, sys
def secs(p):
    out, name, buf = [], "header", []
    for line in open(p, encoding="utf-8"):
        if line.startswith("### "):
            out.append((name, buf)); name, buf = re.sub(r"\s+\(.*\)\s*$", "", line.strip()), []
            continue
        if line.startswith("disk: "): continue
        buf.append(re.sub(r"\d\d:\d\d:\d\dZ", "<t>", line))
    out.append((name, buf)); return out
a, b = secs(sys.argv[1]), secs(sys.argv[2])
assert [n for n, _ in a] == [n for n, _ in b], "section lists differ"
for (n, x), (_, y) in zip(a, b):
    hx = hashlib.sha256("".join(x).encode()).hexdigest()[:12]
    hy = hashlib.sha256("".join(y).encode()).hexdigest()[:12]
    diff = sum(1 for i in range(max(len(x), len(y))) if (x[i] if i < len(x) else None) != (y[i] if i < len(y) else None))
    print(f"{'EQUAL ' if x == y else 'DIFFER'} {n:40s} lines {len(x):4d}/{len(y):4d}  {hx} {hy}  differing-line-positions {diff}")
