#!/usr/bin/env python3
"""Post-hoc (not pre-registered): (1) a second negative control per set: drop the IR edge into the first
(sorted) non-root closure node that has exactly one predecessor edge inside the closure; the recomputed
closure must differ from Lean's file. (2) counts of init edges, exports, ctor leaves, extern entry kinds,
and examples per excess class. usage: extra.py <ir.jsonl.gz> <roots> <lean-dir> <compare.json>"""
import json, sys, os
from collections import Counter
sys.path.insert(0, os.path.dirname(__file__))
from compare import load_ir, ir_succ, bfs
ip, rootsf, leandir, cp = sys.argv[1:5]
ir = load_ir(ip)
rep = json.load(open(cp))["sets"]
for line in open(rootsf):
    if not line.strip():
        continue
    s, rs = line.split()
    roots = rs.split(",")
    lean = set(x for x in open(f"{leandir}/{s}.ir.txt").read().split("\n") if x)
    c = bfs(roots, lambda n: ir_succ(ir, n), lambda n: n in ir)
    preds = {}
    for n in c:
        for m in ir_succ(ir, n):
            preds.setdefault(m, []).append(n)
    cand = sorted(m for m in c if m not in roots and len(preds.get(m, [])) == 1)
    det = None
    if cand:
        drop = (preds[cand[0]][0], cand[0])
        c2 = bfs(roots, lambda n: [m for m in ir_succ(ir, n) if (n, m) != drop], lambda n: n in ir)
        det = (drop, c2 != lean, len(lean) - len(c2))
    inits = sum(len(ir[n]["init"]) for n in c)
    exports = [n for n in c if ir[n]["export"]]
    ctors = sorted({x for n in c for x in ir[n]["ctor"]})
    extk = Counter(e.split(":")[0] for n in c if ir[n]["k"] == "extern" for e in ir[n]["ext"])
    g = rep[s]["graphs"]["cs.rt"]
    ex = {}
    for e, k in sorted(g["excess_items"].items()):
        ex.setdefault(k, []).append(e)
    print(f"== {s} neg2={det} init_edges={inits} exports={len(exports)} {exports[:3]} ctor_leaves={len(ctors)} extern_entry_kinds={dict(extk)}")
    for k, v in sorted(ex.items()):
        print(f"   {k} {len(v)}: {v[:6]}")
