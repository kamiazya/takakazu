#!/usr/bin/env python3
"""For each MISSING_cs item of a set: which IR decls in the IR closure reference it, and those decls'
kernel owner (map), and the owner's kernel runtime edges / _unsafe_rec edges (to see why the
kernel graph lacks the edge). usage: why.py <kernel.jsonl.gz> <ir.jsonl.gz> <compare.json> <set> [graph]"""
import gzip, json, sys
sys.path.insert(0, __import__('os').path.dirname(__file__))
from compare import load_kernel_lines, load_ir, ir_succ, map_ir, bfs, opener
kp, ip, cp, s = sys.argv[1:5]
g = sys.argv[5] if len(sys.argv) > 5 else "cs.rt"
rep = json.load(open(cp))["sets"][s]
with opener(kp) as f:
    nodes = load_kernel_lines(f)
ir = load_ir(ip)
cir = bfs(rep["roots"], lambda n: ir_succ(ir, n), lambda n: n in ir)
for m in sorted(rep["graphs"][g]["missing_items"]):
    print("MISSING", m, "kind", nodes.get(m, {}).get("kind"), "tags", sorted(nodes.get(m, {}).get("tags", [])))
    for n in sorted(cir):
        d = ir[n]
        refs = set(d["fap"]) | set(d["pap"]) | set(d["papboxed"]) | set(d["init"])
        hit = [r for r in refs if map_ir(r, lambda p: p in nodes) == m] + [c for c in d["ctor"] if c == m]
        if hit:
            o = map_ir(n, lambda p: p in nodes)
            od = nodes.get(o, {})
            u = nodes.get(o + "._unsafe_rec")
            print("   via IR", n, "->", hit, "| owner", o, "tags", sorted(od.get("tags", [])),
                  "| kernel rt:", sorted(set(od.get("rt", [])))[:25], "| ur rt:", sorted(set(u["rt"]))[:25] if u else None)
