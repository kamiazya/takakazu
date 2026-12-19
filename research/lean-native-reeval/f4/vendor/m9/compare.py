#!/usr/bin/env python3
"""M9: compare kernel-derived closures (G_k, G_ur, G_cs) with the compiler's final IR (G_ir).

usage: compare.py <kernel.jsonl[.gz] | m1-out-dir> <ir.jsonl.gz> <roots-file> <lean-ir-closure-dir>
                  <out-prefix> [--m8-closures DIR] [--fixtures M1_EXPECTED_DIR]

Kernel input: M8 full.jsonl.gz (whole env) or, with --fixtures, the M1 per-fixture jsonl directory
(module-local nodes). Everything is computed independently of the Lean closure code (queue BFS,
string names). Writes <out-prefix>.json (all sets, all items with classes) and prints a summary.
"""
import gzip
import json
import os
import re
import sys
from collections import Counter, deque

UR = "._unsafe_rec"


def opener(p):
    return gzip.open(p, "rt", encoding="utf-8") if p.endswith(".gz") else open(p, encoding="utf-8")


def load_kernel_lines(lines):
    nodes = {}
    for line in lines:
        d = json.loads(line)
        n = d["node"]
        if n in nodes:
            continue
        rt, ty = [], []
        for e in d["kernel"]:
            cs = e["classes"]
            if "runtime" in cs:
                rt.append(e["dst"])
            elif "type" in cs:
                ty.append(e["dst"])
        tags = d["tags"]
        csimp = [t.split("=", 1)[1] for t in tags if t.startswith("csimp=")]
        impl = [t.split("=", 1)[1] for t in tags if t.startswith("implemented_by=")]
        init = [t.split("=", 1)[1] for t in tags if t.startswith("init=")]
        nodes[n] = {"kind": d["kind"], "role": d["role"], "tags": set(t.split("=", 1)[0] for t in tags),
                    "rt": rt, "ty": ty, "csimp": csimp[0] if csimp else None,
                    "impl": impl[0] if impl else None, "init": init[0] if init else None}
    return nodes


def erased(nodes, n):
    d = nodes.get(n)
    return d is None or d["kind"] == "theorem" or "prop" in d["tags"] or "proofvalued" in d["tags"]


def kedges(nodes, n, view, ur, cs):
    """Return followed successors of n in graph G_k (ur=False), G_ur, G_cs (cs=True)."""
    d = nodes[n]
    out = []
    src = n + UR if ur and (n + UR) in nodes else n
    s = nodes[src]
    for t in s["rt"]:
        out.append(t[: -len(UR)] if (ur and t.endswith(UR)) else t)
    if view == "rtty":
        tys = s["ty"] if src == n else s["ty"] + d["ty"]
        for t in tys:
            if not erased(nodes, t):
                out.append(t[: -len(UR)] if (ur and t.endswith(UR)) else t)
    if cs and d["csimp"]:
        out.append(d["csimp"])
    return out


def bfs(roots, succ, contains):
    seen = set()
    q = deque(roots)
    while q:
        n = q.popleft()
        if n in seen or not contains(n):
            continue
        seen.add(n)
        for m in succ(n):
            if m not in seen:
                q.append(m)
    return seen


def load_ir(path):
    ir = {}
    with opener(path) as f:
        for line in f:
            d = json.loads(line)
            ir[d["n"]] = d
    return ir


def ir_succ(ir, n):
    d = ir[n]
    return sorted(set(d["fap"]) | set(d["pap"]) | set(d["papboxed"]) | set(d["init"]))


def split_name(s):
    # Lean Name.toString: components separated by '.', with «» quoting; good enough for prefixes here.
    parts, cur, q = [], "", 0
    for ch in s:
        if ch == "«":
            q += 1
        elif ch == "»":
            q -= 1
        if ch == "." and q == 0:
            parts.append(cur)
            cur = ""
        else:
            cur += ch
    parts.append(cur)
    return parts


def map_ir(n, is_const):
    parts = split_name(n)
    if "_at_" in parts:
        parts = parts[: parts.index("_at_")]
    for k in range(len(parts), 0, -1):
        p = ".".join(parts[:k])
        if is_const(p):
            return p
    return None


AUX_RE = re.compile(r"(^|\.)(_sparseCasesOn_\d+|recCompiled|_override|match_\d+|casesOn)(\.|$)")


def classify_missing(m, nodes, x, ctx):
    d = nodes.get(m)
    if m in ctx["csimp_targets"]:
        return "M-CSIMP"
    if x == "k" and m in ctx["ur_closure"]:
        return "M-UR"
    if m in ctx["impl_targets"]:
        return "M-IMPL"
    if d is not None and d["kind"] == "ctor":
        return "M-CTOR"
    if d is not None and "instance" in d["tags"]:
        return "M-INST"
    if (d is not None and (d["role"].startswith("aux:") or d["tags"] & {"matcher", "auxrec", "noconfusion"})) \
            or AUX_RE.search(m):
        return "M-AUX"
    if (d is not None and d["role"] == "init") or m in ctx["init_fns"]:
        return "M-INIT"
    return "M-OTHER"


def classify_excess(e, nodes, in_ir_names):
    d = nodes[e]
    k, t, r = d["kind"], d["tags"], d["role"]
    if k in ("inductive", "theorem", "axiom", "quot") or t & {"prop", "proofvalued"}:
        return "E-ERASED"
    if d["csimp"]:
        return "E-CSIMPSRC"
    if d["impl"]:
        return "E-IMPLSRC"
    if "projection" in t or r == "aux:projection":
        return "E-PROJ"
    if r.startswith("aux:") or t & {"matcher", "auxrec", "noconfusion"} or k == "recursor":
        return "E-AUX"
    if "instance" in t:
        return "E-INST"
    if k in ("def", "opaque") and "ir" not in t:
        return "E-NOIR"
    if "ir" in t:
        return "E-INLINED"
    return "E-OTHER"


def main():
    args = sys.argv[1:]
    opts = {}
    while len(args) > 5:
        v = args.pop()
        k = args.pop()
        opts[k] = v
    kpath, irpath, rootsf, leandir, outp = args
    if "--fixtures" in opts:
        nodes = {}
        for fn in sorted(os.listdir(kpath)):
            if fn.endswith(".jsonl"):
                with open(os.path.join(kpath, fn), encoding="utf-8") as f:
                    nodes.update(load_kernel_lines(f))
        # M1 jsonl lack the `ir`/`csimp` tags: take `ir` from the IR dump (same `findEnvDecl` source)
    else:
        with opener(kpath) as f:
            nodes = load_kernel_lines(f)
    ir = load_ir(irpath)
    if "--fixtures" in opts:
        for n, d in nodes.items():
            if n in ir:
                d["tags"].add("ir")
    kc = {n for n, d in ir.items() if d["kc"]}
    is_const = (lambda p: p in nodes) if "--fixtures" not in opts else (lambda p: p in nodes or p in kc)
    local = (lambda n: n in nodes)
    init_fns = {d["init"] for d in nodes.values() if d["init"]}

    report = {"sets": {}}
    summary = []
    for line in open(rootsf, encoding="utf-8"):
        if not line.strip():
            continue
        sname, rs = line.split()
        roots = rs.split(",")
        # IR closure (independent BFS) and check against Lean's file
        cir = bfs(roots, lambda n: ir_succ(ir, n), lambda n: n in ir)
        lean_ir = set(x for x in open(f"{leandir}/{sname}.ir.txt", encoding="utf-8").read().split("\n") if x)
        ir_match = cir == lean_ir
        # negative control: drop the first edge (in sorted order) leaving the first root that has one
        neg = None
        for r in roots:
            if r in ir and ir_succ(ir, r):
                drop = (r, ir_succ(ir, r)[0])

                def succ2(n, drop=drop):
                    return [m for m in ir_succ(ir, n) if (n, m) != drop]
                c2 = bfs(roots, succ2, lambda n: n in ir)
                neg = {"dropped": list(drop), "detected": c2 != lean_ir}
                break
        unmapped = sorted(n for n in cir if map_ir(n, is_const) is None)
        i_ir = {map_ir(n, is_const) for n in cir} - {None}
        for n in cir:
            i_ir |= set(ir[n]["ctor"])
        externs = sorted(n for n in cir if ir[n]["k"] == "extern")
        exports = sorted(n for n in cir if ir[n]["export"])
        aux_ir = Counter()
        for n in cir:
            if ir[n]["kc"]:
                aux_ir["kernel-constant"] += 1
            else:
                last = split_name(n)[-1]
                key = re.sub(r"\d+", "N", last)
                if "_at_" in split_name(n):
                    key = "spec(_at_)" + ("+_boxed" if last == "_boxed" else "")
                aux_ir[key] += 1
        if "--fixtures" in opts:
            i_ir = {n for n in i_ir if local(n)}
        res = {"roots": roots, "ir_closure_size": len(cir), "lean_ir_match": ir_match, "negative_control": neg,
               "i_ir_size": len(i_ir), "unmapped": unmapped, "externs": externs, "exports": exports,
               "ir_aux_shapes": dict(aux_ir), "graphs": {}}
        closures = {}
        for x, ur, cs in (("k", False, False), ("ur", True, False), ("cs", True, True)):
            for view in ("rt", "rtty"):
                c = bfs(roots, lambda n, ur=ur, cs=cs, view=view: kedges(nodes, n, view, ur, cs), local)
                closures[(x, view)] = c
        if "--m8-closures" in opts:
            for view in ("rt", "rtty"):
                f = f"{opts['--m8-closures']}/{sname}.{view}.txt"
                m8 = set(x for x in open(f, encoding="utf-8").read().split("\n") if x)
                res[f"m8_{view}_match_ur"] = m8 == closures[("ur", view)]
        ctx_base = {"ur_closure": closures[("ur", "rt")], "init_fns": init_fns}
        for (x, view), c in closures.items():
            ctx = dict(ctx_base)
            ctx["csimp_targets"] = {nodes[n]["csimp"] for n in c if nodes[n]["csimp"]}
            ctx["impl_targets"] = {nodes[n]["impl"] for n in c if nodes[n]["impl"]}
            missing = sorted(i_ir - c)
            excess = sorted(c - i_ir)
            mcls = {m: classify_missing(m, nodes, x, ctx) for m in missing}
            ecls = {e: classify_excess(e, nodes, i_ir) for e in excess}
            res["graphs"][f"{x}.{view}"] = {
                "closure": len(c), "missing": len(missing), "excess": len(excess),
                "missing_classes": dict(Counter(mcls.values())), "excess_classes": dict(Counter(ecls.values())),
                "missing_items": mcls, "excess_items": ecls}
        report["sets"][sname] = res
        g = res["graphs"]
        summary.append(f"{sname}: ir={len(cir)} I_ir={len(i_ir)} unmapped={len(unmapped)} externs={len(externs)} "
                       f"lean_match={ir_match} neg_detected={neg and neg['detected']} "
                       + " ".join(f"{k}:C={v['closure']},miss={v['missing']},exc={v['excess']}"
                                  for k, v in g.items() if k.endswith(".rt"))
                       + (f" m8rt={res.get('m8_rt_match_ur')} m8rtty={res.get('m8_rtty_match_ur')}"
                          if "--m8-closures" in opts else ""))
    with open(outp + ".json", "w", encoding="utf-8") as f:
        json.dump(report, f, indent=1, sort_keys=True, default=sorted)
    print("\n".join(summary))


if __name__ == "__main__":
    main()
