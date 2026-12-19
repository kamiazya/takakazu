#!/usr/bin/env python3
"""F1: the item x approach table (H1.1, H1.4) and the retention table (H1.2), from
out/corpus-results.tsv, scored by corpus/RULES.txt. Writes out/item-approach.md and
out/retention.md. Usage: python3 -I tools/tables.py"""
import csv
import os
import re

F1 = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
APS = [("A", "A"), ("B", "B"), ("Cp", "C′")]
# Reject instances whose refusal comes before the item's construct is reached (RULES.txt 6),
# read from the refusal messages in out/corpus-results.tsv. R05 (`spec`) was added after review:
# it is refused for its `Int` parameter / `Float` result, before the coercion is reached.
BEFORE = {"R07": "the value is not a lambda over BitVec 32 parameters (WellFounded.fix form)",
          "R05": "the parameter is Int and the result Float, refused before the coercion"}


def expected(item):
    return "accept" if item.startswith("A") else "reject"


def cell(r):
    if r["verdict"] == "accept":
        return "accept"
    kind = r["kind"]
    return f"reject [{kind}] @{r['range_class']}"


def main():
    rows = list(csv.DictReader(open(os.path.join(F1, "out", "corpus-results.tsv")), delimiter="\t"))
    items = sorted({r["item"] for r in rows})
    out = ["| Item | Instance | Core? | Expected | A | B | C′ |", "|---|---|---|---|---|---|---|"]
    verdict = {}
    for it in items:
        labels = []
        for r in rows:
            if r["item"] == it and r["label"] not in labels:
                labels.append(r["label"])
        for lab in labels:
            core = next(r for r in rows if r["label"] == lab)["added"] == "False"
            cells = []
            for ap, _ in APS:
                r = next(r for r in rows if r["label"] == lab and r["approach"] == ap)
                c = cell(r)
                if expected(it) == "reject" and r["verdict"] == "accept":
                    c = "**FALSE ACCEPT**" if core else "accept (diagnostic variant)"
                if expected(it) == "accept" and r["verdict"] == "reject":
                    c = "not supported: " + c
                if expected(it) == "reject" and r["verdict"] == "reject" and r["label"] in BEFORE:
                    c += " (before the construct)"
                cells.append(c)
            out.append(f"| {it} | {lab} | {'core' if core else 'added'} | {expected(it)} | " + " | ".join(cells) + " |")
        for ap, _ in APS:
            rs = [r for r in rows if r["item"] == it and r["approach"] == ap and r["added"] == "False"]
            if expected(it) == "accept":
                verdict[(it, ap)] = rs[0]["verdict"]
            else:
                verdict[(it, ap)] = "reject" if all(r["verdict"] == "reject" for r in rs) else "FALSE ACCEPT"
    out += ["", "Item verdicts (RULES.txt 2-3):", "", "| Item | Expected | A | B | C′ |", "|---|---|---|---|---|"]
    for it in items:
        out.append(f"| {it} | {expected(it)} | " + " | ".join(verdict[(it, ap)] for ap, _ in APS) + " |")
    out.append("")
    for ap, name in APS:
        acc = [it for it in items if expected(it) == "accept" and verdict[(it, ap)] == "accept"]
        fa = [it for it in items if expected(it) == "reject" and verdict[(it, ap)] != "reject"]
        rej = [r for r in rows if r["approach"] == ap and r["verdict"] == "reject" and expected(r["item"]) == "reject"]
        nokind = [r["label"] for r in rej if r["kind"] == "no kind"]
        rng = sorted({r["range_class"] for r in rej})
        out.append(f"- {name}: accept items accepted {len(acc)}/14 {acc}; false accepts (core) {fa}; "
                   f"reject-item rejections without a kind {nokind}; range classes of reject-item rejections {rng}")
    open(os.path.join(F1, "out", "item-approach.md"), "w").write("\n".join(out) + "\n")
    # Retention (H1.2) on the accept items accepted by all three.
    ret = ["| Instance | Approach | instance constants in data | op heads in data | instance constants in certificate (+ statements of its constants) | op heads in certificate | tag constants in data |",
           "|---|---|---|---|---|---|---|"]
    for r in rows:
        if r["verdict"] != "accept" or expected(r["item"]) != "accept":
            continue
        g = dict(re.findall(r"(\w+)=(\[[^\]]*\]|\S+)", r["report"]))
        tags = [c for c in g.get("dataConsts", "[]").strip("[]").split(",") if ".Inst." in c]
        ret.append(f"| {r['label']} | {dict(APS)[r['approach']]} | {g.get('dataInst')} | {g.get('dataOps')} | "
                   f"{g.get('certInst')} | {g.get('certOps')} | {tags or '[]'} |")
    open(os.path.join(F1, "out", "retention.md"), "w").write("\n".join(ret) + "\n")
    print("\n".join(out))


if __name__ == "__main__":
    main()
