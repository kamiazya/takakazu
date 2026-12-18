# tool: p2 runner — builds every record twice, classifies the pre-registered pairs, writes out/results.*
"""run.py <S> <p2dir>: research-only. Pairs and expected sets are copied from PREREG §4 (frozen)."""
import json, os, random, subprocess, sys

S, P = sys.argv[1], os.path.abspath(sys.argv[2])
sys.path.insert(0, f"{P}/tools")
from classify import classify  # noqa: E402
from baseline import baseline  # noqa: E402

X1, M3 = f"{S}/x1", f"{S}/m3"
XD, MD = f"{X1}/out/pipe.jsonl", f"{M3}/out/m4"
EXP = f"{P}/exports/pipe.json"


def x1(tree, man, export=EXP, dump=XD):
    return {"tree": tree, "report": f"{tree}/x1-report.json", "dump": dump, "manifest": f"{P}/manifests/{man}.json", "export": export}


def m3(tree, man, dump, export=f"{M3}/export-E.json"):
    return {"tree": tree, "report": f"{tree}/plan.json", "dump": dump, "manifest": f"{P}/manifests/{man}.json", "export": export}


F = f"{P}/fixtures"
FIX = {
    "A.MA": x1(f"{X1}/gen/A", "MA"),
    "A.MA.req": x1(f"{X1}/gen/A", "MA", f"{P}/exports/pipe-req-cpu.json"),
    "A.MA-assumed": x1(f"{X1}/gen/A", "MA-assumed"),
    "A.MA-plus": x1(f"{X1}/gen/A", "MA-plus"),
    "D.MA": x1(f"{X1}/gen/D", "MA"),
    "A-rot.MA": x1(f"{F}/A-rot", "MA"),
    "B.MB": x1(f"{X1}/gen/B", "MB"),
    "B.MB-narrow": x1(f"{X1}/gen/B", "MB-narrow"),
    "B.MB.reqn": x1(f"{X1}/gen/B", "MB", f"{P}/exports/pipe-req-norm.json"),
    "B.MB-drop.reqn": x1(f"{X1}/gen/B", "MB-drop", f"{P}/exports/pipe-req-norm.json"),
    "B.MBs": x1(f"{X1}/gen/B", "MBs-B"),
    "Bfb.MB": x1(f"{X1}/gen/Bfb", "MB"),
    "F.MB": x1(f"{X1}/gen/F", "MB"),
    "F.MBs": x1(f"{X1}/gen/F", "MBs-F"),
    "Bpost.MB": x1(f"{F}/Bpost", "MB"),
    "Bwrong.MB": {**x1(f"{X1}/gen/Bwrong", "MB"), "report": f"{X1}/gen/B/x1-report.json"},
    "B-async.MB": x1(f"{F}/B-async", "MB"),
    "B-metal.MB": x1(f"{F}/B-metal", "MB"),
    "B-runseg.MB": x1(f"{F}/B-runseg", "MB"),
    "B-n1.MB": x1(f"{F}/B-n1", "MB"),
    "M3B": m3(f"{M3}/work/m4/base/B", "MS", f"{MD}/base.full.jsonl"),
    "M3B-n3": m3(f"{F}/M3B-n3", "MS", f"{MD}/base.full.jsonl"),
    "M3B-n7": m3(f"{F}/M3B-n7", "MS", f"{MD}/base.full.jsonl"),
    "M3A": m3(f"{M3}/gen/A", "MS", f"{M3}/out/shop.jsonl", None),
    "M3C": m3(f"{M3}/gen/C", "MS", f"{M3}/out/shop.jsonl"),
}
for v in ("sig", "type", "pubbody", "priv", "proof", "unused"):
    FIX[f"M3B-{v}"] = m3(f"{M3}/work/m4/{v}/fullB", "MS", f"{MD}/{v}.full.jsonl")
FIX["M3B-layout"] = m3(f"{M3}/work/m4/layout/fullB2", "MS", f"{MD}/base.full.jsonl")

PAIRS = [  # id, old, new, expected (PREREG §4)
    ("P01", "M3B", "M3B-sig", ["L", "P"]), ("P02", "M3B", "M3B-type", ["L", "P"]),
    ("P03", "M3B", "M3B-pubbody", ["L"]), ("P04", "M3B", "M3B-priv", ["L"]),
    ("P05", "A.MA", "A.MA.req", ["L"]), ("P06", "M3A", "M3C", ["L", "P"]),
    ("P07", "A.MA", "B.MB", ["G", "P", "S"]), ("P08", "A.MA", "D.MA", ["P"]),
    ("P09", "B.MB", "Bfb.MB", ["P", "S"]), ("P10", "B.MB", "B-async.MB", ["P"]),
    ("P11", "B.MB", "B-metal.MB", ["P"]), ("P12", "B.MB", "F.MB", ["S"]),
    ("P13", "B.MB", "Bpost.MB", ["S"]), ("P14", "B.MBs", "F.MBs", ["G", "S"]),
    ("P15", "M3B", "M3B-layout", ["I"]), ("P16", "A.MA", "A-rot.MA", ["I"]),
    ("P17", "B.MB", "B-runseg.MB", ["I"]), ("P18", "A.MA", "A.MA-assumed", ["G"]),
    ("P19", "B.MB", "B.MB-narrow", ["G"]), ("P20", "A.MA", "A.MA-plus", ["G"]),
    ("N1", "B.MB", "B-n1.MB", ["P"]), ("N2", "B.MB.reqn", "B.MB-drop.reqn", ["G"]),
    ("N3", "M3B", "M3B-n3", ["I"]), ("N4", "A.MA", "A.MA.permuted", []),
    ("N5", "M3B", "M3B-proof", []), ("N6", "M3B", "M3B-unused", []),
    ("N7", "M3B", "M3B-n7", ["I"]),
]
PROBES = [("Q1", "B.MB", "Bwrong.MB", ["I"])]
CLASSES = ["L", "P", "S", "G", "I"]

R = f"{P}/records"
os.makedirs(R, exist_ok=True)
det = {}
for name, f in sorted(FIX.items()):
    outs = []
    for k in (1, 2):
        out = f"{R}/{name}.json" if k == 1 else f"{R}/.{name}.run2.json"
        cmd = [sys.executable, "-I", f"{P}/tools/record.py", "--tree", f["tree"], "--report", f["report"], "--dump", f["dump"],
               "--manifest", f["manifest"], out]
        if f["export"]:
            cmd[-1:-1] = ["--export", f["export"]]
        subprocess.run(cmd, check=True)
        outs.append(open(out, "rb").read())
    det[name] = outs[0] == outs[1]
    os.remove(f"{R}/.{name}.run2.json")

# N4: permute unordered lists and object keys of A.MA (seed 7)
rng = random.Random(7)
rec = json.load(open(f"{R}/A.MA.json"))


def perm(x):
    if isinstance(x, dict):
        items = list(x.items())
        rng.shuffle(items)
        return {k: perm(v) for k, v in items}
    return x


for path in (("files",), ("assignment",), ("physical", "api"), ("physical", "accessible_not_supported"), ("layouts",)):
    d = rec
    for p in path[:-1]:
        d = d[p]
    lst = d[path[-1]]
    rng.shuffle(lst)
for c in rec["dependencies"]:
    rng.shuffle(rec["dependencies"][c])
rec["files"] = list(reversed(rec["files"]))
open(f"{R}/A.MA.permuted.json", "w").write(json.dumps(perm(rec), indent=1) + "\n")
FIX["A.MA.permuted"] = FIX["A.MA"]


def run(pairs):
    rows = []
    for pid, a, b, exp in pairs:
        got = classify(f"{R}/{a}.json", f"{R}/{b}.json")
        base = baseline(FIX[a]["tree"], FIX[b]["tree"])
        rows.append({"id": pid, "old": a, "new": b, "expected": sorted(exp), "got": got["classes"], "ok": got["classes"] == sorted(exp),
                     "baseline": base, "baseline_ok": base == sorted(exp), "reasons": got["reasons"], "diagnostics": got["diagnostics"]})
    return rows


# review fix: schema check of every record file (additionalProperties false at top level and on guarantee)
import glob, jsonschema  # noqa: E402
SCHEMA = json.load(open(f"{P}/schema.json"))
for f in sorted(glob.glob(f"{R}/*.json")):
    jsonschema.validate(json.load(open(f)), SCHEMA)
bad = json.load(open(f"{R}/A.MA.json"))
bad["claims"] = []
try:
    jsonschema.validate(bad, SCHEMA)
    raise SystemExit("schema control: a copied `claims` key was NOT rejected")
except jsonschema.ValidationError:
    pass
print(f"schema: {len(glob.glob(f'{R}/*.json'))} record files valid; a record with a copied `claims` key is rejected")

rows, probes = run(PAIRS), run(PROBES)
stats = {}
for c in CLASSES:
    tp = sum(1 for r in rows if c in r["got"] and c in r["expected"])
    fp = sum(1 for r in rows if c in r["got"] and c not in r["expected"])
    fn = sum(1 for r in rows if c not in r["got"] and c in r["expected"])
    btp = sum(1 for r in rows if c in r["baseline"] and c in r["expected"])
    bfp = sum(1 for r in rows if c in r["baseline"] and c not in r["expected"])
    bfn = sum(1 for r in rows if c not in r["baseline"] and c in r["expected"])
    stats[c] = {"tp": tp, "fp": fp, "fn": fn, "precision": tp / (tp + fp) if tp + fp else None,
                "recall": tp / (tp + fn) if tp + fn else None,
                "baseline": {"tp": btp, "fp": bfp, "fn": bfn, "precision": btp / (btp + bfp) if btp + bfp else None,
                             "recall": btp / (btp + bfn) if btp + bfn else None}}
res = {"pairs": rows, "probes": probes, "per_class": stats, "exact_set_matches": sum(r["ok"] for r in rows),
       "baseline_exact_set_matches": sum(r["baseline_ok"] for r in rows), "n": len(rows), "determinism": det}
open(f"{P}/out/results.json", "w").write(json.dumps(res, indent=1, sort_keys=True) + "\n")
print(f"exact {res['exact_set_matches']}/{len(rows)}  baseline {res['baseline_exact_set_matches']}/{len(rows)}  deterministic {all(det.values())}")
for r in rows + probes:
    print(f"{r['id']:4} exp {''.join(r['expected']) or '-':5} got {''.join(r['got']) or '-':5} {'ok ' if r['ok'] else 'BAD'}  base {''.join(r['baseline']) or '-':3}  {r['diagnostics'] if r['diagnostics'] else ''}")
for c, s in stats.items():
    print(c, s)
