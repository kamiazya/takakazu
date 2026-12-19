#!/usr/bin/env python3
"""F1: run approaches A, B and C' on every corpus item and tabulate the results.

Usage: python3 -I tools/run_corpus.py [ITEM ...]

For each corpus file corpus/<ID>.lean and each approach, writes out/run/<ap>/<ID>.lean (the
approach's imports, then the corpus file with each "-- @frontend[+] <Label> <term>" marker turned
into "<cmd> <Label> from <term>" and "#f1_report <Label>"), runs `lean --json` on it under
`ulimit -v 8388608`, keeps the JSON messages in out/run/<ap>/<ID>.json and writes one row per
(instance, approach) to out/corpus-results.tsv. Scoring follows corpus/RULES.txt.
"""
import json
import os
import re
import subprocess
import sys

F1 = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
LEAN = os.path.expanduser("~/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean")
APPROACHES = {
    "A": ("a_frontend", ["LeanNativeFrontend.A.Reify"]),
    "B": ("b_frontend", ["LeanNativeFrontend.B.Walk"]),
    "Cp": ("cprime_frontend", ["LeanNativeFrontend.CPrime", "LeanNativeFrontend.Entries"]),
}
MARK = re.compile(r"^-- @frontend(\+?) (\S+) (.*)$")
KIND = re.compile(r"\[(capability|precondition|evidence|internal)\]")
DEF_START = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:noncomputable\s+)?def\s+(\S+)")
STOP = re.compile(r"^(def|noncomputable|theorem|example|structure|class|instance|opaque|axiom|"
                  r"end|section|namespace|set_option|@\[|-- )")


def lean_path():
    out = subprocess.run(["bash", "-c", "export PATH=$HOME/.elan/bin:$PATH; lake env printenv LEAN_PATH"],
                         cwd=F1, capture_output=True, text=True, check=True,
                         env=dict(os.environ, LEAN_NUM_THREADS="1"))
    return out.stdout.strip()


def def_ranges(lines):
    """name -> (first line, last line), 1-based, of each `def` in the corpus file."""
    ranges = {}
    for i, l in enumerate(lines):
        m = DEF_START.match(l)
        if not m:
            continue
        j = i + 1
        while j < len(lines) and lines[j].strip() and not STOP.match(lines[j]):
            j += 1
        ranges[m.group(1)] = (i + 1, j)
    return ranges


def generate(item, ap):
    cmd, imports = APPROACHES[ap]
    src = open(os.path.join(F1, "corpus", item + ".lean")).read().splitlines()
    head = [f"import {m}" for m in imports] + ["import F1.Probe"]
    out, marks = list(head), []
    for l in src:
        m = MARK.match(l)
        if m:
            added, label, term = m.groups()
            out.append(f"{cmd} {label} from {term}")
            marks.append({"label": label, "added": added == "+", "term": term, "line": len(out)})
            out.append(f"#f1_report {label}")
        else:
            out.append(l)
    shift = len(head)
    defs = {k: (a + shift, b + shift) for k, (a, b) in def_ranges(src).items()}
    return "\n".join(out) + "\n", marks, defs


def classify(msg, mark, defs):
    line = msg["pos"]["line"]
    end = (msg.get("endPos") or msg["pos"])["line"]
    if line == mark["line"]:
        return "command"
    name = mark["term"].split()[0].lstrip("@")
    if name in defs:
        a, b = defs[name]
        if a <= line <= b:
            return "declaration" if (line, end) == (a, b) or (line == a and end >= b) else "sub-term"
    return "elsewhere"


def run(item, ap, lp):
    text, marks, defs = generate(item, ap)
    d = os.path.join(F1, "out", "run", ap)
    os.makedirs(d, exist_ok=True)
    path = os.path.join(d, item + ".lean")
    open(path, "w").write(text)
    p = subprocess.run(["bash", "-c", f'ulimit -v 8388608; exec "{LEAN}" --tstack=8192 --json "{path}"'],
                       cwd=F1, capture_output=True, text=True, env=dict(os.environ, LEAN_PATH=lp))
    msgs = []
    for l in p.stdout.splitlines():
        try:
            msgs.append(json.loads(l))
        except json.JSONDecodeError:
            msgs.append({"severity": "raw", "data": l, "pos": {"line": 0, "column": 0}})
    open(os.path.join(d, item + ".json"), "w").write(json.dumps(msgs, indent=1) + "\n" + p.stderr)
    rows = []
    cmd_lines = {m["line"] for m in marks} | {m["line"] + 1 for m in marks}
    stray = [m for m in msgs if m["severity"] == "error" and m["pos"]["line"] not in cmd_lines]
    for mk in marks:
        errs = [m for m in msgs if m["severity"] == "error" and m["pos"]["line"] == mk["line"]]
        rep = [m for m in msgs if m["pos"]["line"] == mk["line"] + 1 and "F1RESULT" in m["data"]]
        result = rep[0]["data"].strip() if rep else "F1RESULT missing"
        accepted = result.startswith("F1RESULT accepted") and not errs
        first = errs[0] if errs else None
        kind = ""
        if first:
            k = KIND.search(first["data"])
            kind = k.group(1) if k else "no kind"
        rows.append({
            "item": item, "label": mk["label"], "added": mk["added"], "approach": ap,
            "verdict": "accept" if accepted else "reject",
            "kind": kind,
            "range": (f'{first["pos"]["line"]}:{first["pos"]["column"]}-'
                      f'{(first.get("endPos") or first["pos"])["line"]}:{(first.get("endPos") or first["pos"])["column"]}'
                      if first else ""),
            "range_class": classify(first, mk, defs) if first else "",
            "message": (first["data"].strip().splitlines()[0][:160] if first else ""),
            "report": result,
            "stray_errors": len(stray),
        })
    return rows


def main():
    items = sys.argv[1:] or sorted(f[:-5] for f in os.listdir(os.path.join(F1, "corpus")) if f.endswith(".lean"))
    lp = lean_path()
    rows = []
    for item in items:
        for ap in APPROACHES:
            rows += run(item, ap, lp)
            print(item, ap, [(r["label"], r["verdict"], r["kind"]) for r in rows[-3:] if r["item"] == item and r["approach"] == ap],
                  flush=True)
    cols = ["item", "label", "added", "approach", "verdict", "kind", "range", "range_class", "message", "report",
            "stray_errors"]
    with open(os.path.join(F1, "out", "corpus-results.tsv"), "w") as f:
        f.write("\t".join(cols) + "\n")
        for r in rows:
            f.write("\t".join(str(r[c]).replace("\t", " ") for c in cols) + "\n")


if __name__ == "__main__":
    main()
