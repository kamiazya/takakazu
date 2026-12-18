#!/usr/bin/env python3
"""F1 H1.3: tabulate the edit sites of out/h13/<edit>.diff (from tools/h13_run.sh) and of the
realization unit (new files h13/realization/<ap>.lean, compared with nothing).
Writes out/h13-table.tsv. Usage: python3 -I tools/h13_table.py"""
import os
import re

F1 = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
TRUST = {
    "base/LeanNativeFrontend/A/Term.lean": "trusted: Exp and its denotation (the statement reads Model.denote)",
    "base/LeanNativeFrontend/A/Translate.lean": "trusted: toIr and the statement of toIr_eval (proof kernel-checked)",
    "base/LeanNativeFrontend/A/Reify.lean": "trusted: meta reader, reference table, statement template",
    "base/LeanNativeFrontend/B/Walk.lean": "trusted: meta walker, table, statement template (bridge proofs kernel-checked)",
    "base/LeanNativeFrontend/Hybrid.lean": "trusted: shape reader, walker (C' reuses it)",
    "base/LeanNativeFrontend/CPrime.lean": "trusted: command, L4 gate, statement template",
    "base/LeanNativeFrontend/Entries.lean": "not trusted beyond the shape reader: registered theorems, kernel-checked",
    "vendor/evidentc/Evidentc/Frontend/Term.lean": "trusted, product evidentc: Exp and its denotation",
    "vendor/evidentc/Evidentc/Frontend/Translate.lean": "trusted, product evidentc: toIr and toIr_eval's statement",
}


def stats(diff):
    files, cur = {}, None
    for l in diff.splitlines():
        if l.startswith("+++ "):
            cur = l[4:].split("\t")[0][2:]
            files[cur] = [0, 0, 0]
        elif l.startswith("@@") and cur:
            files[cur][2] += 1
        elif l.startswith("+") and not l.startswith("+++") and cur:
            files[cur][0] += 1
        elif l.startswith("-") and not l.startswith("---") and cur:
            files[cur][1] += 1
    return files


def main():
    rows = []
    for e in ["A-op", "B-op", "Cp-op", "A-type", "B-type", "Cp-type"]:
        for f, (a, d, h) in stats(open(os.path.join(F1, "out", "h13", e + ".diff")).read()).items():
            rows.append((e, f, a, d, h, TRUST[f]))
    for ap in ["A", "B", "Cp"]:
        src = open(os.path.join(F1, "h13", "realization", ap + ".lean")).read().splitlines()
        start = next(i for i, l in enumerate(src) if "the realization starts here" in l)
        n = len([l for l in src[start + 1:] if l.strip() and not l.startswith("end ")])
        rows.append((f"{ap}-realization", f"h13/realization/{ap}.lean (new; counted from the realization marker)",
                     n, 0, 1, "new user file: definition and proofs kernel-checked; the binding statement R2_realizes is the author's claim"))
    with open(os.path.join(F1, "out", "h13-table.tsv"), "w") as out:
        out.write("edit\tfile\tadded\tremoved\thunks\ttrust\n")
        for r in rows:
            out.write("\t".join(map(str, r)) + "\n")
    summ = {}
    for e, f, a, d, h, t in rows:
        s = summ.setdefault(e, [0, 0, 0, 0, 0])
        s[0] += 1; s[1] += a; s[2] += d; s[3] += h; s[4] += t.startswith("trusted")
    with open(os.path.join(F1, "out", "h13-table.tsv"), "a") as out:
        out.write("\nsummary\tfiles\tadded\tremoved\thunks\ttrusted_files\n")
        for e, s in summ.items():
            out.write(f"{e}\t" + "\t".join(map(str, s)) + "\n")
    print(open(os.path.join(F1, "out", "h13-table.tsv")).read())


if __name__ == "__main__":
    main()
