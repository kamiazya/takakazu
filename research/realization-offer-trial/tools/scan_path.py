#!/usr/bin/env python3
"""The mechanical scan of the use path (P23-O, P23-F).

Usage: python3 -I tools/scan_path.py OfferTrial/Path.lean [plain|feasible]

Removes comments (`-- ...` to the end of a line, `/- ... -/` blocks, doc strings included) and
scans the code of the part asked (plain: outside the markers BEGIN feasible / END feasible;
feasible: between them) for: a string literal other than "scale"; `.name`; `find?`; `lookup`;
a construction of `Selection.Candidate` (`Candidate` written at all, or `{ name :=`). Prints
each finding with its line, and the declarations of the part with their line counts (the glue
that the README lists). Exit code 1 when there is a finding.
"""
import re
import sys


def strip_comments(text):
    out, i, depth = [], 0, 0
    while i < len(text):
        if text.startswith("/-", i):
            depth += 1
            i += 2
            continue
        if depth and text.startswith("-/", i):
            depth -= 1
            i += 2
            continue
        if depth:
            out.append("\n" if text[i] == "\n" else " ")
            i += 1
            continue
        if text.startswith("--", i):
            j = text.find("\n", i)
            j = len(text) if j < 0 else j
            out.append(" " * (j - i))
            i = j
            continue
        out.append(text[i])
        i += 1
    return "".join(out)


def main(argv):
    if len(argv) != 2 or argv[1] not in ("plain", "feasible"):
        print(__doc__, file=sys.stderr)
        return 2
    raw = open(argv[0]).read().splitlines()
    part, inside = [], False
    for n, line in enumerate(raw, 1):
        s = line.strip()
        if s == "-- BEGIN feasible":
            inside = True
            continue
        if s == "-- END feasible":
            inside = False
            continue
        if inside == (argv[1] == "feasible"):
            part.append((n, line))
    code = strip_comments("\n".join(l for _, l in part)).splitlines()
    findings = []
    for (n, _), line in zip(part, code):
        for lit in re.findall(r'"(?:[^"\\]|\\.)*"', line):
            if lit != '"scale"':
                findings.append(f"line {n}: string literal {lit}")
        for pat in (r"\.name\b", r"\bfind\?", r"\blookup\b", r"\bCandidate\b", r"\{\s*name\s*:="):
            if re.search(pat, line):
                findings.append(f"line {n}: {pat}")
    decls = []
    for idx, ((n, _), line) in enumerate(zip(part, code)):
        m = re.match(r"^\s*(?:def|theorem|abbrev)\s+(\S+)", line)
        if m:
            end = idx + 1
            while end < len(code) and code[end].strip() and not re.match(r"^\s*(def|theorem|abbrev|end|section|namespace)\b", code[end]):
                end += 1
            decls.append((m.group(1), n, end - idx))
    for name, n, count in decls:
        print(f"glue ({argv[1]}): {name}, line {n}, {count} lines")
    for f in findings:
        print(f"scan ({argv[1]}): {f}")
    print(f"scan ({argv[1]}): {len(findings)} findings in {len(part)} lines")
    return 1 if findings else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
