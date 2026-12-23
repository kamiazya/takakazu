#!/usr/bin/env python3
"""Trial 7 copy of trial 4's tools/shards.py (ef8c9b6), names with `'` read.

Read axiom reports: the shards of tests/library/axioms/ and the output of `#print axioms`.

Usage:
  python3 -I tools/shards.py count FILE [EXPECTED]   theorems in a shard or an output
  python3 -I tools/shards.py names FILE              their names, one per line

A report is `'<name>' depends on axioms: [a, b, ...]` (the list may wrap over lines) or
`'<name>' does not depend on any axioms`. A name has no white space and may contain `'`
(Lean names such as `foo'`); it ends at the `'` before the first space. `count` prints the
number of reports and every
theorem that depends on an axiom other than propext, Classical.choice and Quot.sound, and
exits 1 when there is such a theorem, when a report is malformed, or when EXPECTED is given and
differs from the number.
"""
import re
import sys

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
REPORT = re.compile(r"'(\S+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",
                    re.S)


def reports(text):
    # Join wrapped lines: a report starts at a line beginning with a quote.
    joined = re.sub(r"\n(?!')", " ", text.strip())
    out = []
    for chunk in joined.split("\n"):
        if not chunk.strip():
            continue
        m = REPORT.fullmatch(chunk.strip())
        if not m:
            raise ValueError(f"malformed report: {chunk[:120]}")
        axioms = [a.strip() for a in (m.group(2) or "").split(",") if a.strip()]
        out.append((m.group(1), axioms))
    return out


def main(argv):
    if len(argv) not in (2, 3) or argv[0] not in ("count", "names"):
        print(__doc__, file=sys.stderr)
        return 2
    try:
        rs = reports(open(argv[1]).read())
    except ValueError as e:
        print(f"shards: {e}", file=sys.stderr)
        return 1
    if argv[0] == "names":
        for n, _ in rs:
            print(n)
        return 0
    bad = [(n, a) for n, a in rs if not set(a) <= ALLOWED]
    print(f"{argv[1]}: {len(rs)} theorems; {len(bad)} with another axiom")
    for n, a in bad:
        print(f"  another axiom: {n}: {a}")
    status = 1 if bad else 0
    if len(argv) == 3 and len(rs) != int(argv[2]):
        print(f"  expected {argv[2]} theorems, found {len(rs)}")
        status = 1
    return status


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
