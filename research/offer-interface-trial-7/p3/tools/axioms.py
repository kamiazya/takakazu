#!/usr/bin/env python3
"""Check the output of `#print axioms` against the bound of section 6.2, B2 (PREREGISTRATION.md).

Usage: python3 -I tools/axioms.py LOG

Reads the lines `'<name>' depends on axioms: [<a>, <b>, ...]` and
`'<name>' does not depend on any axioms` of LOG (Lean 4 v4.36.0's forms). Prints one line
`axioms: <name>: <axioms>` for each, and `FLAG <name>: <axiom>` for each axiom outside
`propext`, `Classical.choice` and `Quot.sound` (`sorryAx` included). Exit codes: 0 no flag,
1 at least one flag, 2 when LOG holds no such line or a line names a theorem twice.
"""
import re
import sys

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
DEP = re.compile(r"^'(.+)' depends on axioms: \[(.*)\]\s*$")
NONE = re.compile(r"^'(.+)' does not depend on any axioms\s*$")


def main(argv):
    if len(argv) != 1:
        print(__doc__, file=sys.stderr)
        return 2
    seen, flags = {}, 0
    for line in open(argv[0], encoding="utf-8", errors="replace"):
        line = line.rstrip("\n")
        m, n = DEP.match(line), NONE.match(line)
        if not (m or n):
            continue
        name = (m or n).group(1)
        axs = [a.strip() for a in m.group(2).split(",") if a.strip()] if m else []
        if name in seen:
            print(f"axioms: {name} printed twice", file=sys.stderr)
            return 2
        seen[name] = axs
        print(f"axioms: {name}: {', '.join(axs) if axs else '(none)'}")
        for a in axs:
            if a not in ALLOWED:
                print(f"FLAG {name}: {a}")
                flags += 1
    if not seen:
        print("axioms: no #print axioms line in the log", file=sys.stderr)
        return 2
    print(f"axioms: {len(seen)} theorems, {flags} flags")
    return 1 if flags else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
