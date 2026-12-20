#!/usr/bin/env python3
"""Walk the imports of the library's modules (P10, P24-O, P24-F).

Usage:
  python3 -I tools/imports.py ROOT closure MODULE           the transitive imports, one per line
  python3 -I tools/imports.py ROOT direct MODULE            the direct imports
  python3 -I tools/imports.py ROOT none MODULE TARGET...    exit 1 if MODULE imports a TARGET
                                                            (transitively), 0 otherwise
  python3 -I tools/imports.py ROOT only-via MODULE VIA TARGET...
        exit 1 if a TARGET is in the closure of MODULE but not in that of VIA (nor VIA itself)

A module `Evidentc.A.B` is the file ROOT/Evidentc/A/B.lean, `Evident.A` is ROOT/std/Evident/A.lean;
other modules (Init, Lean, Std) are outside the walk.
"""
import re
import sys
from pathlib import Path


def path_of(root, mod):
    parts = mod.split(".")
    if parts[0] == "Evidentc":
        return root.joinpath(*parts).with_suffix(".lean")
    if parts[0] == "Evident":
        return (root / "std").joinpath(*parts).with_suffix(".lean")
    return None


def direct(root, mod):
    p = path_of(root, mod)
    if p is None or not p.exists():
        return []
    out = []
    for line in p.read_text().splitlines():
        m = re.match(r"^(?:public\s+)?import\s+(\S+)", line)
        if m:
            out.append(m.group(1))
        elif line.strip() and not line.startswith(("--", "/-", "module", "prelude")) and out:
            break
    return out


def closure(root, mod):
    seen, todo = set(), [mod]
    while todo:
        m = todo.pop()
        for d in direct(root, m):
            if d not in seen:
                seen.add(d)
                todo.append(d)
    return seen


def main(argv):
    if len(argv) < 3:
        print(__doc__, file=sys.stderr)
        return 2
    root, cmd, mod = Path(argv[0]), argv[1], argv[2]
    if cmd == "closure":
        for m in sorted(closure(root, mod)):
            print(m)
        return 0
    if cmd == "direct":
        for m in direct(root, mod):
            print(m)
        return 0
    if cmd == "none":
        hit = sorted(closure(root, mod) & set(argv[3:]))
        print(f"{mod} imports {hit if hit else 'none of'} {argv[3:]}")
        return 1 if hit else 0
    if cmd == "only-via":
        via, targets = argv[3], set(argv[4:])
        extra = (closure(root, mod) - closure(root, via) - {via}) & targets
        print(f"{mod}: imports of {sorted(targets)} not through {via}: {sorted(extra) or 'none'}")
        return 1 if extra else 0
    print(__doc__, file=sys.stderr)
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
