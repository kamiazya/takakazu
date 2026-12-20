#!/usr/bin/env python3
"""The set of declarations that report an error in a build log (P26, P29, P32(d)).

Usage: python3 -I tools/errset.py LOG ROOT [--expect NAME ...]

Reads the `error: <file>:<line>:<col>: ...` lines of a `lake build` log, and for each finds the
declaration that encloses that line in ROOT/<file>: the nearest line above it, at the start of
a line, that declares (`theorem`, `lemma`, `def`, `abbrev`, `instance`, `structure`,
`inductive`, `example`, possibly after attributes and modifiers). The name is printed as it is
written there (`<command at FILE:LINE>` for a command without a name). Prints the set, sorted,
one per line, with the file. With --expect, compares the set of names with the names given and
exits 1 when they differ (0 when equal). An error without a file location is printed and
makes the comparison fail.
"""
import re
import sys
from pathlib import Path

ERR = re.compile(r"error: (?:\./)*([^\s:]+\.lean):(\d+):(\d+):")
DECL = re.compile(r"^(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|partial|unsafe)\s+)*"
                  r"(theorem|lemma|def|abbrev|instance|structure|inductive|example)\b\s*([^\s:({\[]*)")


def enclosing(root, file, line):
    lines = (root / file).read_text().splitlines()
    for i in range(min(line, len(lines)) - 1, -1, -1):
        m = DECL.match(lines[i])
        if m:
            name = m.group(2)
            if m.group(1) == "example" or not name:
                return f"<command at {file}:{i + 1}>"
            return name
    return f"<before any declaration at {file}:{line}>"


def main(argv):
    if len(argv) < 2:
        print(__doc__, file=sys.stderr)
        return 2
    log, root = Path(argv[0]), Path(argv[1])
    expect = None
    if len(argv) > 2:
        if argv[2] != "--expect":
            print(__doc__, file=sys.stderr)
            return 2
        expect = set(argv[3:])
    found, unlocated = {}, []
    for l in log.read_text(errors="replace").splitlines():
        if "error" not in l:
            continue
        m = ERR.search(l)
        if m:
            name = enclosing(root, m.group(1), int(m.group(2)))
            found.setdefault(name, m.group(1))
        elif re.search(r"(^|\s)error:", l) and "build failed" not in l.lower():
            unlocated.append(l.strip())
    for name in sorted(found):
        print(f"error set: {name} ({found[name]})")
    for u in unlocated:
        print(f"error without a location: {u}")
    print(f"error set: {len(found)} declarations")
    if expect is None:
        return 0
    got = set(found)
    if got == expect and not unlocated:
        print("error set: equal to the expected set")
        return 0
    for n in sorted(expect - got):
        print(f"error set: expected but absent: {n}")
    for n in sorted(got - expect):
        print(f"error set: present but not expected: {n}")
    return 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
