#!/usr/bin/env python3
"""The identity check of the wrappers (PREREGISTRATION.md, Mutations: "Each wrapper passes trial
5's text identity check of its body against the replacement, with the two leading spaces
removed"). Trial 5's `tools/identity.py`, with the wrappers of trial 6 added.

Usage: python3 -I tools/identity.py T5S.lean T6.lean

For each `def profile<k>` (`profileM6`, `profileM7`, `profileM8` in trial 5's `T5S.lean`;
`profileK1`, `profileK2`, `profileK3`, `profileX1` in `T6.lean`), takes the text after its first
`:=` up to the end of the definition (the first blank line), strips leading and trailing white
space, and compares it byte for byte with the replacement of the mutation's table, with its two
leading spaces removed (for X1, the body the preregistration gives). Prints one PASS or FAIL
line per wrapper; exits 1 when one differs or is absent.
"""
import re
import sys
from pathlib import Path

# (file index, wrapper, text as written in the preregistration)
REPLACEMENT = [
    (0, "M6", "  p.map (retarget c.subject)"),
    (0, "M7", "  p.map (retarget c.subject) ++ c.own"),
    (0, "M8", "  c.own.map (retarget c.subject) ++ p.map (retarget c.subject)"),
    (1, "K1", "  c.own.reverse ++ p.map (retarget c.subject)"),
    (1, "K2", "  (c.own.filter (\u00b7.subject.isSome)) ++ p.map (retarget c.subject)"),
    (1, "K3", "  c.own ++ c.own ++ p.map (retarget c.subject)"),
    (1, "X1", "  c.own ++ (p.map (retarget c.subject)).reverse"),
]


def body(text, k):
    m = re.search(rf"^def profile{k}\b", text, re.M)
    if not m:
        return None
    rest = text[m.start():]
    end = rest.find("\n\n")
    definition = rest if end < 0 else rest[:end]
    i = definition.find(":=")
    return None if i < 0 else definition[i + 2:].strip()


def main(argv):
    if len(argv) != 2:
        print(__doc__, file=sys.stderr)
        return 2
    texts = [Path(a).read_text() for a in argv]
    ok = True
    for f, k, rep in REPLACEMENT:
        want = rep[2:]
        got = body(texts[f], k)
        if got == want:
            print(f"PASS identity check of profile{k}: {got!r}")
        else:
            ok = False
            print(f"FAIL identity check of profile{k}: body {got!r}, replacement {want!r} "
                  f"(every control built on profile{k} is incomplete)")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
