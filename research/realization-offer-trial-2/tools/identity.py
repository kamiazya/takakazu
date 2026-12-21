#!/usr/bin/env python3
"""The identity check of `profileM6`, `profileM7`, `profileM8` (PREREGISTRATION.md, Scratch
controls, "Identity check (fixed now)").

Usage: python3 -I tools/identity.py OfferTrial/T5S.lean

For each `def profileMk`, takes the text after its first `:=` up to the end of the definition
(the first blank line), strips leading and trailing white space, and compares it byte for byte
with the replacement of Lk in the preregistration's table, with its two leading spaces removed.
Prints one PASS or FAIL line per k; exits 1 when one differs or is absent.
"""
import re
import sys
from pathlib import Path

# The replacements of the table of "Library mutations at E", as written there.
REPLACEMENT = {
    6: "  p.map (retarget c.subject)",
    7: "  p.map (retarget c.subject) ++ c.own",
    8: "  c.own.map (retarget c.subject) ++ p.map (retarget c.subject)",
}


def body(text, k):
    m = re.search(rf"^def profileM{k}\b", text, re.M)
    if not m:
        return None
    rest = text[m.start():]
    end = rest.find("\n\n")
    definition = rest if end < 0 else rest[:end]
    i = definition.find(":=")
    return None if i < 0 else definition[i + 2:].strip()


def main(argv):
    if len(argv) != 1:
        print(__doc__, file=sys.stderr)
        return 2
    text = Path(argv[0]).read_text()
    ok = True
    for k, rep in REPLACEMENT.items():
        want = rep[2:]
        got = body(text, k)
        if got == want:
            print(f"PASS identity check of profileM{k}: {got!r}")
        else:
            ok = False
            print(f"FAIL identity check of profileM{k}: body {got!r}, replacement {want!r} "
                  f"(every control built on profileM{k} is incomplete)")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
