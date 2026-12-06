#!/usr/bin/env python3
"""Count the code lines of Lean files by the rule of section 8 of PREREGISTRATION.md.

Usage: count_lines.py FILE...
       count_lines.py --self-test

A line is a code line when it has a character other than whitespace after removing block
comments (`/- ... -/`, also `/-- ... -/` and `/-! ... -/`, nested) and line comments (`-- ...`).
Strings are not treated specially (the rule does not mention them). Prints one line
`<count> <file>` per file, in the order given.
"""

import sys


def code_lines(text):
    """The number of code lines of `text`."""
    count = 0
    depth = 0
    for line in text.split("\n"):
        kept = []
        i = 0
        while i < len(line):
            two = line[i:i + 2]
            if two == "/-":
                depth += 1
                i += 2
            elif depth > 0 and two == "-/":
                depth -= 1
                i += 2
            elif depth > 0:
                i += 1
            elif two == "--":
                break
            else:
                kept.append(line[i])
                i += 1
        if "".join(kept).strip():
            count += 1
    return count


def self_test():
    cases = [
        ("", 0),
        ("theorem a : True := trivial\n", 1),
        ("-- a comment\n  \n", 0),
        ("/-! doc\nmore -/\ndef x := 1 -- trailing\n", 1),
        ("/- outer /- inner -/ still -/ def y := 2\n", 1),
        ("/-- doc -/\n/- a\n/- b -/\nc -/\n", 0),
        ("def z := 3 /- c -/ + 4\n", 1),
    ]
    bad = [(t, n, code_lines(t)) for t, n in cases if code_lines(t) != n]
    for t, n, got in bad:
        print(f"self-test: {t!r}: expected {n}, got {got}", file=sys.stderr)
    return 1 if bad else 0


def main(args):
    if args == ["--self-test"]:
        return self_test()
    if not args or any(a.startswith("-") for a in args):
        print(__doc__.strip().split("\n\n")[1], file=sys.stderr)
        return 2
    for path in args:
        with open(path, encoding="utf-8") as f:
            print(f"{code_lines(f.read())} {path}")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
