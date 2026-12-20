#!/usr/bin/env python3
"""Test harness, not part of the product: an oracle for scale(x) = floor(7 * x / 10).

Written from the mathematical statement of the model alone, with Python integers (no
wrapping, no fixed width), not from the Lean development or the generated code.

Usage: oracle.py RUN [--variant eight|off-at-max]

RUN has one line per input, `x direct(x) split(x)`, for x = 0, 1, ..., 65536 in order. The
inputs of the need are 0..=65535; 65536 is the boundary just above, outside the need, and is
reported, not judged.

Prints, for each function, the number of inputs of the need with the oracle's value, and the
value at 65536. Exit code 0 when every line is present and in order and both functions agree
with the oracle on every input of the need; 1 otherwise.

--variant is for the negative controls (NC1) only: `eight` computes floor(8 * x / 10), and
`off-at-max` adds 1 to the oracle's value at x = 65535. Each must make the run fail.
"""

import sys

NEED = 65536  # inputs 0..=65535
BOUNDARY = 65536


def oracle(x, variant):
    if variant == "eight":
        return 8 * x // 10
    value = 7 * x // 10
    if variant == "off-at-max" and x == NEED - 1:
        value += 1
    return value


def main(argv):
    variant = None
    args = list(argv)
    if "--variant" in args:
        i = args.index("--variant")
        variant = args[i + 1]
        del args[i:i + 2]
        if variant not in ("eight", "off-at-max"):
            print(f"unknown variant: {variant}", file=sys.stderr)
            return 2
    if len(args) != 1:
        print(__doc__, file=sys.stderr)
        return 2
    with open(args[0], encoding="ascii") as f:
        lines = f.read().splitlines()
    ok = True
    if len(lines) != BOUNDARY + 1:
        print(f"lines: {len(lines)}, expected {BOUNDARY + 1}")
        ok = False
    agree = {"direct": 0, "split": 0}
    shown = {"direct": 0, "split": 0}
    at_boundary = {}
    for x, line in enumerate(lines):
        parts = line.split()
        if len(parts) != 3 or not all(p.isdigit() for p in parts) or int(parts[0]) != x:
            print(f"line {x + 1}: not `{x} <direct> <split>`: {line!r}")
            ok = False
            break
        for name, text in zip(("direct", "split"), parts[1:]):
            value = int(text)
            if x == BOUNDARY:
                at_boundary[name] = value
            elif value == oracle(x, variant):
                agree[name] += 1
            elif shown[name] < 5:
                shown[name] += 1
                print(f"{name}: x = {x}: {value}, oracle {oracle(x, variant)}")
    for name in ("direct", "split"):
        print(f"{name}: {agree[name]} of {NEED} inputs of the need equal the oracle")
        if agree[name] != NEED:
            ok = False
    want = 7 * BOUNDARY // 10
    for name in ("direct", "split"):
        got = at_boundary.get(name)
        note = "equal" if got == want else "differs (outside the need: a finding)"
        print(f"{name}: at {BOUNDARY} (outside the need): {got}, floor(7*{BOUNDARY}/10) = {want}, {note}")
    print("oracle: PASS" if ok else "oracle: FAIL")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
