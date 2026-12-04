#!/usr/bin/env python3
"""Compare the lines of `lake exe generate examples` with values computed here.

Usage: check_examples.py EXAMPLES

Each line is `NAME ARGS = VALUE`:

  rne K N = V             N rounded to the nearest multiple of 2^K, ties to the even multiple
  trunc K N = V           N truncated to a multiple of 2^K
  rne_rne J K N = V       rne K of rne J of N
  trunc_trunc J K N = V   trunc K of trunc J of N

The values are computed with Python's `round` on `fractions.Fraction`, which rounds a tie to
the even integer, and with integer floor division: neither is the formula of the Lean model
(a quotient, a remainder and the tie rule `Conversions.rneUp`).

Prints one line for every mismatch, `line L: NAME(ARGS): examples V, Python W`, and then
`Lean examples compared with Python: N, M mismatches`. Exit code 0 when M is 0, 1 when a
line differs, 2 for a line that cannot be read or an empty file.
"""

import sys
from fractions import Fraction


def rne(k, n):
    return round(Fraction(n, 2**k)) * 2**k


def trunc(k, n):
    return n // 2**k * 2**k


FUNCTIONS = {
    "rne": (2, rne),
    "trunc": (2, trunc),
    "rne_rne": (3, lambda j, k, n: rne(k, rne(j, n))),
    "trunc_trunc": (3, lambda j, k, n: trunc(k, trunc(j, n))),
}


def main(argv):
    if len(argv) != 2:
        print(__doc__, file=sys.stderr)
        return 2
    count = mismatches = 0
    with open(argv[1], encoding="utf-8") as f:
        for number, line in enumerate(f, 1):
            words = line.split()
            if not words or words[0] not in FUNCTIONS:
                print(f"line {number}: cannot read: {line.rstrip()}", file=sys.stderr)
                return 2
            arity, function = FUNCTIONS[words[0]]
            if len(words) != arity + 3 or words[arity + 1] != "=":
                print(f"line {number}: cannot read: {line.rstrip()}", file=sys.stderr)
                return 2
            try:
                args = [int(w) for w in words[1 : arity + 1]]
                value = int(words[arity + 2])
            except ValueError:
                print(f"line {number}: cannot read: {line.rstrip()}", file=sys.stderr)
                return 2
            want = function(*args)
            count += 1
            if value != want:
                mismatches += 1
                shown = ", ".join(str(a) for a in args)
                print(f"line {number}: {words[0]}({shown}): examples {value}, Python {want}")
    if count == 0:
        print("no example lines", file=sys.stderr)
        return 2
    print(f"Lean examples compared with Python: {count}, {mismatches} mismatches")
    return 1 if mismatches else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
