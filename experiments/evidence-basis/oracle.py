#!/usr/bin/env python3
# SPDX-License-Identifier: MIT OR Apache-2.0
"""The oracle of the runs, written without reading the Lean development.

Usage: oracle.py COUNT BELOW [POINT...] < lines

Reads lines `x y` from standard input: the outputs of the printed function. The model is
computed here, with Python integers: 7 * x // 10. Fails unless the lines are exactly the inputs
0, 1, ..., BELOW - 1 and then each POINT, in that order, their number is COUNT (the count that
the measurement record states), and every y is the model's value.

Exit code 1 on the first disagreement, with the input, the output and the model's value; 2 for
wrong usage.
"""
import itertools
import sys


def model(x):
    return 7 * x // 10


def main(argv):
    try:
        count, below, *points = [int(a) for a in argv[1:]]
    except ValueError:
        print(__doc__, file=sys.stderr)
        return 2
    if below + len(points) != count:
        print(f"oracle: the record states {count} inputs, its inputs are {below + len(points)}",
              file=sys.stderr)
        return 1
    seen = 0
    for line, x in itertools.zip_longest(sys.stdin, itertools.chain(range(below), points)):
        if line is None or x is None:
            print(f"oracle: expected {count} lines, the run gave another number", file=sys.stderr)
            return 1
        got_x, got_y = (int(w) for w in line.split())
        if got_x != x:
            print(f"oracle: line {seen + 1} is for the input {got_x}, expected {x}", file=sys.stderr)
            return 1
        if got_y != model(x):
            print(f"oracle: scale({x}) = {got_y}, the model gives {model(x)}", file=sys.stderr)
            return 1
        seen += 1
    print(f"oracle: {seen} inputs agree exactly")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
