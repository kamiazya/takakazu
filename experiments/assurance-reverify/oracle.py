#!/usr/bin/env python3
# Copied from experiments/assured-selection/oracle.py at d2e097d, unchanged below this line.
"""The oracle of the runs, written without reading the Lean development.

Usage: oracle.py TOLERANCE BELOW [POINT...] < lines

Reads lines `x y` from standard input: the outputs of a printed function. The model is
computed here, with Python integers: 7 * x // 10. Fails unless the lines are exactly the
inputs 0, 1, ..., BELOW - 1 and then each POINT, in that order, and every y differs from the
model's value by at most TOLERANCE (0 for an exact scenario).

Prints the number of inputs checked and the largest difference seen. Exit code 1 on the first
disagreement, with the input, the output and the model's value; 2 for wrong usage.
"""
import itertools
import sys


def model(x):
    return 7 * x // 10


def main(argv):
    try:
        tolerance, below, *points = [int(a) for a in argv[1:]]
    except ValueError:
        print(__doc__, file=sys.stderr)
        return 2
    expected = itertools.chain(range(below), points)
    count = 0
    worst = 0
    for line, x in itertools.zip_longest(sys.stdin, expected):
        if line is None or x is None:
            print(f"oracle: expected {below + len(points)} lines, the run gave another number",
                  file=sys.stderr)
            return 1
        got_x, got_y = (int(w) for w in line.split())
        if got_x != x:
            print(f"oracle: line {count + 1} is for the input {got_x}, expected {x}",
                  file=sys.stderr)
            return 1
        difference = abs(got_y - model(x))
        if difference > tolerance:
            print(f"oracle: scale({x}) = {got_y}, the model gives {model(x)}: difference "
                  f"{difference} is over {tolerance}", file=sys.stderr)
            return 1
        worst = max(worst, difference)
        count += 1
    print(f"oracle: {count} inputs agree within {tolerance}; largest difference {worst}")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
