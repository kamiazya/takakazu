#!/usr/bin/env python3
"""The independent oracle: the expected outcome of a / b and (a / b) / c on u32 inputs.

Written from the declared semantics with Python integers, not from the Lean definitions: a
division by a zero divisor fails with the name zeroDivisor and the dividend as its payload;
the operands are evaluated left to right and the first failure is the outcome; otherwise the
value is the floor quotient.

Usage: oracle.py (div | divdiv)
Prints one line per input: the inputs, then `ok VALUE` or `err zeroDivisor PAYLOAD`.
The inputs are every combination of EDGES, then pseudo-random words (a fixed linear
congruential generator), of which every fourth divisor is 0.
"""

import sys

EDGES = [0, 1, 2, 3, 7, 0x7FFFFFFF, 0x80000000, 0xFFFFFFFE, 0xFFFFFFFF]
RANDOM = 256


def words(count):
    x = 0x2545F491
    for _ in range(count):
        x = (x * 1103515245 + 12345) % 2**32
        yield x


def div(a, b):
    if b == 0:
        return ("err", a)
    return ("ok", a // b)


def divdiv(a, b, c):
    q = div(a, b)
    if q[0] == "err":
        return q
    return div(q[1], c)


def line(inputs, outcome):
    kind, word = outcome
    tag = "ok" if kind == "ok" else "err zeroDivisor"
    return " ".join(str(v) for v in inputs) + f" {tag} {word}"


def main():
    if len(sys.argv) != 2 or sys.argv[1] not in ("div", "divdiv"):
        sys.exit("usage: oracle.py (div | divdiv)")
    model = sys.argv[1]
    arity = 2 if model == "div" else 3
    f = div if model == "div" else divdiv
    inputs = [[]]
    for _ in range(arity):
        inputs = [xs + [e] for xs in inputs for e in EDGES]
    ws = list(words(RANDOM * arity))
    for i in range(RANDOM):
        xs = ws[i * arity:(i + 1) * arity]
        for k in range(1, arity):
            if (i + k) % 4 == 0:
                xs[k] = 0
        inputs.append(xs)
    for xs in inputs:
        print(line(xs, f(*xs)))


if __name__ == "__main__":
    main()
