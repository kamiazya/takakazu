#!/usr/bin/env python3
"""The Python check of the experiment f32-array-program (H5, H8), independent of the Lean model.

Recomputes the outputs of R (the OKLab-shaped program with the stand-in root
sqrt(sqrt(x * sqrt(sqrt(x)))), written once from section 3.6 of PREREGISTRATION.md) and of the
naive complex division in IEEE 754 binary32 with round-to-nearest-even, and compares them with
the Lean vectors (`lake exe generate vectors`: lines `oklab r g b L a b` and `div a b c d re
im` in hexadecimal bits; `assoc` lines are skipped) bit for bit, a NaN with any NaN.

Each operation (+, -, *, /, sqrt) is computed in binary64 on binary32 operands, which is wide
enough for the result to round once to binary32, and is then rounded to binary32 with
`struct`. A finite binary64 value of magnitude at least 2^128 - 2^103 (the midpoint above the
largest finite binary32, which ties to infinity) becomes an infinity of its sign first, since
`struct.pack('f', ...)` raises on overflow. Division by zero and the square root of a negative
number are written out, since Python raises on them. Each decimal literal is rounded to the
nearest binary32 value, ties to even, with exact rational arithmetic.

Usage: check_vectors.py VECTORS. Exit code 0 when every output matches, 1 otherwise.
"""
import math
import struct
import sys
from fractions import Fraction

LIMIT = 2.0 ** 128 - 2.0 ** 103


def from_bits(w):
    return struct.unpack("<f", struct.pack("<I", w))[0]


def to_bits(x):
    if math.isnan(x):
        return 0x7FC00000
    return struct.unpack("<I", struct.pack("<f", x))[0]


def r32(x):
    """x (binary64) rounded to binary32, as a Python float."""
    if math.isnan(x) or math.isinf(x):
        return x
    if abs(x) >= LIMIT:
        return math.copysign(math.inf, x)
    return struct.unpack("<f", struct.pack("<f", x))[0]


def add(a, b):
    return r32(a + b)


def mul(a, b):
    return r32(a * b)


def sub(a, b):
    return r32(a - b)


def div(a, b):
    if b == 0.0:
        if math.isnan(a) or a == 0.0:
            return math.nan
        return math.copysign(math.inf, a) * math.copysign(1.0, b)
    return r32(a / b)


def sqrt(a):
    if math.isnan(a) or a < 0.0:
        return math.nan
    return r32(math.sqrt(a))  # sqrt(-0) is -0, sqrt(+inf) is +inf


def lit(m, e):
    """The binary32 value nearest to m / 10^e, ties to even."""
    q = Fraction(m, 10 ** e)
    w = to_bits(r32(float(q)))
    best = min((w - 1, w, w + 1), key=lambda c: (abs(Fraction(from_bits(c)) - q), c & 1))
    return from_bits(best)


def lin(k, x, y, z):
    c = [-lit(m, 10) if neg else lit(m, 10) for neg, m in k]
    return add(add(mul(c[0], x), mul(c[1], y)), mul(c[2], z))


M1 = [[(0, 4122214708), (0, 5363325363), (0, 514459929)],
      [(0, 2119034982), (0, 6806995451), (0, 1073969566)],
      [(0, 883024619), (0, 2817188376), (0, 6299787005)]]
M2 = [[(0, 2104542553), (0, 7936177850), (1, 40720468)],
      [(0, 19779984951), (1, 24285922050), (0, 4505937099)],
      [(0, 259040371), (0, 7827717662), (1, 8086757660)]]


def root(x):
    return sqrt(sqrt(mul(x, sqrt(sqrt(x)))))


def oklab(r, g, b):
    l, m, s = (lin(row, r, g, b) for row in M1)
    lr, mr, sr = root(l), root(m), root(s)
    return [lin(row, lr, mr, sr) for row in M2]


def divide(a, b, c, d):
    den = add(mul(c, c), mul(d, d))
    return [div(add(mul(a, c), mul(b, d)), den), div(sub(mul(b, c), mul(a, d)), den)]


def same(a, b):
    nan = lambda w: (w & 0x7F800000) == 0x7F800000 and (w & 0x7FFFFF) != 0
    return a == b or (nan(a) and nan(b))


def main():
    if len(sys.argv) != 2:
        print(__doc__.strip().splitlines()[-2], file=sys.stderr)
        return 2
    counts = {"oklab": 0, "div": 0}
    mismatched = 0
    with open(sys.argv[1]) as f:
        for line in f:
            words = line.split()
            kind, w = words[0], [int(s, 16) for s in words[1:]]
            if kind == "assoc":
                continue
            fn, n = {"oklab": (oklab, 3), "div": (divide, 4)}[kind]
            got = [to_bits(x) for x in fn(*(from_bits(x) for x in w[:n]))]
            counts[kind] += 1
            for g, want in zip(got, w[n:]):
                if not same(g, want):
                    mismatched += 1
                    print(f"mismatch: {line.strip()}: Python {g:08x}, Lean {want:08x}")
    print(f"Lean vectors equal to the Python implementation: {counts['oklab']} oklab lines and "
          f"{counts['div']} div lines, {mismatched} mismatched")
    return 1 if mismatched or not counts["oklab"] or not counts["div"] else 0


if __name__ == "__main__":
    sys.exit(main())
