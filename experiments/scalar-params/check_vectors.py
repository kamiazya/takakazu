"""Check the Lean reference vectors of the wave step with run-time coefficients against a
direct Python implementation.

The implementation below is written from the description of the model (README.md), not from
the Lean model or the generated code. One step on an 8 x 8 grid of f32 cells, stored row by
row: for every interior cell k (row and column between 1 and 6),

    v'[k] = ((a * ((u[k-1] + u[k+1]) + (u[k-8] + u[k+8]))) + (b * u[k])) - (d * v[k])

where u is the current field, v the previous field, which v' replaces, and a, b, d the
parameter values of the vector. The border cells of v are not written, and u is not changed.
Each operation is rounded once to binary32 with round-to-nearest-even: it is computed in
binary64 and the result rounded to binary32 (struct's "f" format, which rounds with the C
conversion and fails only when the rounded value overflows, then the result is the infinity of
its sign). For +, - and * of binary32 operands this gives the correctly rounded binary32
result, since binary64 has more than 2 * 24 + 2 significant bits. NaN results are compared as
NaN (the payload is not modelled).

Usage: python3 check_vectors.py VECTORS_FILE. The first line is
"scalar-params side 8 sets S pairs P"; each further line holds the name of the parameter set,
a, b and d, the 64 cells of u, of v and of the result, as decimal bit patterns. Exit code 0 if
every check passed, 1 otherwise.
"""
import math
import struct
import sys

N = 8
CELLS = N * N


def f32(x):
    """x (a binary64 value) rounded to binary32 with round-to-nearest-even."""
    if not math.isfinite(x):
        return x
    try:
        return struct.unpack("<f", struct.pack("<f", x))[0]
    except OverflowError:
        return math.copysign(math.inf, x)


def value(b):
    return struct.unpack("<f", struct.pack("<I", b))[0]


def same(x, y):
    return (math.isnan(x) and math.isnan(y)) or (struct.pack("<f", x) == struct.pack("<f", y))


def step(a, b, d, u, v):
    out = list(v)
    for r in range(1, N - 1):
        for c in range(1, N - 1):
            k = r * N + c
            s = f32(f32(u[k - 1] + u[k + 1]) + f32(u[k - N] + u[k + N]))
            t = f32(f32(a * s) + f32(b * u[k]))
            out[k] = f32(t - f32(d * v[k]))
    return out


def main():
    if len(sys.argv) != 2:
        print("usage: check_vectors.py VECTORS_FILE", file=sys.stderr)
        return 2
    with open(sys.argv[1]) as fh:
        lines = fh.read().splitlines()
    head = lines[0].split()
    if len(head) != 7 or head[:3] != ["scalar-params", "side", str(N)]:
        print(f"bad header: {lines[0]}", file=sys.stderr)
        return 1
    failures = 0
    sets = set()
    nonfinite = set()
    for no, line in enumerate(lines[1:], start=2):
        fields = line.split()
        name, words = fields[0], list(map(int, fields[1:]))
        if len(words) != 3 + 3 * CELLS:
            print(f"line {no}: expected {3 + 3 * CELLS} words, got {len(words)}")
            failures += 1
            continue
        a, b, d = (value(w) for w in words[:3])
        sets.add(name)
        if not all(math.isfinite(x) for x in (a, b, d)):
            nonfinite.add(name)
        u = [value(w) for w in words[3:3 + CELLS]]
        v = [value(w) for w in words[3 + CELLS:3 + 2 * CELLS]]
        got = [value(w) for w in words[3 + 2 * CELLS:]]
        want = step(a, b, d, u, v)
        bad = [k for k in range(CELLS) if not same(got[k], want[k])]
        if bad:
            k = bad[0]
            print(f"mismatch: line {no}, set {name}, cell {k}: lean {got[k]!r}, python {want[k]!r}")
            failures += 1
    count = len(lines) - 1
    if failures:
        print(f"{failures} of {count} vectors failed")
        return 1
    print(f"Lean vectors equal to the Python implementation: {count} vectors, {len(sets)} parameter sets, "
          f"{len(nonfinite)} with a non-finite coefficient")
    return 0


if __name__ == "__main__":
    sys.exit(main())
