"""Check the Lean reference vectors of the wave step against a direct Python implementation.

The implementation below is written from the description of the model (README.md), not from
the Lean model or the generated code. One step on an n x n grid of f32 cells, stored row by
row: for every interior cell k (row and column between 1 and n - 2),

    u'[k] = ((A * ((u[k-1] + u[k+1]) + (u[k-n] + u[k+n]))) +/- (B * u[k])) -/+ (D * v[k])

where u is the current field, v the previous field, which u' replaces, and A, B and D are the
decimal literals of the header, each rounded to f32 (with the signs of the header: the term of
B is added unless B is negative, the term of D subtracted unless D is negative). The border
cells of v are not written. Each operation is rounded once to binary32 with
round-to-nearest-even: it is computed in binary64 and the result rounded to binary32. For +,
- and * of binary32 operands this gives the correctly rounded binary32 result, since binary64
has more than 2 * 24 + 2 significant bits (double rounding is innocuous then); a decimal
literal is converted to binary32 by Python's correctly rounded decimal conversion through
binary64, checked against the exact rational below.

It also checks that every value is finite.

Usage: python3 check_vectors.py VECTORS_FILE. The first line is
"params n Am Ae Bneg Bm Be Dneg Dm De" (a literal is Xm / 10^Xe); each further line holds the
n * n cells of u, of v and of the result, as decimal bit patterns. Exit code 0 if every check
passed, 1 otherwise.
"""
import math
import struct
import sys
from fractions import Fraction


def f32(x):
    """x (a binary64 value) rounded to binary32 with round-to-nearest-even."""
    return struct.unpack("<f", struct.pack("<f", x))[0]


def bits(x):
    return struct.unpack("<I", struct.pack("<f", x))[0]


def value(b):
    return struct.unpack("<f", struct.pack("<I", b))[0]


def literal(m, e):
    """The binary32 value nearest to m / 10^e (ties to even), checked against the exact rational:
    neither neighbour of the result is nearer, and on a tie the result has an even significand."""
    q = Fraction(m, 10**e)
    x = f32(float(q))
    if not (math.isfinite(x) and x > 0):
        raise SystemExit(f"literal {m}/10^{e} is not a positive finite f32")
    for y in (value(bits(x) - 1), value(bits(x) + 1)):
        dx, dy = abs(Fraction(x) - q), abs(Fraction(y) - q)
        if dy < dx or (dy == dx and bits(x) % 2 == 1):
            raise SystemExit(f"literal {m}/10^{e}: {y} is nearer than {x}")
    return x


def step(n, a, b, bneg, d, dneg, u, v):
    out = list(v)
    for r in range(1, n - 1):
        for c in range(1, n - 1):
            k = r * n + c
            s = f32(f32(u[k - 1] + u[k + 1]) + f32(u[k - n] + u[k + n]))
            t = f32(a * s)
            bc = f32(b * u[k])
            t = f32(t - bc) if bneg else f32(t + bc)
            dp = f32(d * v[k])
            t = f32(t + dp) if dneg else f32(t - dp)
            out[k] = t
    return out


def main():
    if len(sys.argv) != 2:
        print("usage: check_vectors.py VECTORS_FILE", file=sys.stderr)
        return 2
    with open(sys.argv[1]) as fh:
        lines = fh.read().splitlines()
    head = lines[0].split()
    if len(head) != 10 or head[0] != "params":
        print(f"bad header: {lines[0]}", file=sys.stderr)
        return 1
    n, am, ae, bneg, bm, be, dneg, dm, de = map(int, head[1:])
    a, b, d = literal(am, ae), literal(bm, be), literal(dm, de)
    cells = n * n
    failures = 0
    for no, line in enumerate(lines[1:], start=2):
        words = list(map(int, line.split()))
        if len(words) != 3 * cells:
            print(f"line {no}: expected {3 * cells} words, got {len(words)}")
            failures += 1
            continue
        u = [value(w) for w in words[:cells]]
        v = [value(w) for w in words[cells:2 * cells]]
        got = words[2 * cells:]
        want = [bits(x) for x in step(n, a, b, bneg == 1, d, dneg == 1, u, v)]
        if any(not math.isfinite(value(w)) for w in words):
            print(f"line {no}: a value is not finite")
            failures += 1
        if got != want:
            k = next(i for i in range(cells) if got[i] != want[i])
            print(f"line {no}: cell {k}: lean {got[k]:#010x}, python {want[k]:#010x}")
            failures += 1
    count = len(lines) - 1
    if failures:
        print(f"{failures} of {count} vectors failed")
        return 1
    print(f"all {count} vectors equal to the Python implementation, bit for bit")
    return 0


if __name__ == "__main__":
    sys.exit(main())
