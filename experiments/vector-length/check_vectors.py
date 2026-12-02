#!/usr/bin/env python3
"""Check the test vectors of the vector-length experiment against an implementation in Python.

The implementation is written from IEEE 754 binary32 with round-to-nearest-even, with exact
rational arithmetic (fractions.Fraction) and math.isqrt: each of x * x, y * y, their sum and
its square root is computed exactly and rounded once. It shares no code with the Lean model
(Evidentc.Binary32), which rounds through units of 2^-149 and its own integer square root.

Usage: check_vectors.py VECTORS SQRT_VECTORS
  VECTORS: lines "x y z" (decimal bit patterns) from `lake exe generate vectors`, where z is
  the IR program's value sqrt(x * x + y * y);
  SQRT_VECTORS: lines "x z" from `lake exe generate sqrt-vectors`, where z = Binary32.sqrt x.
Exit code 0 if every vector matches, 1 on a mismatch, 2 on a usage or input error.
"""
import math
import sys
from fractions import Fraction

NAN = 0x7FC00000
INF = 0x7F800000


def is_nan(b):
    return (b >> 23) & 0xFF == 0xFF and b & 0x7FFFFF != 0


def is_inf(b):
    return b & 0x7FFFFFFF == INF


def sign(b):
    return b >> 31


def value(b):
    """The value of a finite binary32 bit pattern, as a Fraction."""
    e = (b >> 23) & 0xFF
    f = b & 0x7FFFFF
    mag = Fraction(f, 2 ** 149) if e == 0 else Fraction(2 ** 23 + f, 2 ** 23) * Fraction(2) ** (e - 127)
    return -mag if sign(b) else mag


def floor_log2(q):
    """The integer e with 2^e <= q < 2^(e+1), for a Fraction q > 0."""
    e = q.numerator.bit_length() - q.denominator.bit_length()
    while Fraction(2) ** e > q:
        e -= 1
    while Fraction(2) ** (e + 1) <= q:
        e += 1
    return e


def round_half_even(q):
    n = math.floor(q)
    r = q - n
    if r > Fraction(1, 2) or (r == Fraction(1, 2) and n % 2 == 1):
        n += 1
    return n


def encode(neg, exp, m):
    """The bits of (-1)^neg * m * 2^(exp - 23), with 0 <= m <= 2^24 and exp >= -126."""
    if m == 2 ** 24:
        m, exp = 2 ** 23, exp + 1
    if exp > 127:
        return (neg << 31) | INF
    if m >= 2 ** 23:
        return (neg << 31) | ((exp + 127) << 23) | (m - 2 ** 23)
    return (neg << 31) | m


def round_rat(neg, q):
    """The binary32 value nearest to (-1)^neg * q, ties to even, for a Fraction q >= 0."""
    if q == 0:
        return neg << 31
    exp = max(floor_log2(q), -126)
    return encode(neg, exp, round_half_even(q / Fraction(2) ** (exp - 23)))


def mul(x, y):
    if is_nan(x) or is_nan(y):
        return NAN
    neg = sign(x) ^ sign(y)
    if is_inf(x) or is_inf(y):
        if value_or_inf_is_zero(x) or value_or_inf_is_zero(y):
            return NAN
        return (neg << 31) | INF
    return round_rat(neg, abs(value(x) * value(y)))


def value_or_inf_is_zero(b):
    return not is_inf(b) and b & 0x7FFFFFFF == 0


def add(x, y):
    if is_nan(x) or is_nan(y):
        return NAN
    if is_inf(x) and is_inf(y):
        return x if sign(x) == sign(y) else NAN
    if is_inf(x):
        return x
    if is_inf(y):
        return y
    s = value(x) + value(y)
    if s == 0:
        return (sign(x) & sign(y)) << 31
    return round_rat(1 if s < 0 else 0, abs(s))


def sqrt(x):
    """IEEE 754 squareRoot, rounded to nearest: the result exponent first, then the
    significand m = round(sqrt(N)) for N = x / 4^(exp - 23), from math.isqrt."""
    if is_nan(x):
        return NAN
    if x & 0x7FFFFFFF == 0:
        return x
    if sign(x):
        return NAN
    if is_inf(x):
        return x
    q = value(x)
    exp = floor_log2(q) // 2
    n = q / Fraction(4) ** (exp - 23)
    m = math.isqrt(math.floor(n))
    # sqrt(n) lies in [m, m + 1); round up when it exceeds m + 1/2. A tie would need
    # 4n = (2m + 1)^2, an odd square of more than 24 bits, which no binary32 value is.
    assert 4 * n != (2 * m + 1) ** 2
    if 4 * n > (2 * m + 1) ** 2:
        m += 1
    assert 2 ** 23 <= m <= 2 ** 24
    return encode(0, exp, m)


def same(a, b):
    return a == b or (is_nan(a) and is_nan(b))


def read(path, width):
    rows = []
    with open(path) as f:
        for line in f:
            parts = line.split()
            if len(parts) != width:
                print(f"{path}: expected {width} fields: {line!r}", file=sys.stderr)
                sys.exit(2)
            rows.append([int(p) for p in parts])
    if not rows:
        print(f"{path}: no vectors", file=sys.stderr)
        sys.exit(2)
    return rows


def main():
    if len(sys.argv) != 3:
        print(__doc__, file=sys.stderr)
        sys.exit(2)
    # Known values: 3-4-5, sqrt(2), the smallest subnormal and the largest finite value.
    assert length(0x40400000, 0x40800000) == 0x40A00000
    assert sqrt(0x40000000) == 0x3FB504F3
    assert sqrt(0x00000001) == 0x1A3504F3
    assert sqrt(0x7F7FFFFF) == 0x5F7FFFFF
    ok = 0
    for x, y, z in read(sys.argv[1], 3):
        want = length(x, y)
        if not same(want, z):
            print(f"mismatch: x={x:#010x} y={y:#010x}: Lean {z:#010x}, Python {want:#010x}")
            sys.exit(1)
        ok += 1
    print(f"Lean vectors equal to the Python implementation: {ok}")
    ok = 0
    for x, z in read(sys.argv[2], 2):
        want = sqrt(x)
        if not same(want, z):
            print(f"sqrt mismatch: x={x:#010x}: Lean {z:#010x}, Python {want:#010x}")
            sys.exit(1)
        ok += 1
    print(f"Lean sqrt vectors equal to the Python implementation: {ok}")


def length(x, y):
    return sqrt(add(mul(x, x), mul(y, y)))


if __name__ == "__main__":
    main()
