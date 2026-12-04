#!/usr/bin/env python3
"""Check the vectors of experiments/posterize-f32 against an implementation in Python.

Usage: check_vectors.py VECTORS_FILE

VECTORS_FILE holds lines "x r" of decimal bit patterns, the output of `lake exe generate
vectors`: r is the value of the IR program trunc(clamp(x, 0, 1) * 4) * 0.25 (m = max(x, 0),
c = min(m, 1)) in IEEE 754 binary32 with round-to-nearest-even. This script recomputes r from
IEEE 754 with exact rational arithmetic (fractions.Fraction), independently of the Lean model:

* a < b (compareQuietLess) is false when either operand is a NaN and compares the values
  otherwise, so the two zeros are equal and -inf < x < +inf for every finite x;
* max(a, b) is b if a < b and a otherwise, and min(a, b) is b if b < a and a otherwise, the
  chosen operand unchanged;
* every multiplication of the program has an exact result (c is in [0, 1], and the integer part
  of 4c is 0 to 4), which is checked here, so no rounding is needed; the sign of a zero product
  is the exclusive or of the signs, and roundToIntegralTowardZero keeps the sign of its operand.

Exit code 0 if every vector agrees (NaN results compared as NaN), 1 otherwise, 2 on a usage or
input error.
"""
import sys
from fractions import Fraction

NAN = "nan"


def decode(bits):
    """(sign, value) for a finite or infinite pattern, value a Fraction or 'inf'; NAN for a NaN."""
    sign = bits >> 31
    e = (bits >> 23) & 0xFF
    t = bits & 0x7FFFFF
    if e == 255:
        return NAN if t else (sign, "inf")
    mag = Fraction(t, 2 ** 149) if e == 0 else Fraction(0x800000 + t, 2 ** 150) * 2 ** e
    return (sign, mag)


def encode(sign, mag):
    """The bit pattern of a finite value that is an f32 value, else None."""
    if mag == 0:
        return sign << 31
    for e in range(1, 255):
        m = mag * 2 ** 150 / 2 ** e
        if m.denominator == 1 and 0x800000 <= m < 0x1000000:
            return (sign << 31) | (e << 23) | (int(m) - 0x800000)
    m = mag * 2 ** 149
    if m.denominator == 1 and m < 0x800000:
        return (sign << 31) | int(m)
    return None


def num(v):
    """The value of a decoded number as a key of the order of IEEE 754 (infinities included)."""
    sign, mag = v
    if mag == "inf":
        return (-1 if sign else 1, 0)
    return (0, -mag if sign else mag)


def lt(a, b):
    if a == NAN or b == NAN:
        return False
    return num(a) < num(b)


ZERO = (0, Fraction(0))
ONE = (0, Fraction(1))


def mul_exact(a, b):
    """a * b for finite a and b whose product is an f32 value."""
    sign = a[0] ^ b[0]
    mag = a[1] * b[1]
    if encode(sign, mag) is None:
        raise ValueError("inexact product")
    return (sign, mag)


def posterize(x):
    m = ZERO if lt(x, ZERO) else x
    c = ONE if lt(ONE, m) else m
    if c == NAN:
        return NAN
    if c[1] == "inf":
        raise ValueError("c is infinite")
    p = mul_exact(c, (0, Fraction(4)))
    t = (p[0], Fraction(int(p[1])))  # toward zero: p[1] >= 0
    return mul_exact(t, (0, Fraction(1, 4)))


def main():
    if len(sys.argv) != 2:
        print(__doc__.split("\n\n")[1], file=sys.stderr)
        return 2
    total = bad = nans = negzero = 0
    with open(sys.argv[1]) as f:
        for line in f:
            fields = line.split()
            if len(fields) != 2:
                print(f"bad vector line: {line!r}", file=sys.stderr)
                return 2
            x, r = int(fields[0]), int(fields[1])
            want = posterize(decode(x))
            total += 1
            if want == NAN:
                ok = decode(r) == NAN
                nans += 1
            else:
                ok = encode(*want) == r
                negzero += want == (1, Fraction(0))
            if not ok:
                bad += 1
                print(f"mismatch: x={x:#010x} r={r:#010x}")
    if total == 0:
        print("no vectors", file=sys.stderr)
        return 2
    if bad:
        print(f"vectors that differ from the Python implementation: {bad} of {total}")
        return 1
    print(f"Lean vectors equal to the Python implementation: {total} ({nans} NaN, {negzero} -0)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
