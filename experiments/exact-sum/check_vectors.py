#!/usr/bin/env python3
"""Check the test vectors of the exact-sum experiment against an implementation in Python.

The implementation is written from IEEE 754 binary32 (sign, 8-bit biased exponent, 23-bit
trailing significand) and the policy of the experiment, with Python integers: the exact sum of
the finite inputs is computed as a fraction with denominator 2^149, rounded once to nearest,
ties to even, by comparing twice the remainder with the spacing, and the ten words are the sum
modulo 2^320. It shares no code with the Lean model (ExactSum, Evidentc.Binary32), which
rounds through Binary32.roundMag and the round and sticky bits.

Usage: check_vectors.py VECTORS
  VECTORS: lines "n x1 .. xn = w0 .. w9 flags result" from `lake exe generate vectors`
  (n decimal, the rest hexadecimal).
Exit code 0 if every vector matches, 1 on a mismatch, 2 on a usage or input error.
"""
import sys
from fractions import Fraction

NAN = 0x7FC00000
INF = 0x7F800000
NEG_ZERO = 0x80000000


def decode(x):
    """The kind and the exact value of a bit pattern: ('nan',), ('inf', sign) or
    ('finite', Fraction)."""
    sign = x >> 31
    e = (x >> 23) & 0xFF
    t = x & 0x7FFFFF
    if e == 0xFF:
        return ("nan",) if t else ("inf", sign)
    if e == 0:
        v = Fraction(t, 2 ** 149)
    else:
        v = Fraction(2 ** 23 + t, 2 ** 23) * Fraction(2) ** (e - 127)
    return ("finite", -v if sign else v)


def round_f32(v):
    """The bits of the binary32 value nearest to the nonzero rational v, ties to even."""
    sign = 1 if v < 0 else 0
    a = abs(v)
    # The exponent of the spacing: 2^(e - 23) for 2^e <= a < 2^(e + 1), at least 2^-149.
    e = a.numerator.bit_length() - a.denominator.bit_length()
    if Fraction(2) ** e > a:
        e -= 1
    q = max(e, -126) - 23
    spacing = Fraction(2) ** q
    m, r = divmod(a, spacing)
    m = int(m)
    if 2 * r > spacing or (2 * r == spacing and m % 2 == 1):
        m += 1
    value = m * spacing
    if value >= Fraction(2) ** 128:
        return (sign << 31) | INF
    # Encode m * 2^q.
    if m < 2 ** 23:
        mag = m  # subnormal (q = -149)
    else:
        if m == 2 ** 24:
            m //= 2
            q += 1
        mag = ((q + 149 + 1) << 23) | (m - 2 ** 23)
    return (sign << 31) | mag


def policy(xs):
    kinds = [decode(x) for x in xs]
    pos = any(k == ("inf", 0) for k in kinds)
    neg = any(k == ("inf", 1) for k in kinds)
    if any(k[0] == "nan" for k in kinds) or (pos and neg):
        return NAN
    if pos:
        return INF
    if neg:
        return 0x80000000 | INF
    s = sum((k[1] for k in kinds), Fraction(0))
    if s == 0:
        return NEG_ZERO if xs and all(x == NEG_ZERO for x in xs) else 0
    return round_f32(s)


def accumulator(xs):
    """The ten words (two's complement of the exact sum in units of 2^-149, modulo 2^320) and
    the flags."""
    s = 0
    flags = 0
    for x in xs:
        k = decode(x)
        if k[0] == "nan":
            flags |= 1
        elif k[0] == "inf":
            flags |= 4 if k[1] else 2
        else:
            units = k[1] * 2 ** 149
            assert units.denominator == 1
            s += units.numerator
        flags |= 8
        if x != NEG_ZERO:
            flags |= 16
    w = s % 2 ** 320
    return [(w >> (32 * i)) & 0xFFFFFFFF for i in range(10)], flags


def main():
    if len(sys.argv) != 2:
        print(__doc__, file=sys.stderr)
        return 2
    count = 0
    bad = 0
    with open(sys.argv[1]) as f:
        for line in f:
            left, right = line.split("=")
            ws = left.split()
            n = int(ws[0])
            xs = [int(w, 16) for w in ws[1:]]
            if len(xs) != n:
                print(f"input error: {line.strip()[:80]}", file=sys.stderr)
                return 2
            out = [int(w, 16) for w in right.split()]
            if len(out) != 12:
                print(f"input error: {line.strip()[:80]}", file=sys.stderr)
                return 2
            words, flags = accumulator(xs)
            want = words + [flags, policy(xs)]
            count += 1
            if out != want:
                bad += 1
                if bad <= 5:
                    print(f"mismatch on {n} inputs {ws[1:4]}...: vector {out}, Python {want}")
    if bad:
        print(f"{bad} of {count} vectors differ from the Python implementation")
        return 1
    print(f"Lean vectors equal to the Python implementation: {count}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
