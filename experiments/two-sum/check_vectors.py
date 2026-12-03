#!/usr/bin/env python3
"""Check the vectors of `lake exe generate vectors` of experiments/two-sum against an
implementation in Python with exact rational arithmetic, written from IEEE 754.

Each line of the vectors is `a b s fast two p fma dekker`: the bit patterns (as decimal u32)
of the operands, of s = a + b, of the error terms of FastTwoSum and TwoSum, of p = a * b, of
fma(a, b, -p) and of Dekker's TwoProd error term. This script computes each of them again with
binary32 round-to-nearest-even (ties to even, gradual underflow, overflow to infinity), the
special values of IEEE 754 § 7.2 and the zero signs of § 6.3, and compares the bits (every NaN
as a NaN). It then checks the exact relations a + b = s + e and a * b = p + e, as rationals, on
the pairs that meet the hypotheses of the Lean theorems TwoSum.twoSum_exact,
TwoSum.fastTwoSum_exact and TwoSum.twoProd_exact, and counts the pairs where FastTwoSum's
relation fails without its precondition |b| <= |a| (a negative control: it must be nonzero).

Usage: python3 check_vectors.py VECTORS
Exit code 0 when every vector equals the implementation and every relation holds.
"""
import sys
from fractions import Fraction

NAN = 0x7FC00000
UNIT = Fraction(1, 2**149)


def is_nan(x):
    return (x >> 23) & 0xFF == 0xFF and x & 0x7FFFFF != 0


def is_inf(x):
    return (x >> 23) & 0xFF == 0xFF and x & 0x7FFFFF == 0


def sign(x):
    return x >> 31


def units(x):
    """The magnitude of a finite value in units of 2^-149."""
    e, t = (x >> 23) & 0xFF, x & 0x7FFFFF
    return t if e == 0 else (t | 0x800000) << (e - 1)


def value(x):
    """The exact value of a finite value, a Fraction."""
    u = units(x)
    return Fraction(-u if sign(x) else u) * UNIT


def round_rne(q, neg):
    """The binary32 bits nearest to the value q (a Fraction), ties to even, with the sign neg
    for a zero result; infinity when the rounded magnitude is 2^128 or more."""
    if q != 0:
        neg = q < 0
    t = abs(q) / UNIT  # magnitude in units of 2^-149
    if t == 0:
        return 0x80000000 if neg else 0
    s = max(0, (t.numerator // t.denominator).bit_length() - 24)  # log2(t) - 23, at least 0
    y = t / 2**s
    m = y.numerator // y.denominator
    r = y - m
    if r > Fraction(1, 2) or (r == Fraction(1, 2) and m % 2 == 1):
        m += 1
    mag = s * 2**23 + m  # the encoding: biased exponent s (+1 above 2^23), trailing significand
    if mag >= 0x7F800000:
        mag = 0x7F800000
    return mag | (0x80000000 if neg else 0)


def neg(x):
    return x ^ 0x80000000


def add(x, y):
    if is_nan(x) or is_nan(y):
        return NAN
    if is_inf(x):
        return NAN if is_inf(y) and sign(x) != sign(y) else x
    if is_inf(y):
        return y
    q = value(x) + value(y)
    if q == 0:
        return 0x80000000 if sign(x) and sign(y) else 0
    return round_rne(q, False)


def sub(x, y):
    return add(x, neg(y))


def is_zero(x):
    return x & 0x7FFFFFFF == 0


def mul(x, y):
    if is_nan(x) or is_nan(y):
        return NAN
    s = sign(x) != sign(y)
    if is_inf(x) or is_inf(y):
        return NAN if is_zero(x) or is_zero(y) else (0xFF800000 if s else 0x7F800000)
    return round_rne(value(x) * value(y), s)


def fma(x, y, z):
    if is_nan(x) or is_nan(y) or is_nan(z):
        return NAN
    ps = sign(x) != sign(y)
    if is_inf(x) or is_inf(y):
        if is_zero(x) or is_zero(y):
            return NAN
        if is_inf(z) and bool(sign(z)) != ps:
            return NAN
        return 0xFF800000 if ps else 0x7F800000
    if is_inf(z):
        return z
    q = value(x) * value(y) + value(z)
    if q == 0:
        return 0x80000000 if ps and sign(z) else 0
    return round_rne(q, False)


def dekker(a, b):
    c = round_rne(Fraction(4097), False)
    ca = mul(c, a)
    ah = sub(ca, sub(ca, a))
    al = sub(a, ah)
    cb = mul(c, b)
    bh = sub(cb, sub(cb, b))
    bl = sub(b, bh)
    p = mul(a, b)
    return add(add(add(sub(mul(ah, bh), p), mul(ah, bl)), mul(al, bh)), mul(al, bl))


def finite(x):
    return (x >> 23) & 0xFF != 0xFF


def ulp_exp(n):
    return max(0, n.bit_length() - 1 - 23) if n else 0


def same(x, y):
    return (is_nan(x) and is_nan(y)) or x == y


def main():
    if len(sys.argv) != 2:
        print(__doc__, file=sys.stderr)
        return 2
    ok = True
    n = two_h = fast_h = prod_h = fast_bad = 0
    for line in open(sys.argv[1]):
        a, b, s, fast, two, p, fm, dk = (int(w) for w in line.split())
        n += 1
        ss = add(a, b)
        z = sub(ss, a)
        efast = sub(b, z)
        ap = sub(ss, b)
        bp = sub(ss, ap)
        etwo = add(sub(a, ap), sub(b, bp))
        pp = mul(a, b)
        efma = fma(a, b, neg(pp))
        edk = dekker(a, b)
        got = (s, fast, two, p, fm, dk)
        want = (ss, efast, etwo, pp, efma, edk)
        if not all(same(g, w) for g, w in zip(got, want)):
            print(f"mismatch: a={a:#010x} b={b:#010x} lean={[hex(g) for g in got]} "
                  f"python={[hex(w) for w in want]}")
            ok = False
            continue
        fin = finite(a) and finite(b) and finite(ss)
        exact_sum = lambda e: finite(e) and value(a) + value(b) == value(ss) + value(e)
        if fin and finite(ap):
            two_h += 1
            if not exact_sum(etwo):
                print(f"two_sum relation fails: a={a:#010x} b={b:#010x}")
                ok = False
        if fin and units(b) <= units(a):
            fast_h += 1
            if not exact_sum(efast):
                print(f"fast_two_sum relation fails: a={a:#010x} b={b:#010x}")
                ok = False
        if fin and units(b) > units(a) and not exact_sum(efast):
            fast_bad += 1
        if (finite(a) and finite(b) and finite(pp)
                and ulp_exp(units(a)) + ulp_exp(units(b)) >= 149):
            prod_h += 1
            if not (finite(efma) and value(a) * value(b) == value(pp) + value(efma)):
                print(f"two_prod relation fails: a={a:#010x} b={b:#010x}")
                ok = False
    if fast_bad == 0:
        print("negative control: FastTwoSum never failed with |a| < |b|")
        ok = False
    print(f"Lean vectors equal to the Python implementation: {n}")
    print(f"two_sum_exact hypotheses: {two_h} pairs, relation exact on each")
    print(f"fast_two_sum_exact hypotheses: {fast_h} pairs, relation exact on each")
    print(f"two_prod_fma_exact hypotheses: {prod_h} pairs, relation exact on each")
    print(f"FastTwoSum with |a| < |b| (negative control): relation fails on {fast_bad} pairs")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
