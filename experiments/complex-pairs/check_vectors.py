#!/usr/bin/env python3
"""Check the vectors of `lake exe generate vectors` of experiments/complex-pairs against an
implementation in Python with exact rational arithmetic, written from IEEE 754.

Each line of the vectors is sixteen bit patterns (decimal u32): the operands `a b c d` of
z = (a, b) and w = (c, d), then the real and the imaginary part of the sum, the product, the
textbook quotient, the two branches of Smith's algorithm and Smith's quotient. This script
computes the twelve result words again with binary32 round-to-nearest-even (ties to even,
gradual underflow, overflow to infinity), the special values of IEEE 754 § 7.2, the zero signs
of § 6.3 and the comparison of magnitudes (false on a NaN), on fractions.Fraction, and compares
the bits (every NaN as a NaN). It shares no code with the Lean definitions.

It then checks, exactly in rationals, the bounds of the Lean theorems on every line that meets
their hypotheses (u = 2^-24, T = 2^128 - 2^103):

* ComplexPairs.add_error: a, b, c, d finite, |a + c| < T and |b + d| < T; each component of
  the sum is finite and within u * |s| of its exact sum s.
* ComplexPairs.mul_error_underflow: a, b, c, d finite, |a*c| + |b*d| <= 2^127 and
  |a*d| + |b*c| <= 2^127; both components of the product are finite, the real part within
  (2u + u^2) * (|a*c| + |b*d|) + (2 + 2u) * 2^-150 of a*c - b*d, the imaginary part within
  (2u + u^2) * (|a*d| + |b*c|) + (2 + 2u) * 2^-150 of a*d + b*c.
* ComplexPairs.mul_error: also each of the four exact products zero or at least 2^-126 in
  magnitude; the same bounds without the terms (2 + 2u) * 2^-150.

The vectors must have lines with each set of hypotheses, and lines where the textbook quotient
has a NaN and Smith's quotient is finite.

Usage: check_vectors.py VECTORS_FILE. Exit code 0 if every line agrees, every bound holds and
the coverage is complete, 1 otherwise, 2 on a usage or input error.
"""
import sys
from fractions import Fraction

NAN = 0x7FC00000
UNIT = Fraction(1, 2**149)
U = Fraction(1, 2**24)
THRESHOLD = 2**128 - 2**103
NAMES = ("add.re", "add.im", "mul.re", "mul.im", "div_naive.re", "div_naive.im",
         "smith_c.re", "smith_c.im", "smith_d.re", "smith_d.im", "div_smith.re", "div_smith.im")


def is_nan(x):
    return (x >> 23) & 0xFF == 0xFF and x & 0x7FFFFF != 0


def is_inf(x):
    return (x >> 23) & 0xFF == 0xFF and x & 0x7FFFFF == 0


def is_zero(x):
    return x & 0x7FFFFFFF == 0


def finite(x):
    return (x >> 23) & 0xFF != 0xFF


def sign(x):
    return x >> 31


def value(x):
    """The exact value of a finite bit pattern, a Fraction."""
    e, t = (x >> 23) & 0xFF, x & 0x7FFFFF
    units = t if e == 0 else (t | 0x800000) << (e - 1)
    return Fraction(-units if sign(x) else units) * UNIT


def round_rne(q, neg):
    """The binary32 bits nearest to the value q (a Fraction), ties to even, with the sign neg
    for a zero result; infinity when the rounded magnitude is 2^128 or more."""
    if q != 0:
        neg = q < 0
    t = abs(q) / UNIT  # the magnitude in units of 2^-149
    if t == 0:
        return 0x80000000 if neg else 0
    shift = max(0, (t.numerator // t.denominator).bit_length() - 24)
    y = t / 2**shift
    m = y.numerator // y.denominator
    r = y - m
    if r > Fraction(1, 2) or (r == Fraction(1, 2) and m % 2 == 1):
        m += 1
    # The encoding: `shift` is the biased exponent less one for a normal value; a carry of the
    # significand to 2^24 moves to the next exponent by the addition.
    mag = min(shift * 2**23 + m, 0x7F800000)
    return mag | (0x80000000 if neg else 0)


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
    return add(x, y ^ 0x80000000)


def mul(x, y):
    if is_nan(x) or is_nan(y):
        return NAN
    s = sign(x) != sign(y)
    if is_inf(x) or is_inf(y):
        return NAN if is_zero(x) or is_zero(y) else (0xFF800000 if s else 0x7F800000)
    return round_rne(value(x) * value(y), s)


def div(x, y):
    if is_nan(x) or is_nan(y):
        return NAN
    s = sign(x) != sign(y)
    if is_inf(x):
        return NAN if is_inf(y) else (0xFF800000 if s else 0x7F800000)
    if is_inf(y):
        return 0x80000000 if s else 0
    if is_zero(y):
        return NAN if is_zero(x) else (0xFF800000 if s else 0x7F800000)
    return round_rne(value(x) / value(y), s)


def abs_le(x, y):
    """|x| <= |y| as an IEEE 754 comparison: false when either is a NaN."""
    if is_nan(x) or is_nan(y):
        return False
    if is_inf(y):
        return True
    if is_inf(x):
        return False
    return abs(value(x)) <= abs(value(y))


def smith_c(a, b, c, d):
    r = div(d, c)
    t = add(c, mul(d, r))
    return div(add(a, mul(b, r)), t), div(sub(b, mul(a, r)), t)


def smith_d(a, b, c, d):
    r = div(c, d)
    t = add(mul(c, r), d)
    return div(add(mul(a, r), b), t), div(sub(mul(b, r), a), t)


def results(a, b, c, d):
    den = add(mul(c, c), mul(d, d))
    sc, sd = smith_c(a, b, c, d), smith_d(a, b, c, d)
    return (add(a, c), add(b, d),
            sub(mul(a, c), mul(b, d)), add(mul(a, d), mul(b, c)),
            div(add(mul(a, c), mul(b, d)), den), div(sub(mul(b, c), mul(a, d)), den),
            *sc, *sd, *(sc if abs_le(d, c) else sd))


def same(x, y):
    return (is_nan(x) and is_nan(y)) or x == y


def within(word, exact, bound):
    return finite(word) and abs(value(word) - exact) <= bound


def no_underflow(p):
    return p == 0 or abs(p) >= Fraction(1, 2**126)


def main():
    if len(sys.argv) != 2:
        print("usage: check_vectors.py VECTORS_FILE", file=sys.stderr)
        return 2
    count = mismatches = 0
    add_h = add_f = mulu_h = mulu_f = mul_h = mul_f = differ = 0
    with open(sys.argv[1]) as f:
        for number, line in enumerate(f, 1):
            try:
                words = [int(w) for w in line.split()]
            except ValueError:
                print(f"line {number}: not a number", file=sys.stderr)
                return 2
            if len(words) != 16 or any(not 0 <= w < 2**32 for w in words):
                print(f"line {number}: expected sixteen u32 words", file=sys.stderr)
                return 2
            a, b, c, d = words[:4]
            got = words[4:]
            want = results(a, b, c, d)
            count += 1
            for name, g, w in zip(NAMES, got, want):
                if not same(g, w):
                    mismatches += 1
                    if mismatches <= 5:
                        print(f"line {number}: {name} of ({a:#010x}, {b:#010x}) and "
                              f"({c:#010x}, {d:#010x}): vector {g:#010x}, Python {w:#010x}")
            # The bounds are checked on the vector's words, so a wrong vector cannot pass them
            # by agreeing with this script's results.
            if (is_nan(got[4]) or is_nan(got[5])) and finite(got[10]) and finite(got[11]):
                differ += 1
            if not all(finite(x) for x in (a, b, c, d)):
                continue
            va, vb, vc, vd = (value(x) for x in (a, b, c, d))
            if abs(va + vc) < THRESHOLD and abs(vb + vd) < THRESHOLD:
                add_h += 1
                if not (within(got[0], va + vc, U * abs(va + vc))
                        and within(got[1], vb + vd, U * abs(vb + vd))):
                    add_f += 1
                    print(f"line {number}: the bound of add_error fails")
            ac, bd, ad, bc = va * vc, vb * vd, va * vd, vb * vc
            sre, sim = abs(ac) + abs(bd), abs(ad) + abs(bc)
            if sre <= 2**127 and sim <= 2**127:
                k = 2 * U + U * U
                e = (2 + 2 * U) * Fraction(1, 2**150)
                mulu_h += 1
                if not (within(got[2], ac - bd, k * sre + e) and within(got[3], ad + bc, k * sim + e)):
                    mulu_f += 1
                    print(f"line {number}: the bound of mul_error_underflow fails")
                if all(no_underflow(p) for p in (ac, bd, ad, bc)):
                    mul_h += 1
                    if not (within(got[2], ac - bd, k * sre) and within(got[3], ad + bc, k * sim)):
                        mul_f += 1
                        print(f"line {number}: the bound of mul_error fails")
    if count == 0:
        print("no vectors", file=sys.stderr)
        return 2
    print(f"Lean vectors compared with the Python implementation: {count}, {mismatches} mismatches")
    print(f"add_error hypotheses: {add_h} lines, {add_f} failures")
    print(f"mul_error_underflow hypotheses: {mulu_h} lines, {mulu_f} failures")
    print(f"mul_error hypotheses: {mul_h} lines, {mul_f} failures")
    print(f"textbook quotient with a NaN where Smith's quotient is finite: {differ} lines")
    status = 1 if mismatches or add_f or mulu_f or mul_f else 0
    if min(add_h, mulu_h, mul_h, differ) == 0 or mulu_h == mul_h:
        print("the vectors do not cover every set of hypotheses, a product that underflows "
              "and a quotient on which the two divisions differ")
        status = 1
    return status


if __name__ == "__main__":
    sys.exit(main())
