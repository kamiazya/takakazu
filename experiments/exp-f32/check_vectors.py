#!/usr/bin/env python3
"""Check the test vectors of the exp-f32 experiment against an implementation in Python, and
against e^x computed to 60 significant digits.

The implementation is written from IEEE 754 binary32 with round-to-nearest-even, with exact
rational arithmetic (fractions.Fraction): every +, - and * and every decimal literal is
computed exactly and rounded once; truncation, the conversion to u32 and the bit cast act on
bit patterns as Rust's f32::trunc, `as u32` and f32::from_bits do, with no value where the IR
gives none (a conversion of a NaN, an infinity or a value from 2^32 up; a bit cast of a pattern
that is not a normal number). It shares no code with the Lean model (Evidentc.Binary32), which
rounds through units of 2^-149.

The reference e^x is computed with the decimal module at 60 significant digits from the exact
value of x. On every input with |x| <= 87, the program's value z must be finite and
|z - e^x| <= 6 u e^x, u = 2^-24 (Binary32Real.exp_f32_error).

Usage: check_vectors.py VECTORS
  VECTORS: lines "x z" (decimal bit patterns, or "none" for z) from `lake exe generate vectors`,
  where z is the IR program's value.
Exit code 0 if every vector matches, 1 on a mismatch or an error above the bound, 2 on a usage
or input error.
"""
import decimal
import math
import sys
from fractions import Fraction

NAN = 0x7FC00000
INF = 0x7F800000
U = Fraction(1, 2 ** 24)


def is_nan(b):
    return (b >> 23) & 0xFF == 0xFF and b & 0x7FFFFF != 0


def is_inf(b):
    return b & 0x7FFFFFFF == INF


def is_finite(b):
    return (b >> 23) & 0xFF != 0xFF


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


def literal(text):
    """A decimal literal such as "0.5", rounded to binary32."""
    return round_rat(0, Fraction(text))


def mul(x, y):
    if is_nan(x) or is_nan(y):
        return NAN
    neg = sign(x) ^ sign(y)
    if is_inf(x) or is_inf(y):
        if (not is_inf(x) and x & 0x7FFFFFFF == 0) or (not is_inf(y) and y & 0x7FFFFFFF == 0):
            return NAN
        return (neg << 31) | INF
    return round_rat(neg, abs(value(x) * value(y)))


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


def sub(x, y):
    return add(x, y ^ 0x80000000)


def trunc(x):
    """IEEE 754 roundToIntegralTowardZero, as Rust's f32::trunc."""
    if not is_finite(x):
        return NAN if is_nan(x) else x
    return round_rat(sign(x), Fraction(math.floor(abs(value(x)))))


def to_u32(x):
    """Rust's `x as u32` where it agrees with WGSL's u32(x): finite x < 2^32; else None."""
    if not is_finite(x):
        return None
    if sign(x):
        return 0
    v = value(x)
    return math.floor(v) if v < 2 ** 32 else None


def of_bits(w):
    """f32::from_bits(w) where it is a normal number; else None."""
    e = (w >> 23) & 0xFF
    return w if 1 <= e <= 254 else None


LOG2E = literal("1.4426950408889634")
SHIFT = literal("127.5")
BIAS = literal("127.0")
LN2_HI = literal("0.693145751953125")
LN2_LO = literal("0.0000014286068203094172")
COEFFS = [literal(c) for c in ["1.0", "1.0", "0.5", "0.16666666666666666", "0.041666666666666664",
                               "0.008333333333333333", "0.001388888888888889",
                               "0.0001984126984126984"]]


def exp_f32(x):
    """The program: None where it has no value."""
    t = add(mul(x, LOG2E), SHIFT)
    k = sub(trunc(t), BIAS)
    r = sub(sub(x, mul(k, LN2_HI)), mul(k, LN2_LO))
    p = COEFFS[-1]
    for c in reversed(COEFFS[:-1]):
        p = add(c, mul(r, p))
    w = to_u32(t)
    if w is None:
        return None
    s = of_bits((w << 23) & 0xFFFFFFFF)
    if s is None:
        return None
    return mul(p, s)


def exact_exp(x):
    """e^x for a finite bit pattern x, as a Fraction, from 60 significant digits."""
    with decimal.localcontext() as ctx:
        ctx.prec = 60
        v = value(x)
        d = decimal.Decimal(v.numerator) / decimal.Decimal(v.denominator)
        return Fraction(d.exp())


def same(a, b):
    return a == b or (a is not None and b is not None and is_nan(a) and is_nan(b))


def read(path):
    rows = []
    with open(path) as f:
        for line in f:
            parts = line.split()
            if len(parts) != 2:
                print(f"{path}: expected 2 fields: {line!r}", file=sys.stderr)
                sys.exit(2)
            rows.append((int(parts[0]), None if parts[1] == "none" else int(parts[1])))
    if not rows:
        print(f"{path}: no vectors", file=sys.stderr)
        sys.exit(2)
    return rows


def main():
    if len(sys.argv) != 2:
        print(__doc__, file=sys.stderr)
        sys.exit(2)
    # Known values: e^0 = 1, and the literals.
    assert exp_f32(0x00000000) == 0x3F800000
    assert LOG2E == 0x3FB8AA3B and LN2_HI == 0x3F317200 and LN2_LO == 0x35BFBE8E
    ok = 0
    domain = 0
    worst = Fraction(0)
    for x, z in read(sys.argv[1]):
        want = exp_f32(x)
        if not same(want, z):
            show = lambda v: "none" if v is None else f"{v:#010x}"
            print(f"mismatch: x={x:#010x}: Lean {show(z)}, Python {show(want)}")
            sys.exit(1)
        ok += 1
        if is_finite(x) and abs(value(x)) <= 87:
            domain += 1
            e = exact_exp(x)
            if z is None or not is_finite(z) or abs(value(z) - e) > 6 * U * e:
                print(f"outside the bound: x={x:#010x}: z={z}, e^x={float(e)}")
                sys.exit(1)
            worst = max(worst, abs(value(z) - e) / e)
    print(f"Lean vectors equal to the Python implementation: {ok}")
    print(f"vectors with |x| <= 87 within 6u of e^x (60 digits): {domain}, largest {float(worst / U):.4f} u")


if __name__ == "__main__":
    main()
