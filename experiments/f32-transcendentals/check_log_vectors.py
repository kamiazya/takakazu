#!/usr/bin/env python3
"""Check the test vectors of the natural logarithm of the f32-transcendentals experiment against
an implementation in Python, and against ln x computed to 60 significant digits.

The implementation is written from IEEE 754 binary32 with round-to-nearest-even, with exact
rational arithmetic (fractions.Fraction): every +, -, * and / and every decimal literal is
computed exactly and rounded once, and each choice of the program compares as IEEE 754
compareQuietLess (false when an operand is a NaN, -0 equal to +0). It reuses the rounding and
the operations of ../exp-f32/check_vectors.py (the checker of exp) and adds the division and
the comparison; it shares no code with the Lean model (Evidentc.Binary32), which rounds
through units of 2^-149.

The reference ln x is computed with the decimal module at 60 significant digits from the exact
value of x. On every positive normal input (2^-126 <= x < 2^128) the program's value z must be
finite and |z - ln x| <= 5.5 u |ln x|, u = 2^-24 (ExpF32.LogBound.log_f32_error, proven in
experiments/exp-f32).

Usage: check_log_vectors.py VECTORS
  VECTORS: lines "x z" (decimal bit patterns, or "none" for z) from
  `lake exe generate log-vectors`, where z is the IR program's value.
Exit code 0 if every vector matches, 1 on a mismatch or an error above the bound, 2 on a usage
or input error.
"""
import decimal
import os
import sys
from fractions import Fraction

sys.dont_write_bytecode = True
# The rounding and the operations of the checker of exp, in the experiment exp-f32.
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "../exp-f32"))
from check_vectors import (  # noqa: E402
    NAN, INF, U, add, is_finite, is_inf, is_nan, literal, mul, read, round_rat, same, sign, sub,
    value,
)

BOUND = Fraction(11, 2) * U


def div(x, y):
    if is_nan(x) or is_nan(y):
        return NAN
    neg = sign(x) ^ sign(y)
    x_zero = not is_inf(x) and x & 0x7FFFFFFF == 0
    y_zero = not is_inf(y) and y & 0x7FFFFFFF == 0
    if (is_inf(x) and is_inf(y)) or (x_zero and y_zero):
        return NAN
    if is_inf(x) or y_zero:
        return (neg << 31) | INF
    if is_inf(y):
        return neg << 31
    return round_rat(neg, abs(value(x) / value(y)))


def lt(x, y):
    """IEEE 754 compareQuietLess."""
    if is_nan(x) or is_nan(y):
        return False
    def key(b):
        if is_inf(b):
            return Fraction(-1 if sign(b) else 1) * 2 ** 200
        return value(b)
    return key(x) < key(y)


def select_lt(a, b, x, y):
    return x if lt(a, b) else y


ONE = literal("1.0")
TWO64 = literal("18446744073709551616")
TWO63 = literal("9223372036854775808.0")
BIAS = literal("128.0")
LEVELS = [(literal(str(2 ** j) + ".0"), literal(str(j) + ".0")) for j in (64, 32, 16, 8, 4, 2, 1)]
SQRT2 = literal("1.41421356")
HALF = literal("0.5")
TWO = literal("2.0")
C3 = literal("0.3333333333333333")
C5 = literal("0.2")
C7 = literal("0.14285714285714285")
C9 = literal("0.1111111111111111")
LN2_HI = literal("0.693145751953125")
LN2_LO = literal("0.0000014286068203094172")


def log_f32(x):
    """The program F32Transcendentals.Log.program, operation by operation."""
    y = select_lt(x, ONE, mul(mul(x, TWO64), TWO63), x)
    e = select_lt(x, ONE, literal("1.0"), BIAS)
    for p, j in LEVELS:
        y, e = select_lt(y, p, y, div(y, p)), select_lt(y, p, e, add(e, j))
    m = select_lt(y, SQRT2, y, mul(y, HALF))
    k = sub(select_lt(y, SQRT2, e, add(e, ONE)), BIAS)
    f = sub(m, ONE)
    s = div(f, add(f, TWO))
    z = mul(s, s)
    p = mul(z, add(C3, mul(z, add(C5, mul(z, add(C7, mul(z, C9)))))))
    w = add(s, s)
    l = add(w, mul(w, p))
    return add(mul(k, LN2_HI), add(l, mul(k, LN2_LO)))


def exact_log(x):
    """ln x for a positive finite bit pattern x, as a Fraction, from 60 significant digits."""
    with decimal.localcontext() as ctx:
        ctx.prec = 60
        v = value(x)
        d = decimal.Decimal(v.numerator) / decimal.Decimal(v.denominator)
        return Fraction(d.ln())


def main():
    if len(sys.argv) != 2:
        print(__doc__, file=sys.stderr)
        sys.exit(2)
    # Known values: ln 1 = +0, ln 2 and ln 0.5 to the nearest binary32 value, and the literals.
    assert log_f32(0x3F800000) == 0x00000000
    assert log_f32(0x40000000) == 0x3F317218 and log_f32(0x3F000000) == 0xBF317218
    assert SQRT2 == 0x3FB504F3 and LN2_HI == 0x3F317200 and LN2_LO == 0x35BFBE8E
    assert TWO64 == 0x5F800000 and TWO63 == 0x5F000000
    ok = 0
    domain = 0
    worst = Fraction(0)
    for x, z in read(sys.argv[1]):
        want = log_f32(x)
        if not same(want, z):
            show = lambda v: "none" if v is None else f"{v:#010x}"
            print(f"mismatch: x={x:#010x}: Lean {show(z)}, Python {show(want)}")
            sys.exit(1)
        ok += 1
        if 0x00800000 <= x <= 0x7F7FFFFF:
            domain += 1
            r = exact_log(x)
            if z is None or not is_finite(z) or abs(value(z) - r) > BOUND * abs(r):
                print(f"outside the bound: x={x:#010x}: z={z}, ln x={float(r)}")
                sys.exit(1)
            if r != 0:
                worst = max(worst, abs(value(z) - r) / abs(r))
    print(f"Lean log vectors equal to the Python implementation: {ok}")
    print(f"positive normal vectors within 5.5u |ln x| of ln x (60 digits): {domain}, "
          f"largest {float(worst / U):.4f} u")


if __name__ == "__main__":
    main()
