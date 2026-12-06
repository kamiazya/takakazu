#!/usr/bin/env python3
"""Check the test vectors of sin_f32 and cos_f32 against an implementation in Python, and
against sin x and cos x computed to 70 significant digits.

The implementation is written from IEEE 754 binary32 with round-to-nearest-even, with exact
rational arithmetic: it uses the rounding, the arithmetic and the truncation of
../exp-f32/check_vectors.py (the checker of exp; every +, - and * and every decimal literal
computed exactly and rounded once), which share no code with the Lean model
(Evidentc.Binary32), and `<` on bit patterns (false when either operand is a NaN). The program
is written again from its description in F32Transcendentals/SinCos.lean.

The references sin x and cos x are computed with the decimal module at 70 significant digits
from the exact value of x, by their Taylor series (|x| <= pi, so every term is below 1 after
the fourth and the series converges fast). On every input with |x| <= pi, each value z must be
finite and |z - f(x)| <= 4.2 u |f(x)|, u = 2^-24 (ExpF32.SinCosBound.sin_f32_error and
cos_f32_error, proven in experiments/exp-f32).

Usage: check_sincos.py VECTORS
  VECTORS: lines "x s c" (decimal bit patterns) from `lake exe generate sincos-vectors`, where s
  and c are the values of the two IR programs.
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
    U, add, is_finite, is_nan, literal, mul, same, sub, trunc, value,
)

BOUND = Fraction(42, 10) * U
PI_70 = Fraction("3.141592653589793238462643383279502884197169399375105820974944592307816")

TWO_OVER_PI = literal("0.6366197723675814")
SHIFT = literal("4.5")
FOUR = literal("4.0")
QUARTER = literal("0.25")
PIO2_HI = literal("1.5707963705062866")
PIO2_MID = literal("0.00000004371138828673793")
PIO2_LO = literal("0.0000000000000017151245100058819")
SIN_COEFFS = [literal(c) for c in ["0.16666666666666666", "0.008333333333333333",
                                   "0.0001984126984126984", "0.0000027557319223985893"]]
COS_COEFFS = [literal(c) for c in ["0.5", "0.041666666666666664", "0.001388888888888889",
                                   "0.0000248015873015873", "0.0000002755731922398589"]]
ONE = literal("1.0")
ZERO = literal("0.0")
HALVES = [literal("0.5"), literal("1.5"), literal("2.5")]


def lt(x, y):
    """x < y on bit patterns: false for a NaN, and the order of the values otherwise."""
    if is_nan(x) or is_nan(y):
        return False
    inf = lambda b: Fraction(10) ** 40 * (-1 if b >> 31 else 1)
    vx = value(x) if is_finite(x) else inf(x)
    vy = value(y) if is_finite(y) else inf(y)
    return vx < vy


def horner_alt(y, coeffs):
    """c0 - y * (c1 - y * (... - y * cn))."""
    p = coeffs[-1]
    for c in reversed(coeffs[:-1]):
        p = sub(c, mul(y, p))
    return p


def sincos_f32(x):
    """The two programs: (sin_f32(x), cos_f32(x))."""
    t = add(mul(x, TWO_OVER_PI), SHIFT)
    ki = trunc(t)
    k = sub(ki, FOUR)
    r = add(add(sub(x, mul(k, PIO2_HI)), mul(k, PIO2_MID)), mul(k, PIO2_LO))
    r2 = mul(r, r)
    s = sub(r, mul(r, mul(r2, horner_alt(r2, SIN_COEFFS))))
    c = sub(ONE, mul(r2, horner_alt(r2, COS_COEFFS)))
    q = sub(ki, mul(FOUR, trunc(mul(ki, QUARTER))))
    ns, nc = sub(ZERO, s), sub(ZERO, c)

    def choose(a, b, cc, d):
        return a if lt(q, HALVES[0]) else b if lt(q, HALVES[1]) else cc if lt(q, HALVES[2]) else d

    return choose(s, c, ns, nc), choose(c, ns, nc, s)


def exact_sincos(x):
    """sin x and cos x for a finite bit pattern x, as Fractions, from 70 significant digits."""
    with decimal.localcontext() as ctx:
        ctx.prec = 80
        v = value(x)
        d = decimal.Decimal(v.numerator) / decimal.Decimal(v.denominator)
        s, c = decimal.Decimal(0), decimal.Decimal(0)
        term = decimal.Decimal(1)  # d^n / n!
        n = 0
        eps = decimal.Decimal(10) ** -75
        while True:
            if n % 4 == 0:
                c += term
            elif n % 4 == 1:
                s += term
            elif n % 4 == 2:
                c -= term
            else:
                s -= term
            n += 1
            term = term * d / n
            if n > 4 and abs(term) < eps:
                break
        ctx.prec = 70
        return Fraction(+s), Fraction(+c)


def read(path):
    rows = []
    with open(path) as f:
        for line in f:
            parts = line.split()
            if len(parts) != 3:
                print(f"{path}: expected 3 fields: {line!r}", file=sys.stderr)
                sys.exit(2)
            rows.append(tuple(int(p) for p in parts))
    if not rows:
        print(f"{path}: no vectors", file=sys.stderr)
        sys.exit(2)
    return rows


def main():
    if len(sys.argv) != 2:
        print(__doc__, file=sys.stderr)
        sys.exit(2)
    # Known values: sin 0 = 0, cos 0 = 1, and the literals.
    assert sincos_f32(0x00000000) == (0x00000000, 0x3F800000)
    assert TWO_OVER_PI == 0x3F22F983 and PIO2_HI == 0x3FC90FDB and PIO2_MID == 0x333BBD2E
    assert PIO2_LO == 0x26F72CED
    # The reference against known digits of sin 1 and cos 1.
    s1, c1 = exact_sincos(0x3F800000)
    assert abs(s1 - Fraction("0.8414709848078965066525023216302989996225630607983710656727517100")) < Fraction(1, 10 ** 60)
    assert abs(c1 - Fraction("0.5403023058681397174009366074429766037323104206179222276700972554")) < Fraction(1, 10 ** 60)
    ok = 0
    domain = 0
    worst = [Fraction(0), Fraction(0)]
    for x, zs, zc in read(sys.argv[1]):
        want = sincos_f32(x)
        for name, z, w in (("sin", zs, want[0]), ("cos", zc, want[1])):
            if not same(w, z):
                print(f"mismatch: {name} x={x:#010x}: Lean {z:#010x}, Python {w:#010x}")
                sys.exit(1)
        ok += 1
        if is_finite(x) and abs(value(x)) <= PI_70:
            domain += 1
            es, ec = exact_sincos(x)
            for i, (name, z, e) in enumerate((("sin", zs, es), ("cos", zc, ec))):
                if not is_finite(z) or abs(value(z) - e) > BOUND * abs(e):
                    print(f"outside the bound: {name} x={x:#010x}: z={z:#010x}, f(x)={float(e)}")
                    sys.exit(1)
                if e != 0:
                    worst[i] = max(worst[i], abs(value(z) - e) / abs(e))
    print(f"Lean vectors equal to the Python implementation: {ok}")
    print(f"vectors with |x| <= pi within 4.2u of sin x and cos x (70 digits): {domain}, "
          f"largest {float(worst[0] / U):.4f} u (sin), {float(worst[1] / U):.4f} u (cos)")


if __name__ == "__main__":
    main()
