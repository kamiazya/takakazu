#!/usr/bin/env python3
"""Check the test vectors of atan2_f32 against an implementation in Python, against the
special values of the pre-registration, and against the angle computed to 70 significant
digits.

The implementation is written from IEEE 754 binary32 with round-to-nearest-even, with exact
rational arithmetic: it uses the rounding and the operations of ../exp-f32/check_vectors.py
(every +, - and * and every decimal literal computed exactly and rounded once) and the division
and `<` of check_log_vectors.py, which share no code with the Lean model (Evidentc.Binary32); a
negation flips the sign bit. The program is written again from its description in
F32Transcendentals/Atan2.lean.

The reference angle theta(y, x) of finite y, x, not both zero, is computed with the decimal
module at 80 digits and rounded to 70 (more than the 60 digits of the pre-registration), by a
method other than the program's: the ratio t = min/max of |x| and |y| (at most 1) is halved
in angle eight times by arctan t = 2 arctan(t / (1 + sqrt(1 + t^2))) before the Taylor series,
and pi is Machin's formula 16 arctan(1/5) - 4 arctan(1/239); then pi/2 - a for |x| < |y|,
pi - a for x < 0, and the sign of y (-pi for y = -0 and x < 0). On every such pair the value z
must be finite and |z - theta| <= C u |theta| + 2^-149, u = 2^-24, with C = 4.1, the constant
that the tests hold the program to (Main.lean, atan2C): the proof of a bound of this form,
ExpF32.Atan2Bound.atan2_f32_error, is not complete (README.md).

On every pair with a zero, an infinity or a NaN, z must be the value of the pre-registration's
section 4 (N1570 F.10.1.4 with pi, pi/2, pi/4, 3pi/4 read as their high parts; a NaN input gives
a NaN: x when it is one, otherwise y), written here as a table of cases, independently of the
program; NaN results are compared as NaN.

Usage: check_atan2.py VECTORS
  VECTORS: lines "y x z" (decimal bit patterns) from `lake exe generate atan2-vectors`, where z is
  the value of the IR program.
Exit code 0 if every vector matches, 1 on a mismatch or an error above the bound, 2 on a usage
or input error.
"""
import decimal
import os
import sys
from fractions import Fraction

sys.dont_write_bytecode = True
# The rounding and the operations of the checker of exp, in the experiment exp-f32, and the
# division and the comparison of the checker of log.
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "../exp-f32"))
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from check_vectors import (  # noqa: E402
    U, add, is_finite, is_inf, is_nan, literal, mul, same, sign, sub, value,
)
from check_log_vectors import div, lt  # noqa: E402

# The constant C of the tested bound (Main.lean, atan2C; not proven, README.md).
C = Fraction(41, 10)
TINY = Fraction(1, 2 ** 149)

ZERO = literal("0.0")
ONE = literal("1.0")
QUARTER = literal("0.25")
TWO64 = literal("18446744073709551616")
TWO62 = literal("4611686018427387904")
HI = {k: literal(v) for k, v in
      (("pi/4", "0.7853982"), ("pi/2", "1.5707964"), ("3pi/4", "2.3561945"), ("pi", "3.1415927"))}
LO = {k: literal(v) for k, v in
      (("pi/4", "0.000000021855694"), ("pi/2", "0.00000004371139"),
       ("3pi/4", "0.0000000059624403"), ("pi", "0.00000008742278"))}
COEFFS = [literal(c) for c in [
    "0.3333333333333333", "0.2", "0.14285714285714285", "0.1111111111111111",
    "0.09090909090909091", "0.07692307692307693", "0.06666666666666667",
    "0.058823529411764705", "0.05263157894736842", "0.047619047619047616",
    "0.043478260869565216"]]


def neg(x):
    return x ^ 0x80000000


def sel(a, b, t, f):
    return t if lt(a, b) else f


def atan2_f32(y, x):
    """The program."""
    ay = sel(y, ZERO, neg(y), y)
    ax = sel(x, ZERO, neg(x), x)
    swap = lt(ax, ay)
    n, d = (ax, ay) if swap else (ay, ax)
    dd = sub(d, d)
    n1 = sel(dd, ONE, n, sel(sub(n, n), ONE, ZERO, ONE))
    d1 = sel(dd, ONE, sel(ZERO, d, d, ONE), ONE)
    small = lt(div(d1, TWO64), TWO62)
    n2 = n1 if small else mul(n1, QUARTER)
    d2 = d1 if small else mul(d1, QUARTER)
    fold = lt(d2, add(n2, n2))
    num = sub(n2, d2) if fold else n2
    den = add(n2, d2) if fold else d2
    q = div(num, den)
    r2 = mul(q, q)
    h = COEFFS[-1]
    for c in reversed(COEFFS[:-1]):
        h = sub(c, mul(r2, h))
    p = sub(q, mul(q, mul(r2, h)))
    xneg = lt(x, ZERO) or lt(div(ONE, x), ZERO)
    yneg = lt(y, ZERO) or lt(div(ONE, y), ZERO)
    if fold:
        k = "3pi/4" if xneg else "pi/4"
    elif swap:
        k = "pi/2"
    else:
        k = "pi" if xneg else None
    khi, klo = (HI[k], LO[k]) if k else (ZERO, ZERO)
    sp = p if xneg == swap else neg(p)
    w = add(khi, sub(sp, klo))
    z0 = neg(w) if yneg else w
    not_nan = lambda c: lt(c, ONE) or lt(ZERO, c)
    return z0 if not_nan(x) and not_nan(y) else (y if not_nan(x) else x)


def special(y, x):
    """The value of section 4 of the pre-registration at a pair with a zero, an infinity or a
    NaN, written from N1570 F.10.1.4, or None for a pair of finite nonzero values."""
    if is_nan(x):
        return x
    if is_nan(y):
        return y
    s = sign(y)
    yzero = not is_inf(y) and y & 0x7FFFFFFF == 0
    xzero = not is_inf(x) and x & 0x7FFFFFFF == 0
    signed = lambda k: (s << 31) | k
    if yzero:
        # (±0, +0), (±0, x > 0), (±0, +∞) → ±0; (±0, -0), (±0, x < 0), (±0, -∞) → ±π.
        return signed(0) if not sign(x) else signed(HI["pi"])
    if is_inf(y):
        if is_inf(x):
            return signed(HI["3pi/4"] if sign(x) else HI["pi/4"])
        return signed(HI["pi/2"])
    if xzero:
        return signed(HI["pi/2"])
    if is_inf(x):
        return signed(HI["pi"] if sign(x) else 0)
    return None


def machin_pi():
    def arctan_inv(n):
        x = decimal.Decimal(1) / n
        x2, s, t, k, sg = x * x, decimal.Decimal(0), x, 1, 1
        while t / k > decimal.Decimal(10) ** -85:
            s += sg * t / k
            t, k, sg = t * x2, k + 2, -sg
        return s
    return 16 * arctan_inv(5) - 4 * arctan_inv(239)


def exact_theta(y, x):
    """theta(y, x) for finite y, x not both zero, as a Fraction from 70 significant digits."""
    with decimal.localcontext() as ctx:
        ctx.prec = 80
        pi = machin_pi()
        vy, vx = abs(value(y)), abs(value(x))
        swap = vx < vy
        t = (vx / vy) if swap else (vy / vx)
        d = decimal.Decimal(t.numerator) / decimal.Decimal(t.denominator)
        for _ in range(8):
            d = d / (1 + (1 + d * d).sqrt())
        a, term, k = decimal.Decimal(0), d, 1
        while term != 0 and abs(term) / k > decimal.Decimal(10) ** -90 * abs(d):
            a += term / k if k % 4 == 1 else -term / k
            term, k = term * d * d, k + 2
        a = a * 256
        if swap:
            a = pi / 2 - a
        if sign(x):
            a = pi - a
        if sign(y):
            a = -a
        ctx.prec = 70
        return Fraction(+a)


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
    # The literals of the pre-registration's table, and the reference against known digits.
    assert [HI[k] for k in ("pi/4", "pi/2", "3pi/4", "pi")] == [
        0x3F490FDB, 0x3FC90FDB, 0x4016CBE4, 0x40490FDB]
    assert [LO[k] for k in ("pi/4", "pi/2", "3pi/4", "pi")] == [
        0x32BBBD2E, 0x333BBD2E, 0x31CCDE2E, 0x33BBBD2E]
    pi_digits = Fraction("3.14159265358979323846264338327950288419716939937510582097494459230781640628620899862803482534211706")
    assert abs(4 * exact_theta(0x3F800000, 0x3F800000) - pi_digits) < Fraction(1, 10 ** 68)
    # arctan(1/2) = 0.4636476090008061162142562314612144020285370542861202638109330887201978641657417...
    assert abs(exact_theta(0x3F000000, 0x3F800000) - Fraction(
        "0.46364760900080611621425623146121440202853705428612026381093308872019786416574")) < Fraction(1, 10 ** 68)
    ok = 0
    domain = 0
    specials = 0
    worst = Fraction(0)
    worst_at = None
    for y, x, z in read(sys.argv[1]):
        want = atan2_f32(y, x)
        if not same(want, z):
            print(f"mismatch: y={y:#010x} x={x:#010x}: Lean {z:#010x}, Python {want:#010x}")
            sys.exit(1)
        ok += 1
        sv = special(y, x)
        if sv is not None:
            specials += 1
            if not same(sv, z):
                print(f"special value: y={y:#010x} x={x:#010x}: z={z:#010x}, section 4 {sv:#010x}")
                sys.exit(1)
        both_zero = (y | x) & 0x7FFFFFFF == 0
        if not is_finite(y) or not is_finite(x) or both_zero:
            continue
        domain += 1
        e = exact_theta(y, x)
        if not is_finite(z) or abs(value(z) - e) > C * U * abs(e) + TINY:
            print(f"outside the bound: y={y:#010x} x={x:#010x}: z={z:#010x}, theta={float(e)}")
            sys.exit(1)
        if abs(e) >= Fraction(1, 2 ** 100):
            r = abs(value(z) - e) / abs(e)
            if r > worst:
                worst, worst_at = r, (y, x)
    print(f"Lean atan2 vectors equal to the Python implementation: {ok}")
    print(f"vectors with a zero, an infinity or a NaN equal to the special values: {specials}")
    print(f"vectors of finite pairs, not both zero, within {float(C)}u|theta| + 2^-149 of theta (70 digits): "
          f"{domain}, largest relative error {float(worst / U):.4f} u "
          f"(y={worst_at[0]:#010x} x={worst_at[1]:#010x})")


if __name__ == "__main__":
    main()
