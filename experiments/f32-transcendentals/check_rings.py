#!/usr/bin/env python3
"""Check the test vectors of the shading kernel rings_f32(x) = sin(ln x) against an
implementation in Python, and against sin(ln x) computed to 70 significant digits.

The implementation is the composition of the Python implementations of log_f32
(check_log_vectors.py) and sin_f32 (check_sincos.py), with exact rational arithmetic and the
rounding of ../exp-f32/check_vectors.py; they share no code with the Lean model
(Evidentc.Binary32). The kernel is F32Transcendentals.Rings.program: sin_f32 applied to the
result of log_f32.

The reference is computed with the decimal module from the exact value of x: ln x at 70
significant digits, then sin of it by its Taylor series at 80 digits, rounded to 70. On every
input with 1/16 <= x <= 16 the value z must be finite and
|z - sin(ln x)| <= 4.2 u + 5.5 u |ln x|, u = 2^-24 (ExpF32.RingsBound.rings_f32_error, proven in
experiments/exp-f32).

Usage: check_rings.py VECTORS
  VECTORS: lines "x z" (decimal bit patterns, or "none" for z) from
  `lake exe generate rings-vectors`, where z is the IR program's value.
Exit code 0 if every vector matches, 1 on a mismatch or an error above the bound, 2 on a usage
or input error.
"""
import decimal
import math
import os
import sys
from fractions import Fraction

sys.dont_write_bytecode = True
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from check_log_vectors import log_f32  # noqa: E402
from check_sincos import sincos_f32  # noqa: E402
from check_vectors import U, is_finite, read, same, value  # noqa: E402

LO, HI = 0x3D800000, 0x41800000


def rings_f32(x):
    """The program F32Transcendentals.Rings.program: sin_f32(log_f32(x))."""
    return sincos_f32(log_f32(x))[0]


def exact_rings(x):
    """sin(ln x) and ln x for a positive finite bit pattern x, as Fractions."""
    with decimal.localcontext() as ctx:
        ctx.prec = 80
        v = value(x)
        d = decimal.Decimal(v.numerator) / decimal.Decimal(v.denominator)
        ctx.prec = 70
        lnx = d.ln()
        ctx.prec = 80
        s = decimal.Decimal(0)
        term = lnx  # lnx^(2n+1) / (2n+1)!, with its sign
        n = 1
        eps = decimal.Decimal(10) ** -75
        while abs(term) >= eps:
            s += term
            term = -term * lnx * lnx / ((n + 1) * (n + 2))
            n += 2
        ctx.prec = 70
        return Fraction(+s), Fraction(lnx)


def main():
    if len(sys.argv) != 2:
        print(__doc__, file=sys.stderr)
        sys.exit(2)
    # Known values: sin(ln 1) = 0 exactly; the reference at 2 and at 16 against the platform's
    # binary64 math.sin(math.log(x)), an independent implementation, to 10^-15.
    assert rings_f32(0x3F800000) == 0x00000000
    for x, xf in ((0x40000000, 2.0), (HI, 16.0)):
        e, lnx = exact_rings(x)
        assert abs(lnx - Fraction(math.log(xf))) < Fraction(1, 10 ** 15)
        assert abs(e - Fraction(math.sin(math.log(xf)))) < Fraction(1, 10 ** 15)
    ok = 0
    in_range = 0
    worst_abs = Fraction(0)
    for x, z in read(sys.argv[1]):
        want = rings_f32(x)
        if not same(want, z):
            show = lambda v: "none" if v is None else f"{v:#010x}"
            print(f"mismatch: x={x:#010x}: Lean {show(z)}, Python {show(want)}")
            sys.exit(1)
        ok += 1
        if LO <= x <= HI:
            in_range += 1
            e, lnx = exact_rings(x)
            if z is None or not is_finite(z) or \
                    abs(value(z) - e) > Fraction(42, 10) * U + Fraction(11, 2) * U * abs(lnx):
                print(f"outside the bound: x={x:#010x}: z={z}, sin(ln x)={float(e)}")
                sys.exit(1)
            worst_abs = max(worst_abs, abs(value(z) - e))
    print(f"Lean rings vectors equal to the Python implementation: {ok}")
    print(f"vectors with 1/16 <= x <= 16 within 4.2u + 5.5u |ln x| of sin(ln x) (70 digits): "
          f"{in_range}, largest absolute error {float(worst_abs / U):.4f} u")


if __name__ == "__main__":
    main()
