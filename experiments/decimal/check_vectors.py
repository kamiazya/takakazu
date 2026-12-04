#!/usr/bin/env python3
"""Compare the vectors of `lake exe generate vectors` with Python's decimal arithmetic.

Each line is `name args = value ok`: unsigned 32-bit words in decimal, an i32 as its two's
complement bits, and the result `v 1` for a value and `0 0` for an overflow. The expected result
is computed here from the decimal values themselves (n / 100 for dec2, n / 10000 for dec4) with
the decimal module, in a context wide enough to be exact that traps inexact results, and
`quantize` with ROUND_HALF_EVEN for the two rounded operations; it shares no code with the Lean
model, which divides integers.

Usage: check_vectors.py VECTORS_FILE. Exit code 0 if every line agrees, 1 otherwise, 2 on a
usage or input error.
"""
import sys
from decimal import Context, Decimal, Inexact, ROUND_HALF_EVEN

EXACT = Context(prec=60, traps=[Inexact])
CENT = Decimal("0.01")
LO, HI = -2**31, 2**31 - 1


def signed(word):
    return word - 2**32 if word >= 2**31 else word


def dec(n, scale):
    """The decimal value n / 10^scale, exactly."""
    return EXACT.scaleb(Decimal(n), -scale)


def units(value, scale):
    """The integer value * 10^scale; fails if it is not an integer."""
    n = EXACT.scaleb(value, scale)
    if n != n.to_integral_value():
        raise ValueError(f"{value} is not a multiple of 10^-{scale}")
    return int(n)


def expected(name, args):
    if name == "dec2_add":
        a, b = args
        n = units(EXACT.add(dec(a, 2), dec(b, 2)), 2)
    elif name == "dec2_mul":
        a, b = args
        product = EXACT.multiply(dec(a, 2), dec(b, 2))
        n = units(product.quantize(CENT, rounding=ROUND_HALF_EVEN, context=Context(prec=60)), 2)
    elif name == "dec4_to_dec2":
        (x,) = args
        n = units(dec(x, 4).quantize(CENT, rounding=ROUND_HALF_EVEN, context=Context(prec=60)), 2)
    elif name == "dec2_to_dec4":
        (x,) = args
        n = units(dec(x, 2), 4)
    else:
        raise ValueError(f"unknown function {name}")
    return [n % 2**32, 1] if LO <= n <= HI else [0, 0]


def main():
    if len(sys.argv) != 2:
        print("usage: check_vectors.py VECTORS_FILE", file=sys.stderr)
        return 2
    count = mismatches = 0
    with open(sys.argv[1]) as f:
        for number, line in enumerate(f, 1):
            head, sep, tail = line.strip().partition(" = ")
            if not sep:
                print(f"line {number}: expected 'name args = results'", file=sys.stderr)
                return 2
            name, *words = head.split()
            args = [signed(int(x)) for x in words]
            got = [int(x) for x in tail.split()]
            want = expected(name, args)
            count += 1
            if got != want:
                mismatches += 1
                if mismatches <= 5:
                    print(f"line {number}: {name}{args}: vector {got}, decimal module {want}")
    if count == 0:
        print("no vectors", file=sys.stderr)
        return 2
    print(f"Lean vectors compared with Python's decimal module: {count}, {mismatches} mismatches")
    return 1 if mismatches else 0


if __name__ == "__main__":
    sys.exit(main())
