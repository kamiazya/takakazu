#!/usr/bin/env python3
"""Compare the vectors of `lake exe generate vectors` with two computations of the product of
two binary64 numbers that share no code with the Lean definitions.

A line is

    mul A_HI A_LO B_HI B_LO = R_HI R_LO

with six u32 words of eight hexadecimal digits: the upper and the lower word of the bit
patterns of the operands and of the product.

1. Python's fractions.Fraction: each operand is read from its fields as an exact rational,
   `(-1)^s * (2^52 + T) * 2^(E - 1075)`; the exact product is rounded to 53 significant bits,
   to nearest with ties to even, with integer arithmetic on the numerator and the denominator;
   and the result is packed. A line whose operands are outside the domain of the experiment is
   an input error: an exponent field of an operand is 0 or 2047, the exact product is below
   2^-1022 in magnitude, or the rounded product is 2^1024 or more.
2. Python's float, the binary64 multiplication of the C compiler and the processor that run
   Python: struct packs the two bit patterns as doubles, `*` multiplies them, and struct
   unpacks the result. On the domain there is no NaN, so the bits are determined.

Usage: check_vectors.py VECTORS_FILE. Exit code 0 if every line agrees with both, 1 otherwise,
2 on a usage or input error.
"""
import struct
import sys
from fractions import Fraction


def fields(x):
    return x >> 63, (x >> 52) & 0x7FF, x & ((1 << 52) - 1)


def by_fraction(a, b):
    """The bits of the correctly rounded product, or None outside the domain."""
    sa, ea, ta = fields(a)
    sb, eb, tb = fields(b)
    if ea in (0, 2047) or eb in (0, 2047):
        return None
    va = Fraction((1 << 52) + ta) * Fraction(2) ** (ea - 1075)
    vb = Fraction((1 << 52) + tb) * Fraction(2) ** (eb - 1075)
    exact = va * vb
    if exact < Fraction(1, 2**1022):
        return None
    # The exponent e of the last of 53 significant bits: 2^52 <= exact / 2^e < 2^53.
    # A first value from the lengths of the numerator and the denominator is at most one off.
    e = exact.numerator.bit_length() - exact.denominator.bit_length() - 53
    while exact >= Fraction(2) ** (e + 53):
        e += 1
    while exact < Fraction(2) ** (e + 52):
        e -= 1
    scaled = exact / Fraction(2) ** e
    m = scaled.numerator // scaled.denominator
    rest = scaled - m
    if rest > Fraction(1, 2) or (rest == Fraction(1, 2) and m % 2 == 1):
        m += 1
    if m == 1 << 53:
        m, e = 1 << 52, e + 1
    if e > 971:
        return None
    return ((sa ^ sb) << 63) | ((e + 1075) << 52) | (m - (1 << 52))


def by_float(a, b):
    """The bits of the product computed by Python's float."""
    x = struct.unpack("<d", struct.pack("<Q", a))[0]
    y = struct.unpack("<d", struct.pack("<Q", b))[0]
    return struct.unpack("<Q", struct.pack("<d", x * y))[0]


def main():
    if len(sys.argv) != 2:
        print("usage: check_vectors.py VECTORS_FILE", file=sys.stderr)
        return 2
    path = sys.argv[1]
    count = bad_fraction = bad_float = 0
    with open(path) as f:
        for number, line in enumerate(f, 1):
            head, sep, tail = line.strip().partition(" = ")
            name, *args = head.split()
            results = tail.split()
            try:
                if not sep or name != "mul" or len(args) != 4 or len(results) != 2:
                    raise ValueError("expected 'mul A_HI A_LO B_HI B_LO = R_HI R_LO'")
                if any(len(w) != 8 for w in args + results):
                    raise ValueError("a word is not eight hexadecimal digits")
                words = [int(w, 16) for w in args + results]
            except ValueError as e:
                print(f"{path}:{number}: {e}", file=sys.stderr)
                return 2
            a = (words[0] << 32) | words[1]
            b = (words[2] << 32) | words[3]
            got = (words[4] << 32) | words[5]
            want = by_fraction(a, b)
            if want is None:
                print(f"{path}:{number}: the operands are outside the domain", file=sys.stderr)
                return 2
            count += 1
            if got != want:
                bad_fraction += 1
                print(f"{path}:{number}: {head}: vector {got:016x}, fractions {want:016x}")
            host = by_float(a, b)
            if got != host:
                bad_float += 1
                print(f"{path}:{number}: {head}: vector {got:016x}, float {host:016x}")
    if count == 0:
        print(f"no vectors in {path}", file=sys.stderr)
        return 2
    print(f"vectors compared with Python's fractions module: {count}, {bad_fraction} mismatches")
    print(f"vectors compared with Python's float: {count}, {bad_float} mismatches")
    return 1 if bad_fraction or bad_float else 0


if __name__ == "__main__":
    sys.exit(main())
