#!/usr/bin/env python3
"""Compare the vectors and the rounding lines of `lake exe generate` with Python.

The expected results are computed here from the statements, with Python's int and fractions;
nothing is shared with the Lean definitions.

Vectors (`generate vectors`), words in decimal:

* `seed = V`: 1.
* `step X = Y`: xorshift32 with the shifts 13, 17, 5 on a 32-bit word.
* `state X = R`: `none` for 0, the word otherwise.
* `next X = Y`: only for a nonzero X, the same word as `step`.

The vectors must contain the seed, the rejected input `state 0 = none`, an accepted `state`
line and a `next` line, and no `next 0`.

Rounding lines (`generate rounding`), binary32 values as 8 hexadecimal digits. Every value is
a finite non-negative one, read as an exact fraction; `rne` below rounds a non-negative fraction
to binary32, to nearest with ties to even, with subnormals.

* `round P/Q unit = H`: P/Q units of 2^-149, rounded.
* `mul A B = H`: the exact product of the two values, rounded.
* `mul_checked A B = R`: the same, or `none` when the rounded product is zero.
* `sub_of_u32 M N = H`: the integers M >= N each rounded, then their exact difference rounded.
* `of_u32 N = H`: the integer N rounded.
* `as_u32 A = N`: the value truncated to an integer, in decimal.

Usage: check_vectors.py VECTORS_FILE ROUNDING_FILE. Exit code 0 if every line agrees and the
coverage is complete, 1 otherwise, 2 on a usage or input error.
"""
import sys
from fractions import Fraction

WORD = 2**32
UNIT = Fraction(1, 2**149)
INF = 0x7F800000


def xorshift32(x):
    x ^= (x << 13) % WORD
    x ^= x >> 17
    x ^= (x << 5) % WORD
    return x


def rne(value):
    """The bits of the binary32 value nearest to the fraction `value` >= 0, ties to even."""
    units = value / UNIT
    e = max(0, (units.numerator // units.denominator).bit_length() - 24)
    scaled = units / 2**e
    m = scaled.numerator // scaled.denominator
    rest = scaled - m
    if rest > Fraction(1, 2) or (rest == Fraction(1, 2) and m % 2 == 1):
        m += 1
    return min(e * 2**23 + m, INF)


def value(bits):
    """The fraction that the bits of a finite non-negative binary32 value represent."""
    if not 0 <= bits < INF:
        raise ValueError(f"not a finite non-negative binary32 value: {bits:08x}")
    e, f = bits >> 23, bits % 2**23
    return f * UNIT if e == 0 else (f + 2**23) * 2 ** (e - 1) * UNIT


def hex8(bits):
    return f"{bits:08x}"


def vector(fields):
    """The expected right side of a vector line, or None when the line must not exist."""
    name, args = fields[0], [int(a) for a in fields[1:]]
    if any(not 0 <= a < WORD for a in args):
        raise ValueError("not a u32")
    if name == "seed" and not args:
        return "1"
    if len(args) != 1:
        raise ValueError("expected one word")
    x = args[0]
    if name == "step":
        return str(xorshift32(x))
    if name == "state":
        return "none" if x == 0 else str(x)
    if name == "next":
        return None if x == 0 else str(xorshift32(x))
    raise ValueError("unknown name")


def rounding(fields):
    """The expected right side of a rounding line."""
    name, args = fields[0], fields[1:]
    if name == "round" and len(args) == 2 and args[1] == "unit":
        p, q = args[0].split("/")
        return hex8(rne(Fraction(int(p), int(q)) * UNIT))
    if name in ("mul", "mul_checked") and len(args) == 2:
        r = rne(value(int(args[0], 16)) * value(int(args[1], 16)))
        return "none" if name == "mul_checked" and r == 0 else hex8(r)
    if name == "sub_of_u32" and len(args) == 2:
        m, n = int(args[0]), int(args[1])
        if not 0 <= n <= m < WORD:
            raise ValueError("expected u32 words M >= N")
        return hex8(rne(value(rne(Fraction(m))) - value(rne(Fraction(n)))))
    if name == "of_u32" and len(args) == 1:
        return hex8(rne(Fraction(int(args[0]))))
    if name == "as_u32" and len(args) == 1:
        v = value(int(args[0], 16))
        return str(min(v.numerator // v.denominator, WORD - 1))
    raise ValueError("unknown line")


def compare(path, expected, label):
    """Compare each line `left = right` of the file; return (lines, mismatches, lefts)."""
    count = mismatches = 0
    lefts = {}
    with open(path) as f:
        for number, line in enumerate(f, 1):
            left, sep, got = line.rstrip("\n").partition(" = ")
            try:
                if not sep:
                    raise ValueError("expected 'left = right'")
                want = expected(left.split(" "))
            except (ValueError, ZeroDivisionError) as e:
                print(f"{path}: line {number}: {e}", file=sys.stderr)
                sys.exit(2)
            count += 1
            lefts[left] = got
            if got != want:
                mismatches += 1
                if mismatches <= 5:
                    print(f"line {number}: {left}: {label} {got}, Python {want}")
    if count == 0:
        print(f"{path}: no lines", file=sys.stderr)
        sys.exit(2)
    return count, mismatches, lefts


def main():
    if len(sys.argv) != 3:
        print("usage: check_vectors.py VECTORS_FILE ROUNDING_FILE", file=sys.stderr)
        return 2
    count, mismatches, lefts = compare(sys.argv[1], vector, "vector")
    print(f"Lean vectors compared with Python's int: {count}, {mismatches} mismatches")
    status = 1 if mismatches else 0
    missing = [left for left in ("seed", "state 0", "state 1", "next 1") if left not in lefts]
    if missing or "next 0" in lefts:
        print(f"the vectors do not cover {missing}, or have a line next 0")
        status = 1
    else:
        print("the vectors cover the seed, the rejected word 0, an accepted word and a refined step")
    count, mismatches, _ = compare(sys.argv[2], rounding, "line")
    print(f"Lean rounding lines compared with Python's fractions: {count}, {mismatches} mismatches")
    return 1 if mismatches else status


if __name__ == "__main__":
    sys.exit(main())
