#!/usr/bin/env python3
"""Compare the vectors of `lake exe generate vectors` and `lake exe generate rational-vectors`
with Python's integers and its fractions module.

Lines of the fixed-limb programs, in decimal u32 words:

    add4 a0 a1 a2 a3 b0 b1 b2 b3 = r0 r1 r2 r3 carry
    mul2 a0 a1 b0 b1 = r0 r1 r2 r3

Lines of the rational operations:

    q_add NUM DEN NUM DEN = NUM DEN
    q_mul NUM DEN NUM DEN = NUM DEN
    q_div NUM DEN NUM DEN = NUM DEN      (or `= none`)

where NUM is a sign (`+` or `-`) followed by the limbs of the magnitude, least significant
first, in decimal and separated by commas (no limb for an empty list), and DEN is `u` followed
by limbs in the same way.

The expected results are computed here from the numbers that the limbs denote, with Python's
int (sums and products of any size) and fractions.Fraction (which reduces to lowest terms with
a positive denominator); a result of a rational operation must be the one canonical encoding of
the expected fraction: no zero limb at the upper end, the empty list for zero, and `+` for a
zero numerator. This shares no code with the Lean definitions, which work limb by limb.

Usage: check_vectors.py VECTORS_FILE.... Exit code 0 if every line agrees, 1 otherwise, 2 on a
usage or input error.
"""
import sys
from fractions import Fraction

BASE = 2**32


def number(limbs):
    """The number of a list of limbs, least significant first."""
    return sum(limb * BASE**i for i, limb in enumerate(limbs))


def limbs_of(n, count=None):
    """The limbs of n: exactly `count` of them, or as few as possible (none for 0)."""
    out = []
    while n > 0 if count is None else len(out) < count:
        out.append(n % BASE)
        n //= BASE
    if n != 0:
        raise ValueError("the number does not fit the limbs")
    return out


def parse_limbs(text):
    limbs = [int(x) for x in text.split(",")] if text else []
    if any(not 0 <= limb < BASE for limb in limbs):
        raise ValueError(f"a limb is not a u32: {text}")
    return limbs


def parse_num(token):
    if token[:1] not in ("+", "-"):
        raise ValueError(f"expected a signed integer: {token}")
    magnitude = number(parse_limbs(token[1:]))
    return -magnitude if token[0] == "-" else magnitude


def parse_den(token):
    if token[:1] != "u":
        raise ValueError(f"expected a denominator: {token}")
    return number(parse_limbs(token[1:]))


def show(value):
    """The canonical encoding of a fraction, as the two tokens of a result."""
    num, den = value.numerator, value.denominator
    sign = "-" if num < 0 else "+"
    return [sign + ",".join(map(str, limbs_of(abs(num)))), "u" + ",".join(map(str, limbs_of(den)))]


def expected(name, args):
    """The expected result tokens of one line."""
    if name == "add4":
        words = [int(x) for x in args]
        total = number(words[:4]) + number(words[4:])
        return [str(x) for x in limbs_of(total, 5)]
    if name == "mul2":
        words = [int(x) for x in args]
        return [str(x) for x in limbs_of(number(words[:2]) * number(words[2:]), 4)]
    if name in ("q_add", "q_mul", "q_div"):
        an, ad, bn, bd = parse_num(args[0]), parse_den(args[1]), parse_num(args[2]), parse_den(args[3])
        if ad == 0 or bd == 0:
            raise ValueError("a denominator is zero: the operations are not specified there")
        a, b = Fraction(an, ad), Fraction(bn, bd)
        if name == "q_add":
            return show(a + b)
        if name == "q_mul":
            return show(a * b)
        return ["none"] if bn == 0 else show(a / b)
    raise ValueError(f"unknown function {name}")


ARITY = {"add4": 8, "mul2": 4, "q_add": 4, "q_mul": 4, "q_div": 4}


def main():
    if len(sys.argv) < 2:
        print("usage: check_vectors.py VECTORS_FILE...", file=sys.stderr)
        return 2
    counts = {"fixed": [0, 0], "rational": [0, 0]}
    for path in sys.argv[1:]:
        with open(path) as f:
            for number_, line in enumerate(f, 1):
                head, sep, tail = line.strip().partition(" = ")
                name, *args = head.split()
                if not sep or name not in ARITY or len(args) != ARITY[name]:
                    print(f"{path}:{number_}: expected 'name args = results'", file=sys.stderr)
                    return 2
                try:
                    want = expected(name, args)
                except ValueError as e:
                    print(f"{path}:{number_}: {e}", file=sys.stderr)
                    return 2
                got = tail.split()
                kind = counts["rational" if name.startswith("q_") else "fixed"]
                kind[0] += 1
                if got != want:
                    kind[1] += 1
                    if sum(c[1] for c in counts.values()) <= 5:
                        print(f"{path}:{number_}: {head}: vector {got}, Python {want}")
    if counts["fixed"][0] == 0 or counts["rational"][0] == 0:
        print("no vectors of the fixed-limb programs or none of the rational operations", file=sys.stderr)
        return 2
    print(f"fixed-limb vectors compared with Python's int: {counts['fixed'][0]}, {counts['fixed'][1]} mismatches")
    print(f"rational vectors compared with Python's fractions module: {counts['rational'][0]}, "
          f"{counts['rational'][1]} mismatches")
    return 1 if counts["fixed"][1] or counts["rational"][1] else 0


if __name__ == "__main__":
    sys.exit(main())
