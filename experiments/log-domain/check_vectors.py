#!/usr/bin/env python3
"""Compare the vectors of `lake exe generate vectors` with a model written here on Python's
integers.

Lines, in decimal u32 words:

    lns_mul A B = R        lns_div A B = R        add A B = R
    prod A1 ... An = R     sum A1 ... An = R      encode P Q = R   (or `= none`)

A word is 0 (zero), sign * 65536 + (e + 32768) for the value +-2^(e/64) with |e| <= 32767,
0x80000000 (overflow), 0x80000001 (underflow) or 0x80000002 (division by zero).

What is computed here, and how it differs from the Lean definitions:

* The exponent that a sum adds, the integer nearest to 64 * log2(1 + 2^(-d/64)), and the one
  that a difference subtracts, the integer nearest to -64 * log2(1 - 2^(-d/64)), are not read
  from the Lean tables. They are found by comparing integer powers of an enclosure
  L / 2^160 <= 2^(1/64) <= (L + 1) / 2^160, with L the integer 64th root of 2 * 2^(64 * 160)
  computed here; a comparison that the enclosure does not decide stops the script. (The Lean
  certificates use an enclosure with denominator 2^96 and check given tables.) For d >= 512
  both are 0, because (1 + 2^-8)^128 < 2 and (1 - 2^-8)^128 > 1/2, which is asserted with
  exact fractions.
* The exponent of `encode P Q` is found by search from a floating-point estimate, with the
  test 2^(2e - 1) * Q^128 <= P^128 <= 2^(2e + 1) * Q^128 on integers; exactly one exponent
  must pass. (Lean computes it from bit lengths.)
* The product, the quotient, the range test and the propagation of exceptional cases are
  written on signed integers, not on words.

Usage: check_vectors.py VECTORS_FILE. Exit code 0 if every line agrees, 1 otherwise, 2 on a
usage or input error.
"""
import math
import sys
from fractions import Fraction

E_MAX = 32767
OVERFLOW, UNDERFLOW, DIV_BY_ZERO = "overflow", "underflow", "div_by_zero"
EXCEPTIONAL = {0x80000000: OVERFLOW, 0x80000001: UNDERFLOW, 0x80000002: DIV_BY_ZERO}
ZERO = ("zero",)

BITS = 160
DEN = 1 << BITS


def integer_root(n, k):
    """The largest integer r with r^k <= n."""
    lo, hi = 0, 1 << (n.bit_length() // k + 1)
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if mid**k <= n:
            lo = mid
        else:
            hi = mid - 1
    return lo


LOW = integer_root(2 * DEN**64, 64)
HIGH = LOW + 1
assert LOW**64 <= 2 * DEN**64 < HIGH**64
assert Fraction(2**8 + 1, 2**8) ** 128 < 2 and Fraction(2**8 - 1, 2**8) ** 128 > Fraction(1, 2)


def power_le_square(n, d, sign):
    """Whether s^n <= (s^d + sign)^2 for s = 2^(1/64), n an integer; the enclosure must decide."""
    m = max(-n, 0)
    n += m
    # s^n <= (s^d + sign)^2 * s^m, with every power of the enclosure scaled to integers
    left_lo, left_hi = LOW**n * DEN ** (2 * d + m), HIGH**n * DEN ** (2 * d + m)
    right_lo = (LOW**d + sign * DEN**d) ** 2 * LOW**m * DEN**n
    right_hi = (HIGH**d + sign * DEN**d) ** 2 * HIGH**m * DEN**n
    if left_hi <= right_lo:
        return True
    if left_lo > right_hi:
        return False
    sys.exit(f"the enclosure of 2^(1/64) does not decide a comparison (n={n - m}, d={d})")


_add, _sub = {}, {}


def add_entry(d):
    """The integer nearest to 64 * log2(1 + 2^(-d/64))."""
    if d >= 512:
        return 0
    if d not in _add:
        t = 0
        # T is too small while s^(2T + 1) <= (1 + s^-d)^2, i.e. s^(2T + 1 + 2d) <= (s^d + 1)^2
        while power_le_square(2 * t + 1 + 2 * d, d, 1):
            t += 1
        _add[d] = t
    return _add[d]


def sub_entry(d):
    """The integer nearest to -64 * log2(1 - 2^(-d/64)), for d >= 1."""
    if d >= 512:
        return 0
    if d not in _sub:
        u = 0
        # U is too small while (1 - s^-d)^2 <= s^(-2U - 1), i.e. not s^(2d - 2U - 1) <= (s^d - 1)^2
        while not power_le_square(2 * d - 2 * u - 1, d, -1):
            u += 1
        _sub[d] = u
    return _sub[d]


def decode(word):
    """The result that a word encodes."""
    if word in EXCEPTIONAL:
        return EXCEPTIONAL[word]
    if word == 0:
        return ZERO
    sign, field = divmod(word, 65536)
    if sign > 1 or field == 0:
        raise ValueError(f"the word {word} encodes nothing")
    return (sign == 1, field - 32768)


def encode_result(r):
    if r == ZERO:
        return 0
    if isinstance(r, str):
        return next(w for w, name in EXCEPTIONAL.items() if name == r)
    neg, e = r
    return (65536 if neg else 0) + e + 32768


def fit(neg, e):
    if e > E_MAX:
        return OVERFLOW
    if e < -E_MAX:
        return UNDERFLOW
    return (neg, e)


def mul(a, b):
    if a == ZERO or b == ZERO:
        return ZERO
    return fit(a[0] != b[0], a[1] + b[1])


def div(a, b):
    if b == ZERO:
        return DIV_BY_ZERO
    if a == ZERO:
        return ZERO
    return fit(a[0] != b[0], a[1] - b[1])


def add(a, b):
    if a == ZERO:
        return b
    if b == ZERO:
        return a
    big, small = (a, b) if a[1] >= b[1] else (b, a)
    d = big[1] - small[1]
    if a[0] == b[0]:
        return fit(big[0], big[1] + add_entry(d))
    if d == 0:
        return ZERO
    return fit(big[0], big[1] - sub_entry(d))


def lifted(op, x, y):
    """The first exceptional operand, else the operation."""
    if isinstance(x, str):
        return x
    if isinstance(y, str):
        return y
    return op(x, y)


def fold(op, start, values):
    acc = start
    for v in values:
        acc = lifted(op, acc, v)
    return acc


def nearest_exponent(p, q):
    """The exponent e with 2^(2e - 1) * q^128 <= p^128 <= 2^(2e + 1) * q^128."""
    a, b = p**128, q**128

    def passes(e):
        lower = 2 ** (2 * e - 1) * b <= a if 2 * e - 1 >= 0 else b <= 2 ** (1 - 2 * e) * a
        upper = a <= 2 ** (2 * e + 1) * b if 2 * e + 1 >= 0 else 2 ** (-(2 * e + 1)) * a <= b
        return lower and upper

    estimate = round(64 * (math.log2(p) - math.log2(q)))
    found = [e for e in range(estimate - 3, estimate + 4) if passes(e)]
    if len(found) != 1:
        sys.exit(f"encode {p} {q}: {len(found)} exponents pass the test near {estimate}")
    return found[0]


def expected(name, args):
    """The expected result word of a line, or None for `none`."""
    if name == "encode":
        p, q = args
        if p == 0 or q == 0:
            return None
        return encode_result(fit(False, nearest_exponent(p, q)))
    values = [decode(w) for w in args]
    if name in ("lns_mul", "lns_div", "add"):
        if len(values) != 2:
            raise ValueError("two words expected")
        op = {"lns_mul": mul, "lns_div": div, "add": add}[name]
        return encode_result(lifted(op, values[0], values[1]))
    if name == "prod":
        return encode_result(fold(mul, (False, 0), values))
    if name == "sum":
        return encode_result(fold(add, ZERO, values))
    raise ValueError(f"unknown line {name}")


def main(argv):
    if len(argv) != 2:
        print("usage: check_vectors.py VECTORS_FILE", file=sys.stderr)
        return 2
    counts, mismatches = {}, 0
    with open(argv[1]) as f:
        for number, line in enumerate(f, 1):
            try:
                left, right = line.rstrip("\n").split(" = ")
                name, *rest = left.split()
                args = [int(x) for x in rest]
                got = None if right == "none" else int(right)
                want = expected(name, args)
            except ValueError as err:
                print(f"line {number}: {err}", file=sys.stderr)
                return 2
            counts[name] = counts.get(name, 0) + 1
            if got != want:
                mismatches += 1
                show = "none" if want is None else want
                print(f"line {number}: {left}: vector {right}, expected {show}")
    for name in sorted(counts):
        print(f"{name}: {counts[name]} lines")
    print(f"table entries computed: {len(_add)} of the sum, {len(_sub)} of the difference")
    print(f"Lean vectors compared with the Python model: {sum(counts.values())}, {mismatches} mismatches")
    return 1 if mismatches else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
