#!/usr/bin/env python3
"""Evaluate the rows of `lake exe generate rows` and `generate counterexamples` in Python.

Each line is `name w1 w2 ...`: the name of a specification and the words of a test case, each
`0x` and eight hexadecimal digits. No line carries an output. For every line this script
evaluates the precondition and the relation of the specification on models written here with
Python's int and Fraction; it shares no code with the Lean definitions:

* u32_saturating_add is min(a + b, 2^32 - 1) and u32_wrapping_add is (a + b) mod 2^32;
* u32_to_i32_saturating is x below 2^31 and 2^31 - 1 from there on, and i32_to_u32_saturating
  is y below 2^31 and 0 from there on;
* f32_add and f32_sub are the sum and the difference of IEEE 754 binary32 with roundTiesToEven:
  the exact rational result rounded here (`round_f32`), an exact zero sum negative only when
  both addends are negative, and a NaN result the bits 0x7FC00000.

The specifications (test case; precondition; source input; follow-up input; relation):

* u32_saturating_add_comm, u32_wrapping_add_comm: a b; none; (a, b); (b, a); equal outputs.
* u32_saturating_add_mono: a c b; a <= c; (a, b); (c, b); source output <= follow-up output.
* u32_wrapping_add_mono: the same with the precondition a <= c and c + b < 2^32.
* sign_saturating_round_trip: x; x < 2^31; x to the encoder; its output to the decoder; the
  decoder's output is x.
* f32_add_comm: x y; none; (x, y); (y, x); equal bits, or two NaNs.
* f32_add_sub_tolerance: x y; biased exponents in [117, 137); (x, y) to f32_add; (s, y) to
  f32_sub with s the source output; the result d is finite and
  2 |d - x| <= ulp(x + y) + ulp(d), where x + y is the exact sum and ulp(v) is 2^-149 times
  2^max(0, floor(log2 n) - 23) for |v| = n * 2^-149 (n = 0 counts as floor(log2 n) = 0).
* f32_add_sub_identity: x y; both finite; as above; d has the bits of x. Refuted: it has
  counterexample rows only.

No row of ROWS and COUNTEREXAMPLES carries an output. Every row of ROWS must satisfy its precondition and its relation, and every specification that
holds must have a row; every row of COUNTEREXAMPLES must fail its relation. For
f32_add_sub_tolerance the script also requires what relations_cpu.rs relies on: the result is a
multiple of 2^-33 with a magnitude below 2^30.

Every line of BOUNDARY is `f32_add_sub_tolerance x y d verdict`: operands in the range, a result
d that is given, not computed, and what the tolerance says of it: `accept` (the relation holds
and d is a multiple of 2^-33 below 2^30), `reject` (the relation fails) or `off-grid` (the
relation holds and d is not such a multiple). The verdict computed here must be the stated one.

Usage: check_relations.py ROWS COUNTEREXAMPLES BOUNDARY. Exit code 0 if every line is as required, 1
otherwise, 2 on a usage or input error.
"""
import sys
from fractions import Fraction

WORD = 2**32
NAN = 0x7FC00000
UNIT = Fraction(1, 2**149)


def sat_add(a, b):
    return min(a + b, WORD - 1)


def wrap_add(a, b):
    return (a + b) % WORD


def encode(x):
    return x if x < 2**31 else 2**31 - 1


def decode(y):
    return y if y < 2**31 else 0


def exp_field(w):
    return (w >> 23) & 0xFF


def is_nan(w):
    return exp_field(w) == 255 and w & 0x7FFFFF != 0


def is_inf(w):
    return exp_field(w) == 255 and w & 0x7FFFFF == 0


def is_finite(w):
    return exp_field(w) != 255


def value(w):
    """The rational value of a finite bit pattern."""
    e, f = exp_field(w), w & 0x7FFFFF
    mag = Fraction(f, 2**149) if e == 0 else Fraction(2**23 + f) * Fraction(2) ** (e - 150)
    return -mag if w >> 31 else mag


def round_f32(v):
    """The bits of the binary32 value nearest to the non-zero rational v, ties to even."""
    sign = 0x80000000 if v < 0 else 0
    mag = abs(v)
    e = -126
    while mag >= Fraction(2) ** (e + 1):
        e += 1
    quantum = Fraction(2) ** (e - 23)
    n = round(mag / quantum)  # Fraction rounds half to even.
    if n == 2**24:
        n, e = 2**23, e + 1
    if e > 127:
        return sign | 0x7F800000
    if n < 2**23:  # Subnormal: e is -126.
        return sign | n
    return sign | ((e + 127) << 23) | (n - 2**23)


def f32_add(x, y):
    if is_nan(x) or is_nan(y):
        return NAN
    if is_inf(x):
        return NAN if is_inf(y) and (x >> 31) != (y >> 31) else x
    if is_inf(y):
        return y
    s = value(x) + value(y)
    if s == 0:
        return 0x80000000 if (x >> 31) and (y >> 31) else 0
    return round_f32(s)


def f32_sub(x, y):
    return f32_add(x, y ^ 0x80000000)


def ulp_units(v):
    """The spacing of binary32 values at |v|, in units of 2^-149."""
    n = abs(v) / UNIT
    assert n.denominator == 1
    n = int(n)
    return 2 ** max(0, (n.bit_length() - 1 if n else 0) - 23)


def in_range(w):
    return 117 <= exp_field(w) < 137


def within(x, y, d):
    if not is_finite(d):
        return False
    lhs = 2 * abs(value(d) - value(x)) / UNIT
    return lhs <= ulp_units(value(x) + value(y)) + ulp_units(value(d))


def on_grid(d):
    """d is a multiple of 2^-33 with a magnitude below 2^30."""
    return is_finite(d) and (value(d) * 2**33).denominator == 1 and abs(value(d)) < 2**30


def comm(f):
    return 2, lambda a, b: True, lambda a, b: f(a, b) == f(b, a)


def mono(f, extra):
    return (3, lambda a, c, b: a <= c and extra(a, c, b),
            lambda a, c, b: f(a, b) <= f(c, b))


def same_f32(u, v):
    return u == v or (is_nan(u) and is_nan(v))


# name -> (number of words, precondition, relation, has rows)
SPECS = {
    "u32_saturating_add_comm": comm(sat_add) + (True,),
    "u32_wrapping_add_comm": comm(wrap_add) + (True,),
    "u32_saturating_add_mono": mono(sat_add, lambda a, c, b: True) + (True,),
    "u32_wrapping_add_mono": mono(wrap_add, lambda a, c, b: c + b < WORD) + (True,),
    "sign_saturating_round_trip": (1, lambda x: x < 2**31, lambda x: decode(encode(x)) == x, True),
    "f32_add_comm": (2, lambda x, y: True, lambda x, y: same_f32(f32_add(x, y), f32_add(y, x)), True),
    "f32_add_sub_tolerance": (2, lambda x, y: in_range(x) and in_range(y),
                              lambda x, y: within(x, y, f32_sub(f32_add(x, y), y)), True),
    "f32_add_sub_identity": (2, lambda x, y: is_finite(x) and is_finite(y),
                             lambda x, y: f32_sub(f32_add(x, y), y) == x, False),
}


def read(path):
    """The lines of a file as (number, name, words)."""
    out = []
    with open(path) as f:
        for number, line in enumerate(f, 1):
            fields = line.split()
            if not fields or fields[0] not in SPECS:
                sys.exit(f"{path}: line {number}: expected the name of a specification")
            name = fields[0]
            try:
                words = [int(x, 16) for x in fields[1:]]
            except ValueError:
                sys.exit(f"{path}: line {number}: not a hexadecimal word")
            if len(words) != SPECS[name][0] or any(not 0 <= w < WORD for w in words) \
                    or any(len(x) != 10 or not x.startswith("0x") for x in fields[1:]):
                sys.exit(f"{path}: line {number}: expected {SPECS[name][0]} words of 32 bits")
            out.append((number, name, words))
    if not out:
        sys.exit(f"{path}: no rows")
    return out


def show(name, words):
    return name + "(" + ", ".join(f"0x{w:08X}" for w in words) + ")"


def main():
    if len(sys.argv) != 4:
        print("usage: check_relations.py ROWS COUNTEREXAMPLES BOUNDARY", file=sys.stderr)
        return 2
    status = 0

    rows = read(sys.argv[1])
    mismatches = off_grid = 0
    seen = set()
    for number, name, words in rows:
        _, pre, rel, _ = SPECS[name]
        seen.add(name)
        if not pre(*words):
            mismatches += 1
            print(f"line {number}: {show(name, words)}: the precondition is false in Python")
        elif not rel(*words):
            mismatches += 1
            print(f"line {number}: {show(name, words)}: the relation is false in Python")
        elif name == "f32_add_sub_tolerance" and not on_grid(f32_sub(f32_add(*words), words[1])):
            off_grid += 1
            print(f"line {number}: {show(name, words)}: the result is not a multiple of 2^-33 below 2^30")
    print(f"rows evaluated in Python: {len(rows)}, {mismatches} mismatches")
    missing = sorted(n for n, s in SPECS.items() if s[3] and n not in seen)
    if missing:
        print(f"specifications without a row: {missing}")
    else:
        print("every specification that holds has at least one row")
    if mismatches or off_grid or missing:
        status = 1

    counter = read(sys.argv[2])
    mismatches = 0
    for number, name, words in counter:
        if SPECS[name][2](*words):
            mismatches += 1
            print(f"line {number}: {show(name, words)}: the relation is true in Python")
    print(f"counterexamples evaluated in Python: {len(counter)}, {mismatches} mismatches")
    if mismatches:
        status = 1

    count = mismatches = 0
    with open(sys.argv[3]) as f:
        for number, line in enumerate(f, 1):
            fields = line.split()
            try:
                words = [int(x, 16) for x in fields[1:4]]
            except ValueError:
                words = []
            if len(fields) != 5 or fields[0] != "f32_add_sub_tolerance" or len(words) != 3 \
                    or fields[4] not in ("accept", "reject", "off-grid") \
                    or not (in_range(words[0]) and in_range(words[1])):
                sys.exit(f"{sys.argv[3]}: line {number}: expected 'f32_add_sub_tolerance x y d verdict'")
            x, y, d = words
            got = "reject" if not within(x, y, d) else "accept" if on_grid(d) else "off-grid"
            count += 1
            if got != fields[4]:
                mismatches += 1
                print(f"line {number}: {show(fields[0], words)}: the verdict is {got} in Python, stated {fields[4]}")
    if count == 0:
        sys.exit(f"{sys.argv[3]}: no rows")
    print(f"boundary rows evaluated in Python: {count}, {mismatches} mismatches")
    if mismatches:
        status = 1
    return status


if __name__ == "__main__":
    sys.exit(main())
