#!/usr/bin/env python3
"""Check the f64 reference of the exp sweeps against e^x computed with the decimal module.

Usage: check_reference.py REFERENCE_FILE [UNDECIDED_FILE]
       check_reference.py outside-wgsl FILE

REFERENCE_FILE has lines "x r" (decimal bit patterns): x an f32, r the f64 that Rust's f64::exp
gave for it (sweep_cpu reference). For each line, e^x is computed from the exact value of x with
Python's decimal module at 60 significant digits, and r must be within 2^-50 relative of it.
That is the margin that exp_check.rs assumes of its reference when it leaves a result
undecided.

UNDECIDED_FILE (optional) has lines "x z" (f32 bit patterns) that the sweep could not classify
against the Rust bound of 1 ULP; each is classified here with the decimal reference, and every
one outside the bound fails the check.

Prints "reference: N inputs, largest difference D (relative, units of 2^-53)" and, with
UNDECIDED_FILE, "undecided: N inputs, V outside the bound". Exit code 0 if every reference is
within the margin and no undecided input is outside the bound, 1 otherwise, 2 on a usage error.

`outside-wgsl FILE` confirms, with the decimal reference alone, results that the GPU host found
outside WGSL's bound: each line "x z" (decimal bit patterns) must be more than 3 + 2|x| ULP from
e^x. Prints "outside-wgsl: N inputs, C confirmed outside 3 + 2|x| ULP"; exit code 0 if N > 0 and
C = N, 1 otherwise.
"""

import struct
import sys
from decimal import Decimal, getcontext
from fractions import Fraction

getcontext().prec = 60


def f32(bits):
    return struct.unpack("<f", struct.pack("<I", bits))[0]


def f64(bits):
    return struct.unpack("<d", struct.pack("<Q", bits))[0]


def exact(x):
    """The float x as an exact Decimal (every binary fraction is a finite decimal)."""
    return Decimal(Fraction(x).numerator) / Decimal(Fraction(x).denominator)


def exp_decimal(x):
    return exact(x).exp()


def ulp_of(t):
    """WGSL's ULP of a positive Decimal t in the normal range of f32: the distance between the
    two f32 values around t (the smaller neighbour distance if t is one)."""
    f = struct.unpack("<f", struct.pack("<f", float(t)))[0]
    b = struct.unpack("<I", struct.pack("<f", f))[0]
    fd = exact(f)
    up = exact(f32(b + 1))
    down = exact(f32(b - 1))
    if fd == t:
        return min(up - fd, fd - down)
    if fd < t:
        return up - fd
    return fd - down


def outside_wgsl(path):
    """Each line "x z" of path must be outside 3 + 2|x| ULP of e^x by the decimal reference."""
    n = 0
    inside = 0
    for line in open(path):
        xs, zs = line.split()
        x = f32(int(xs))
        e = exp_decimal(x)
        err = abs(exact(f32(int(zs))) - e) / ulp_of(e)
        n += 1
        if err <= 3 + 2 * abs(exact(x)):
            inside += 1
            print(f"within the bound: x {int(xs):08x}, z {int(zs):08x}, {float(err):.4f} ULP")
    print(f"outside-wgsl: {n} inputs, {n - inside} confirmed outside 3 + 2|x| ULP")
    return 0 if n > 0 and inside == 0 else 1


def main():
    if len(sys.argv) == 3 and sys.argv[1] == "outside-wgsl":
        return outside_wgsl(sys.argv[2])
    if len(sys.argv) not in (2, 3):
        print(__doc__, file=sys.stderr)
        return 2
    margin = Decimal(2) ** -50
    worst = Decimal(0)
    n = 0
    bad = 0
    with open(sys.argv[1]) as f:
        for line_no, line in enumerate(f, 1):
            xs, rs = line.split()
            x = f32(int(xs))
            r = f64(int(rs))
            e = exp_decimal(x)
            rel = abs(Decimal(r) - e) / e
            worst = max(worst, rel)
            n += 1
            if rel > margin:
                bad += 1
                if bad <= 5:
                    print(f"mismatch: line {line_no}, x {int(xs):08x}, reference {r!r}, e^x {e}")
    print(f"reference: {n} inputs, largest difference {float(worst * 2 ** 53):.3f} (relative, units of 2^-53)")
    if len(sys.argv) == 3:
        m = 0
        outside = 0
        with open(sys.argv[2]) as f:
            for line in f:
                xs, zs = line.split()
                x = f32(int(xs))
                z = f32(int(zs))
                e = exp_decimal(x)
                m += 1
                if abs(Decimal(z) - e) > ulp_of(e):
                    outside += 1
                    print(f"undecided input outside the bound: x {int(xs):08x}, z {int(zs):08x}")
        print(f"undecided: {m} inputs, {outside} outside the bound")
        bad += outside
    return 0 if bad == 0 else 1


if __name__ == "__main__":
    sys.exit(main())
