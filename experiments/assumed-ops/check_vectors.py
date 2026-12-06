#!/usr/bin/env python3
"""Check the Lean vectors of the channel against an independent implementation in Python.

Usage: check_vectors.py VECTORS_FILE

Each line of VECTORS_FILE (`lake exe generate vectors`) is "paper wash v k y pw", decimal f32
bit patterns. Here y = 0.0 - v * k and pw = paper * wash are computed from IEEE 754: the exact
product of two f32 values has at most 48 significant bits, so Python's binary64 product is exact,
and one conversion to f32 (struct, round to nearest, ties to even) rounds it once; 0.0 - a is
computed the same way. Results are compared bit for bit, except that a NaN equals any NaN.

Prints "Lean vectors equal to the Python implementation: N lines, M mismatches" and exits with 0
if M is 0, 1 otherwise (with "mismatch: line L ..." for each), 2 on a usage error.
"""

import math
import struct
import sys


def f32(bits):
    return struct.unpack("<f", struct.pack("<I", bits))[0]


def bits(x):
    return struct.unpack("<I", struct.pack("<f", x))[0]


def same(a, b):
    return (math.isnan(f32(a)) and math.isnan(f32(b))) or a == b


def main():
    if len(sys.argv) != 2:
        print(__doc__, file=sys.stderr)
        return 2
    n = 0
    bad = 0
    with open(sys.argv[1]) as f:
        for line_no, line in enumerate(f, 1):
            p, w, v, k, y, pw = (int(s) for s in line.split())
            a = bits(f32(v) * f32(k))
            want_y = bits(0.0 - f32(a))
            want_pw = bits(f32(p) * f32(w))
            n += 1
            if not (same(y, want_y) and same(pw, want_pw)):
                bad += 1
                print(f"mismatch: line {line_no}, y {y} (python {want_y}), pw {pw} (python {want_pw})")
    print(f"Lean vectors equal to the Python implementation: {n} lines, {bad} mismatches")
    return 0 if bad == 0 else 1


if __name__ == "__main__":
    sys.exit(main())
