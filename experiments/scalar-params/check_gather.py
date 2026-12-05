"""Check the Lean vectors of the gather program (ScalarParams.Gather) against a direct Python
implementation, written from its description (README.md), not from the Lean model:

    o = min(k, 7);  dst[i] = (src[o + i] * s) + f32(k)  for i in 0 .. 8

with a u32 parameter k and an f32 parameter s; dst starts as 16 zeros and its cells 8 to 15 stay
zero. f32(k) and each operation are rounded once to binary32 with round-to-nearest-even (computed
in binary64, which holds every u32 and every product and sum of two binary32 values exactly or
with a single rounding that the conversion to binary32 does not double-round, since binary64 has
more than 2 * 24 + 2 significant bits). NaN results are compared as NaN.

Usage: python3 check_gather.py VECTORS_FILE. The first line is "scalar-params gather len 16 sets S";
each further line holds s, k, the 16 cells of src and the 16 cells of dst after the run, as decimal
bit patterns. Exit code 0 if every check passed, 1 otherwise.
"""
import math
import struct
import sys

LEN = 16


def f32(x):
    if not math.isfinite(x):
        return x
    try:
        return struct.unpack("<f", struct.pack("<f", x))[0]
    except OverflowError:
        return math.copysign(math.inf, x)


def value(b):
    return struct.unpack("<f", struct.pack("<I", b))[0]


def same(x, y):
    return (math.isnan(x) and math.isnan(y)) or struct.pack("<f", x) == struct.pack("<f", y)


def gather(s, k, src):
    o = min(k, 7)
    dst = [0.0] * LEN
    for i in range(8):
        dst[i] = f32(f32(src[o + i] * s) + f32(float(k)))
    return dst


def main():
    if len(sys.argv) != 2:
        print("usage: check_gather.py VECTORS_FILE", file=sys.stderr)
        return 2
    with open(sys.argv[1]) as fh:
        lines = fh.read().splitlines()
    head = lines[0].split()
    if head[:4] != ["scalar-params", "gather", "len", str(LEN)]:
        print(f"bad header: {lines[0]}", file=sys.stderr)
        return 1
    failures = 0
    ks = set()
    for no, line in enumerate(lines[1:], start=2):
        words = list(map(int, line.split()))
        if len(words) != 2 + 2 * LEN:
            print(f"line {no}: expected {2 + 2 * LEN} words, got {len(words)}")
            failures += 1
            continue
        s, k = value(words[0]), words[1]
        ks.add(k)
        src = [value(w) for w in words[2:2 + LEN]]
        got = [value(w) for w in words[2 + LEN:]]
        want = gather(s, k, src)
        bad = [i for i in range(LEN) if not same(got[i], want[i])]
        if bad:
            i = bad[0]
            print(f"mismatch: line {no}, k {k}, cell {i}: lean {got[i]!r}, python {want[i]!r}")
            failures += 1
    count = len(lines) - 1
    if failures:
        print(f"{failures} of {count} vectors failed")
        return 1
    print(f"Lean gather vectors equal to the Python implementation: {count} vectors, "
          f"{len(ks)} values of k, the largest {max(ks)}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
