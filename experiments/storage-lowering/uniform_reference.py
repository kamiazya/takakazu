"""Check the Lean vectors of the two programs with scalar parameters against a direct Python
implementation.

The implementation is written from PREREGISTRATION.md, not from the Lean model or the generated
code.

Wave step, on an n x n grid of f32 cells stored row by row: for every interior cell k (row and
column between 1 and n - 2),

    v'[k] = ((a * ((u[k-1] + u[k+1]) + (u[k-n] + u[k+n]))) + (b * u[k])) - (d * v[k])

where u is the current field, v the previous field, which v' replaces, and a, b, d the
coefficients of the vector; the border cells of v are not written.

Gather, on 16 cells: dst'[i] = (src[min(k, 7) + i] * s) + f32(k) for i < 8; dst'[i] = dst[i]
for i >= 8. f32(k) is the u32 value k rounded to binary32.

Each operation is rounded once to binary32 with round-to-nearest-even: computed in binary64 and
rounded with struct's "f" format (an overflow gives the infinity of its sign). For +, - and * of
binary32 operands this is the correctly rounded binary32 result, since binary64 has more than
2 * 24 + 2 significant bits. NaN results are compared as NaN.

Usage: python3 uniform_reference.py WAVE_VECTORS GATHER_VECTORS. Prints the number of vectors
checked of each kind; exit code 0 if every result agrees, 1 otherwise.
"""
import math
import struct
import sys


def f32(x):
    """x (a binary64 value) rounded to binary32 with round-to-nearest-even."""
    if not math.isfinite(x):
        return x
    try:
        return struct.unpack("<f", struct.pack("<f", x))[0]
    except OverflowError:
        return math.copysign(math.inf, x)


def value(w):
    return struct.unpack("<f", struct.pack("<I", w))[0]


def same(x, y):
    return (math.isnan(x) and math.isnan(y)) or struct.pack("<f", x) == struct.pack("<f", y)


def wave(n, a, b, d, u, v):
    out = list(v)
    for r in range(1, n - 1):
        for c in range(1, n - 1):
            k = r * n + c
            s = f32(f32(u[k - 1] + u[k + 1]) + f32(u[k - n] + u[k + n]))
            t = f32(f32(a * s) + f32(b * u[k]))
            out[k] = f32(t - f32(d * v[k]))
    return out


def gather(s, k, src, dst):
    out = list(dst)
    o = min(k, 7)
    for i in range(8):
        out[i] = f32(f32(src[o + i] * s) + f32(float(k)))
    return out


def check(expected, got):
    return len(expected) == len(got) and all(same(x, y) for x, y in zip(expected, got))


def main():
    if len(sys.argv) != 3:
        print("usage: uniform_reference.py WAVE_VECTORS GATHER_VECTORS", file=sys.stderr)
        return 2
    failures = 0
    with open(sys.argv[1]) as fh:
        lines = fh.read().splitlines()
    head = lines[0].split()
    if len(head) != 7 or head[0] != "uniform-wave" or head[1] != "side":
        print(f"bad header: {lines[0]}", file=sys.stderr)
        return 1
    n = int(head[2])
    cells = n * n
    sets = set()
    waves = 0
    for no, line in enumerate(lines[1:], start=2):
        fields = line.split()
        name, words = fields[0], list(map(int, fields[1:]))
        if len(words) != 3 + 3 * cells:
            print(f"wave line {no}: expected {3 + 3 * cells} words, got {len(words)}")
            failures += 1
            continue
        a, b, d = (value(w) for w in words[:3])
        u = [value(w) for w in words[3:3 + cells]]
        v = [value(w) for w in words[3 + cells:3 + 2 * cells]]
        got = [value(w) for w in words[3 + 2 * cells:]]
        if not check(wave(n, a, b, d, u, v), got):
            print(f"wave line {no} (set {name}): differs")
            failures += 1
        sets.add(name)
        waves += 1
    if waves != int(head[4]) * int(head[6]):
        print(f"expected {int(head[4]) * int(head[6])} wave vectors, read {waves}")
        failures += 1
    with open(sys.argv[2]) as fh:
        lines = fh.read().splitlines()
    head = lines[0].split()
    if len(head) != 5 or head[:3] != ["uniform-gather", "len", "16"]:
        print(f"bad header: {lines[0]}", file=sys.stderr)
        return 1
    gathers = 0
    ks = set()
    for no, line in enumerate(lines[1:], start=2):
        words = list(map(int, line.split()))
        if len(words) != 2 + 3 * 16:
            print(f"gather line {no}: expected {2 + 3 * 16} words, got {len(words)}")
            failures += 1
            continue
        s, k = value(words[0]), words[1]
        src = [value(w) for w in words[2:18]]
        dst = [value(w) for w in words[18:34]]
        got = [value(w) for w in words[34:]]
        if not check(gather(s, k, src, dst), got):
            print(f"gather line {no} (k = {k}): differs")
            failures += 1
        ks.add(k)
        gathers += 1
    if gathers != int(head[4]):
        print(f"expected {head[4]} gather vectors, read {gathers}")
        failures += 1
    print(f"wave: {waves} vectors of {len(sets)} sets checked")
    print(f"gather: {gathers} vectors of {len(ks)} values of k checked")
    if failures:
        print(f"FAILED: {failures} difference(s)")
        return 1
    print(f"all {waves + gathers} vectors agree with the Python implementation")
    return 0


if __name__ == "__main__":
    sys.exit(main())
