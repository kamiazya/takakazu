#!/usr/bin/env python3
"""Compare the vectors of `lake exe generate vectors` with a computation on Python's int.

Each line is `r k c a… b… = c…`, unsigned 32-bit words in decimal: an r×k matrix, a k×c
matrix and their product, each in row-major order. The expected product is computed here on
nested lists of integers of any size, each entry the sum over l of a[i][l] * b[l][j], reduced
modulo 2^32 at the end; it shares no code with the Lean definitions.

It also requires that the vectors cover a non-square shape with r != k and k != c, a square
shape, and a product in which a sum of products reaches 2^32 (so that the reduction matters).

Usage: check_vectors.py VECTORS_FILE. Exit code 0 if every line agrees and the coverage is
complete, 1 otherwise, 2 on a usage or input error.
"""
import sys

WORD = 2**32


def rows(words, m, n):
    return [words[i * n:(i + 1) * n] for i in range(m)]


def main():
    if len(sys.argv) != 2:
        print("usage: check_vectors.py VECTORS_FILE", file=sys.stderr)
        return 2
    count = mismatches = 0
    seen = set()
    with open(sys.argv[1]) as f:
        for number, line in enumerate(f, 1):
            try:
                left, right = line.rstrip("\n").split(" = ")
                left = [int(w) for w in left.split(" ")]
                got = [int(w) for w in right.split(" ")]
                r, k, c = left[:3]
                if len(left) != 3 + r * k + k * c or len(got) != r * c:
                    raise ValueError("wrong number of words for the shape")
                if any(not 0 <= w < WORD for w in left[3:]):
                    raise ValueError("an input word is not a u32")
            except ValueError as e:
                print(f"line {number}: {e}", file=sys.stderr)
                return 2
            a = rows(left[3:3 + r * k], r, k)
            b = rows(left[3 + r * k:], k, c)
            exact = [sum(a[i][l] * b[l][j] for l in range(k)) for i in range(r) for j in range(c)]
            want = [x % WORD for x in exact]
            count += 1
            if r != k and k != c:
                seen.add("non-square")
            if r == k == c and r > 1:
                seen.add("square")
            if any(x >= WORD for x in exact):
                seen.add("wraps")
            if got != want:
                mismatches += 1
                print(f"line {number}: {r}x{k} * {k}x{c}: vector {got}, Python {want}")
    print(f"Lean vectors compared with Python's int: {count}, {mismatches} mismatches")
    missing = sorted({"non-square", "square", "wraps"} - seen)
    if missing:
        print(f"the vectors do not cover: {', '.join(missing)}")
    return 1 if mismatches or missing or count == 0 else 0


if __name__ == "__main__":
    sys.exit(main())
