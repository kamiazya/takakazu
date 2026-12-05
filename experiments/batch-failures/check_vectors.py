#!/usr/bin/env python3
"""Check the vectors of `lake exe generate vectors` against a Python implementation.

Usage: check_vectors.py VECTORS

Written from the layout and the scalar computation of PREREGISTRATION.md (addendum B), not from
the Lean model: for a batch of N pairs (a, b) of u32 words and the bound L, element j has the
sum s = (a + b) mod 2^32 and is
  - an overflow failure when s < a: status 1, value s;
  - else a limit failure when s > L: status 2, value s - L;
  - else a success: status 0, value s.
The expected words are the 2N operands, the N status words, the N value words, the bit mask
(bit 0 for overflow, bit 1 for limit, set when some element failed with it) and the smallest
failing index, N when nothing failed. Exit code 0 when every line agrees, 1 otherwise. On
success it also prints how many batches have each value of the mask word.
"""

import sys

MASK32 = 0xFFFFFFFF


def expected(n, bound, ops):
    a, b = ops[:n], ops[n:]
    status, value = [], []
    for x, y in zip(a, b):
        s = (x + y) & MASK32
        if s < x:
            status.append(1)
            value.append(s)
        elif s > bound:
            status.append(2)
            value.append(s - bound)
        else:
            status.append(0)
            value.append(s)
    mask = 0
    for st in status:
        if st:
            mask |= 1 << (st - 1)
    first = next((j for j, st in enumerate(status) if st), n)
    return ops + status + value + [mask, first]


def main():
    if len(sys.argv) != 2:
        print("usage: check_vectors.py VECTORS", file=sys.stderr)
        return 2
    with open(sys.argv[1]) as f:
        lines = f.read().splitlines()
    head = lines[0].split()
    if len(head) != 3 or head[0] != "params":
        print(f"bad header: {lines[0]}", file=sys.stderr)
        return 1
    n, bound = int(head[1]), int(head[2])
    count = 0
    masks = {k: 0 for k in range(4)}
    for no, line in enumerate(lines[1:], start=2):
        words = [int(t) for t in line.split()]
        if len(words) != 2 * n + 4 * n + 2:
            print(f"line {no}: {len(words)} words", file=sys.stderr)
            return 1
        ops, exp = words[:2 * n], words[2 * n:]
        if expected(n, bound, ops) != exp:
            print(f"line {no}: the Lean reference differs from the Python implementation", file=sys.stderr)
            return 1
        count += 1
        masks[exp[4 * n]] = masks.get(exp[4 * n], 0) + 1
    if count == 0:
        print("no vectors", file=sys.stderr)
        return 1
    print(f"Lean reference vectors equal to the Python implementation: {count}")
    for k in sorted(masks):
        print(f"batches with the mask word {k}: {masks[k]}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
