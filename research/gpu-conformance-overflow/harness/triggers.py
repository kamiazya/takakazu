#!/usr/bin/env python3
"""The first input on which each planted `plus` defect overflows, by a model of the Rust code.

The panic message names the source line, not the input, so the triggering input is computed
here from the vectors files, in the order in which the programs evaluate the CPU side (per
set, the vector inputs first). Model, not observation.

Usage: triggers.py EMITTED_DIR
"""
import sys

M = 1 << 32
d = sys.argv[1]
pairs = [tuple(map(int, l.split(" = ")[0].split()[1:]))
         for l in open(d + "/overflow_policy_vectors.txt") if l.startswith("u32_wrapping_add ")]
hits = [i for i, (a, b) in enumerate(pairs) if a + b >= M]
print(f"overflow_policy plus: {len(hits)} of {len(pairs)} vector pairs overflow a + b; "
      f"first: input {hits[0]}, {pairs[hits[0]]}")
rows = [l.split() for l in open(d + "/scalar_params_u32_vectors.txt").read().splitlines()[1:]]
count, first = {}, None
for k, r in enumerate(rows):
    p, q = int(r[1]), int(r[2])
    u = list(map(int, r[4:20]))
    prev, hit = u[0], False
    for i in range(14):
        c, rr = u[i + 1], u[i + 2]
        # (prev*p wrapping+ c*q) + r*p, the outer sum unchecked by the defect
        if (prev * p % M + c * q % M) % M + rr * p % M >= M:
            hit = True
        prev = c
    if hit:
        count[r[0]] = count.get(r[0], 0) + 1
        if first is None:
            first = (r[0], k % 33, r[1:4], u[0])
print(f"scalar_params_u32 plus: vector states that overflow, per set: {count}; "
      f"first: set {first[0]}, state {first[1]}, (p, q, s) {first[2]}, cell 0 {first[3]}")
