#!/usr/bin/env python3
"""Finite test (not a proof): the limb formula of the WGSL helper `mul_hi` (tools/targets.json),
evaluated with u32 wrap-around in Python, equals floor(a*b / 2^32). Inputs: edge values x edge
values, plus 200000 pseudo-random pairs (seed 4). Python mirrors the WGSL text by hand; WGSL itself
is not executed."""
import random
M = 0xffffffff
def mul_hi(a, b):
    a0, a1, b0, b1 = a & 0xffff, a >> 16, b & 0xffff, b >> 16
    p00, p01, p10, p11 = (a0 * b0) & M, (a0 * b1) & M, (a1 * b0) & M, (a1 * b1) & M
    mid = ((p00 >> 16) + (p01 & 0xffff) + (p10 & 0xffff)) & M
    return (p11 + (p01 >> 16) + (p10 >> 16) + (mid >> 16)) & M
edge = [0, 1, 2, 0xffff, 0x10000, 0x7fffffff, 0x80000000, 0xfffffffe, M, 3006477108]
pairs = [(a, b) for a in edge for b in edge]
rng = random.Random(4)
pairs += [(rng.getrandbits(32), rng.getrandbits(32)) for _ in range(200000)]
bad = [(a, b) for a, b in pairs if mul_hi(a, b) != (a * b) >> 32]
print(f"mul_hi pairs {len(pairs)} mismatches {len(bad)} {bad[:3]}")
raise SystemExit(1 if bad else 0)
