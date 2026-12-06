"""Check the vectors of the conv-fusion generator against an independent oracle.

Usage: python3 -I check_vectors.py VECTORS [STATS_OUT]

The oracle shares nothing with the generator: it uses Python integers, the cyclic
convolution as the plain double loop over a[i] * b[j] with (i + j) % n, reduced modulo m after
each stage, the linear convolution as the double loop over i + j < 2 n, and its own copies of
the step parameters (crop at n // 2, clip at m // 2, reduction modulo 256, floor halving).
It does not compute any transform: it checks the transform-domain values of the generator
against convolutions in the original domain. For each instance it checks that n * ninv = 1
and w^n = 1 modulo m.

Each `case` line: the staged and fused values must equal (x * h1) * h2 and x * (h1 * h2)
modulo m (both groupings); each chain-STEP the convolution, the step, the convolution; each
then-STEP the step applied to the fused values; norm2 ninv times the fused values modulo m.
Each `pad`/`padok` line: the linear values must equal the oracle's linear convolution, and the
fused values its cyclic convolution of length n.

Prints `line N: ...` for every line with a mismatch; for each instance a line `counts M-N:`
with the number of case vectors on which each step and the normalization twice differ from
the fused values, and the padding lines on which the linear and the fused values differ;
then `oracle: C vectors, K mismatches`, and exits with 1 if there is a mismatch. With
STATS_OUT, writes the statistics of the controls in the format of `generate stats`.
"""

import sys


def cyc(a, b, n, m):
    r = [0] * n
    for i in range(n):
        for j in range(n):
            r[(i + j) % n] += a[i] * b[j]
    return [v % m for v in r]


def lin(a, b, length):
    r = [0] * length
    for i in range(length):
        for j in range(length):
            if i + j < length:
                r[i + j] += a[i] * b[j]
    return r


def step(name, y, n, m):
    if name == "crop":
        return [v if i < n // 2 else 0 for i, v in enumerate(y)]
    if name == "clip":
        return [min(v, m // 2) for v in y]
    if name == "square":
        return [v * v % m for v in y]
    if name == "remod":
        return [v % 256 for v in y]
    if name == "halve":
        return [v // 2 for v in y]
    raise ValueError(name)


STEPS = ["crop", "clip", "square", "remod", "halve"]


def fields(line):
    parts = [p.split() for p in line.split(" | ")]
    head = parts[0]
    named = {p[0]: [int(v) for v in p[1:]] for p in parts[1:]}
    return head, named


def main():
    path = sys.argv[1]
    stats_out = sys.argv[2] if len(sys.argv) > 2 else None
    bad = 0
    count = 0
    stats = {}
    order = []
    for no, line in enumerate(open(path).read().split("\n"), 1):
        if not line:
            continue
        count += 1
        head, f = fields(line)
        kind = head[0]
        m, n, w, winv, ninv = (int(v) for v in head[1:6])
        key = (m, n, w, winv, ninv)
        if key not in stats:
            if n * ninv % m != 1 or pow(w, n, m) != 1 or winv % m != pow(w, n - 1, m):
                print(f"line {no}: parameters {key} fail n * ninv = 1, w^n = 1 or winv = w^(n-1)")
                bad += 1
            order.append(key)
            stats[key] = {"vectors": 0, "agree": 0, "norm2": 0, "pad": [0, 0], "padok": [0, 0],
                          **{s: [0, 0] for s in STEPS}}
        st = stats[key]
        x, h1, h2 = f["x"], f["h1"], f["h2"]
        problems = []
        if kind == "case":
            left = cyc(cyc(x, h1, n, m), h2, n, m)
            right = cyc(x, cyc(h1, h2, n, m), n, m)
            if left != right:
                problems.append("the two groupings of the oracle differ")
            if f["staged"] != left:
                problems.append(f"staged {f['staged']} != {left}")
            if f["fused"] != right:
                problems.append(f"fused {f['fused']} != {right}")
            first = cyc(x, h1, n, m)
            for s in STEPS:
                chain = cyc(step(s, first, n, m), h2, n, m)
                after = step(s, right, n, m)
                if f["chain-" + s] != chain:
                    problems.append(f"chain-{s} {f['chain-' + s]} != {chain}")
                if f["then-" + s] != after:
                    problems.append(f"then-{s} {f['then-' + s]} != {after}")
                st[s][0] += chain != right
                st[s][1] += chain != after
            norm2 = [ninv * v % m for v in right]
            if f["norm2"] != norm2:
                problems.append(f"norm2 {f['norm2']} != {norm2}")
            st["vectors"] += 1
            st["agree"] += f["staged"] == f["fused"]
            st["norm2"] += norm2 != right
        elif kind in ("pad", "padok"):
            la, lb, lc = (int(v) for v in head[6:9])
            for name, v, l in (("x", x, la), ("h1", h1, lb), ("h2", h2, lc)):
                if any(v[i] != 0 for i in range(l, n)):
                    problems.append(f"{name} is not zero from index {l}")
            z = [0] * n
            linear = lin(lin(x + z, h1 + z, 2 * n), h2 + z, 2 * n)
            fused = cyc(x, cyc(h1, h2, n, m), n, m)
            if f["linear"] != linear:
                problems.append(f"linear {f['linear']} != {linear}")
            if f["fused"] != fused:
                problems.append(f"fused {f['fused']} != {fused}")
            st[kind][0] += [v % m for v in linear[:n]] != fused
            st[kind][1] += 1
        else:
            problems.append(f"unknown kind {kind}")
        if problems:
            bad += 1
            print(f"line {no}: " + "; ".join(problems))
    cases = sum(st["vectors"] for st in stats.values())
    pads = sum(st["pad"][1] + st["padok"][1] for st in stats.values())
    for key in order:
        st = stats[key]
        print(f"counts {key[0]}-{key[1]}: vectors {st['vectors']}, "
              + ", ".join(f"{s} {st[s][0]}" for s in STEPS)
              + f", norm2 {st['norm2']}, pad {st['pad'][0]} of {st['pad'][1]}, "
              f"padok {st['padok'][0]} of {st['padok'][1]}")
    print(f"oracle cases: {cases}, padding: {pads}")
    print(f"oracle: {count} vectors, {bad} mismatches")
    if stats_out:
        with open(stats_out, "w") as out:
            for key in order:
                st = stats[key]
                parts = [f"instance {' '.join(map(str, key))}: vectors {st['vectors']}, "
                         f"staged=fused {st['agree']}"]
                parts += [f"chain-{s} differs from fused {st[s][0]}, from then-{s} {st[s][1]}"
                          for s in STEPS]
                parts.append(f"norm2 differs {st['norm2']}")
                parts += [f"{k} differs {st[k][0]} of {st[k][1]}" for k in ("pad", "padok")]
                out.write(", ".join(parts) + "\n")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
