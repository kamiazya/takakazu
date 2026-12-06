#!/usr/bin/env python3
"""Check the vectors of conv-cost-model with Python integers, sharing nothing with the generator.

Usage: check_vectors.py VECTORS_FILE

Written from the pre-registration and the README, not from the Lean code. For every request:

* the applicability of each candidate, from the parameters with pow(): admissible (w^n = 1,
  the sums of the powers w^(i e) are 0 for 0 < e < n, n * ninv = 1, all modulo m), winv = w^(n-1),
  m > 1, and the length (that of a cyclic request, or la + sum(l - 1) <= n with every length at
  least 1); a power of two for radix2Staged; for conv8 a cyclic request of length 8, n = 8,
  admissible, winv = w^7 and 0 < m <= 2^16;
* the costs of every plan in both models and in the mutant model, from the closed forms;
* the selections: the first candidate of least cost among direct and the applicable candidates,
  in the order direct, then for each parameter set nttStaged, radix2Staged, conv8 (strictly
  smaller cost replaces); and without the filter for `select-nofilter`;
* the values of every run line: the convolution, filter after filter, as plain loops over
  a[i] * f[j] with (i + j) % n = k (cyclic) or i + j = k (linear), reduced modulo m at the end;
  and that the run lines are exactly those of the applicable candidates (the quadratic route
  up to the length 16 only);
* that each request has exactly one `app` line per candidate, one `cost` line per plan (direct
  and directCombined, then nttStaged, nttFused, radix2Staged, radix2Fused and conv8 for each
  parameter set), one `select` line per model (mul, ops, ops-nospectra) and one
  `select-nofilter mul` line, and no other such line.

Prints `line N: ...` for each mismatch, then `oracle: R requests, L run lines, X mismatches` and
the counts of the selections. Exit code 0 if nothing differed, 1 otherwise, 2 on a usage or
input error.
"""

import sys
from collections import Counter

WMUL = dict(term=1, quad=1, bfly=1, point=1, ninv=1, conv8=200)
WOPS = dict(term=3, quad=3, bfly=9, point=2, ninv=2, conv8=592)


def lg2(n):
    return n.bit_length() - 1 if n >= 1 else 0


def butterflies(t):
    return t * 2 ** t // 2


def admissible(m, n, w, ninv):
    if pow(w, n, m) != 1 % m or 1 % m != 1:
        return False
    for e in range(1, n):
        if sum(pow(w, i * e, m) for i in range(n)) % m != 0:
            return False
    return n * ninv % m == 1


class Request:
    def __init__(self, words):
        self.id = words[1]
        self.m = int(words[2])
        self.cyclic = words[3] == "cyclic"
        self.n_or_la = int(words[4])
        self.k = int(words[5])
        s = int(words[6])
        self.lens = [int(v) for v in words[7:7 + s]]
        p = int(words[7 + s])
        ps = [int(v) for v in words[8 + s:8 + s + 4 * p]]
        self.params = [tuple(ps[4 * i:4 * i + 4]) for i in range(p)]
        if len(words) != 8 + s + 4 * p:
            raise ValueError("req line of the wrong length")
        growth = sum(l - 1 for l in self.lens)
        self.out_len = self.n_or_la if self.cyclic else self.n_or_la + growth
        self.start_len = self.n_or_la
        self.filters = None
        self.runs = Counter()
        self.lines = Counter()

    def expected_lines(self):
        want = Counter(("app", name, p[0] if p else 0) for name, p in self.candidates())
        want.update(("cost", name, 0) for name in ("direct", "directCombined"))
        want.update(("cost", name, p[0]) for p in self.params
                    for name in ("nttStaged", "nttFused", "radix2Staged", "radix2Fused", "conv8"))
        want.update(("select", model, 0) for model in ("mul", "ops", "ops-nospectra"))
        want[("select-nofilter", "mul", 0)] += 1
        return want

    def length_ok(self, n):
        if self.cyclic:
            return n == self.n_or_la
        return self.n_or_la >= 1 and all(l >= 1 for l in self.lens) and self.out_len <= n

    def transform_ok(self, p):
        n, w, winv, ninv = p
        m = self.m
        return m > 1 and admissible(m, n, w, ninv) and winv % m == pow(w, n - 1, m) and self.length_ok(n)

    def applicable(self, name, p):
        if name == "direct":
            return True
        if name == "nttStaged":
            return self.transform_ok(p)
        if name == "radix2Staged":
            return self.transform_ok(p) and 2 ** lg2(p[0]) == p[0]
        if name == "conv8":
            n, w, winv, ninv = p
            m = self.m
            return (self.cyclic and self.n_or_la == 8 and n == 8 and admissible(m, 8, w, ninv)
                    and winv % m == pow(w, 7, m) and 0 < m <= 2 ** 16)
        raise ValueError(name)

    def candidates(self):
        return [("direct", None)] + [(name, p) for p in self.params
                                     for name in ("nttStaged", "radix2Staged", "conv8")]

    # ----- costs -----

    def terms(self, a, lens):
        c, total = self.out_len, 0
        for l in lens:
            ml = min(l, c)
            total += a * ml
            a = min(c, max(a + ml - 1, 0))
        return total, a

    def cost(self, W, spectra, name, p):
        s, k = len(self.lens), self.k
        if name == "direct":
            return W["term"] * k * self.terms(self.start_len, self.lens)[0]
        if name == "directCombined":
            if not self.lens:
                return 0
            first = min(self.lens[0], self.out_len)
            t, length = self.terms(first, self.lens[1:])
            return W["term"] * t + W["term"] * k * (self.start_len * length)
        if name == "conv8":
            return W["conv8"] * s * k
        n = p[0]
        if name.startswith("ntt"):
            T, ninv = W["quad"] * n * n, 0
        else:
            T, ninv = W["bfly"] * butterflies(lg2(n)), W["ninv"]
        pre = s * T if spectra else 0
        if name.endswith("Staged"):
            return pre + k * s * (2 * T + W["point"] * n + ninv * n)
        return pre + max(s - 1, 0) * (W["point"] * n) + k * (2 * T + W["point"] * n + ninv * n)

    def workspace(self, name, p):
        s = len(self.lens)
        n = p[0] if p else 0
        return {"direct": self.out_len, "directCombined": 2 * self.out_len,
                "nttStaged": s * n + n, "nttFused": 2 * n,
                "radix2Staged": s * n + n + n // 2, "radix2Fused": 2 * n + n // 2,
                "conv8": 0}[name]

    def select(self, W, spectra, use_filter):
        best = ("direct", None)
        cost = lambda c: self.cost(W, spectra, c[0], c[1])
        for c in self.candidates()[1:]:
            if use_filter and not self.applicable(*c):
                continue
            if cost(c) < cost(best):
                best = c
        return best

    # ----- values -----

    def reference(self, x):
        y = list(x)
        if self.cyclic:
            n = self.n_or_la
            for f in self.filters:
                ln = min(len(f), n)
                z = [0] * n
                for i in range(n):
                    for j in range(ln):
                        z[(i + j) % n] += y[i] * f[j]
                y = z
        else:
            L = self.out_len
            y = (y + [0] * L)[:L]
            for f in self.filters:
                z = [0] * L
                for i in range(L):
                    for j in range(min(len(f), L)):
                        if i + j < L:
                            z[i + j] += y[i] * f[j]
                y = z
        return [v % self.m for v in y[:self.out_len]]


def main(argv):
    if len(argv) != 2:
        print("usage: check_vectors.py VECTORS_FILE", file=sys.stderr)
        return 2
    try:
        lines = open(argv[1]).read().split("\n")
    except OSError as e:
        print(f"{argv[1]}: {e}", file=sys.stderr)
        return 2
    reqs, bad, runs = {}, 0, 0
    selections = Counter()
    models = {"mul": (WMUL, True), "ops": (WOPS, True), "ops-nospectra": (WOPS, False)}

    def report(number, message):
        nonlocal bad
        bad += 1
        print(f"line {number}: {message}")

    for number, line in enumerate(lines, 1):
        w = line.split()
        if not w:
            continue
        try:
            tag = w[0]
            if tag == "req":
                r = Request(w)
                reqs[r.id] = r
                continue
            r = reqs[w[1]]
            if tag == "filt":
                vals = [int(v) for v in w[2:]]
                if len(vals) != sum(r.lens):
                    report(number, "filters of the wrong length")
                    continue
                r.filters, at = [], 0
                for l in r.lens:
                    r.filters.append(vals[at:at + l])
                    at += l
            elif tag == "app":
                name, n, b = w[2], int(w[3]), int(w[4])
                r.lines[("app", name, n)] += 1
                p = next((q for q in r.params if q[0] == n), None) if name != "direct" else None
                if r.applicable(name, p) != (b == 1):
                    report(number, f"applicability of {name} {n}: oracle {r.applicable(name, p)}")
            elif tag == "cost":
                name, n = w[2], int(w[3])
                r.lines[("cost", name, n)] += 1
                p = next((q for q in r.params if q[0] == n), None) if n else None
                got = [int(v) for v in w[4:8]]
                want = [r.cost(WMUL, True, name, p), r.cost(WOPS, True, name, p),
                        r.cost(WOPS, False, name, p), r.workspace(name, p)]
                if got != want:
                    report(number, f"costs of {name} {n}: oracle {want}")
            elif tag in ("select", "select-nofilter"):
                r.lines[(tag, w[2], 0)] += 1
                W, spectra = models[w[2]]
                best = r.select(W, spectra, tag == "select")
                want = (best[0], best[1][0] if best[1] else 0)
                if (w[3], int(w[4])) != want:
                    report(number, f"{tag} {w[2]}: oracle {want}")
                elif tag == "select":
                    selections[(w[2], w[3])] += 1
            elif tag == "run":
                runs += 1
                name, n = w[2], int(w[3])
                vals = [int(v) for v in w[4:]]
                if len(vals) != r.start_len + r.out_len:
                    report(number, "run line of the wrong length")
                    continue
                x, y = vals[:r.start_len], vals[r.start_len:]
                p = next((q for q in r.params if q[0] == n), None) if name != "direct" else None
                if not r.applicable(name, p):
                    report(number, f"run of {name} {n}, which is not applicable")
                r.runs[(name, n)] += 1
                want = r.reference(x)
                if y != want:
                    report(number, f"values of {name} {n}: oracle {want}")
            else:
                report(number, f"unknown line {tag}")
        except (KeyError, ValueError, IndexError) as e:
            report(number, f"malformed: {e}")
    # Every request has exactly the expected app, cost, select and select-nofilter lines.
    for r in reqs.values():
        want = r.expected_lines()
        for key in sorted(set(want) | set(r.lines)):
            if r.lines[key] != want[key]:
                bad += 1
                print(f"request {r.id}: {r.lines[key]} {' '.join(map(str, key))} lines, expected {want[key]}")
    # Every applicable candidate of a request with runs has as many runs as direct.
    for r in reqs.values():
        if not r.runs:
            continue
        count = r.runs[("direct", 0)]
        for name, p in r.candidates():
            key = (name, p[0] if p else 0)
            # The quadratic route has run lines up to the length 16 only.
            runnable = not (name == "nttStaged" and p[0] > 16)
            if r.applicable(name, p) and runnable and r.runs[key] != count:
                bad += 1
                print(f"request {r.id}: {r.runs[key]} runs of {key}, {count} of direct")
    print(f"oracle: {len(reqs)} requests, {runs} run lines, {bad} mismatches")
    for (model, name), c in sorted(selections.items()):
        print(f"oracle selections: {model} {name} {c}")
    return 0 if bad == 0 and runs > 0 else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv))
