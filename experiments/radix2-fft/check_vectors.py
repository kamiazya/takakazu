#!/usr/bin/env python3
"""Check the vectors of experiments/radix2-fft against an oracle on Python integers.

Usage: check_vectors.py VECTORS_FILE

Written from the definitions of the pre-registration, not from the Lean code: the transform is
the plain sum of pow(w, j * k, m) * x[j], the convolution and the correlation are plain double
loops over the integers. It reads the vectors only. For every line it also checks the
parameters it is given: the modulus has no divisor from 2 to its square root, w^n = 1 and
w^(n/2) = m - 1 modulo m (so w has order exactly n), n * ninv = 1 and winv = w^(n-1); for
conv-padded and conv-short, the bound max(a) * max(b) * n < m on the terms.

The controls are recomputed here, not taken from the vectors: ctl-twiddle with a plain
recursive radix-2 transform (`recursive`, the textbook even/odd split), ctl-nobitrev with the
textbook in-place butterfly network on the inputs in their natural order (`network` without the
permutation). Each control line must equal the recomputation (a mismatch otherwise), and the
counts are of the recomputations that differ from the direct transform. Both are checked
against the direct transform where it must agree: `recursive` on every fft line, `network` with
the bit-reversal permutation on every ctl-nobitrev line.

Lines (see Main.lean of the experiment): fft, inv, conv, conv-padded, conv-short, corr, fft8,
ctl-twiddle, ctl-nobitrev. A result that differs from the oracle is a mismatch, reported as
`line N: ...`. The controls are not mismatches when they differ: they are counted.

Exit code 0 when there is no mismatch, 1 otherwise, 2 on a usage or input error.
"""

import sys

PRIMES = {}


def is_prime(m):
    if m not in PRIMES:
        PRIMES[m] = m > 1 and all(m % d for d in range(2, int(m ** 0.5) + 1))
    return PRIMES[m]


def dft(m, w, x):
    n = len(x)
    return [sum(pow(w, j * k, m) * x[j] for j in range(n)) % m for k in range(n)]


def recursive(m, w, x):
    """The radix-2 decimation-in-time transform by recursion: the transforms E and O of the even
    and odd terms with the root w^2, then E[k] + w^k O[k] and E[k] - w^k O[k]."""
    n = len(x)
    if n == 1:
        return [x[0] % m]
    e = recursive(m, w * w % m, x[0::2])
    o = recursive(m, w * w % m, x[1::2])
    h = n // 2
    out = [0] * n
    for k in range(h):
        t = pow(w, k, m) * o[k] % m
        out[k] = (e[k] + t) % m
        out[k + h] = (e[k] - t) % m
    return out


def bit_reversed(x):
    n = len(x)
    s = n.bit_length() - 1
    return [x[int(format(j, f"0{s}b")[::-1], 2) if s else 0] for j in range(n)]


def network(m, w, x):
    """The in-place butterfly network on x as given (the input of the transform is x in
    bit-reversed order): stages with the half length h = 1, 2, ..., n/2 and the root w^(n/(2h)),
    each pair (a[p], a[p + h]) of a block of 2h replaced by (u + v, u - v), v = r^j a[p + h]."""
    n = len(x)
    a = [t % m for t in x]
    h = 1
    while h < n:
        r = pow(w, n // (2 * h), m)
        for start in range(0, n, 2 * h):
            for j in range(h):
                u, v = a[start + j], pow(r, j, m) * a[start + j + h] % m
                a[start + j], a[start + j + h] = (u + v) % m, (u - v) % m
        h *= 2
    return a


def linear(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        for j, bj in enumerate(b):
            out[i + j] += ai * bj
    return out


def cyclic(a, b):
    n = len(a)
    out = [0] * n
    for i in range(n):
        for j in range(n):
            out[(i + j) % n] += a[i] * b[j]
    return out


def correlation(a, b):
    n = len(a)
    return [sum(a[i] * b[(i + k) % n] for i in range(n)) for k in range(n)]


def params_ok(m, w, s, winv=None, ninv=None):
    n = 2 ** s
    ok = is_prime(m) and pow(w, n, m) == 1 and pow(w, n // 2, m) == m - 1
    if winv is not None:
        ok = ok and winv == pow(w, n - 1, m) and n * ninv % m == 1
    return ok


def main():
    if len(sys.argv) != 2:
        print("usage: check_vectors.py VECTORS_FILE", file=sys.stderr)
        sys.exit(2)
    lines = open(sys.argv[1]).read().split("\n")
    total = mismatches = padded = 0
    ctl = {"twiddle": [0, 0], "nobitrev": [0, 0], "short": [0, 0]}
    for number, text in enumerate(lines, 1):
        if not text.strip():
            continue
        name, *rest = text.split()
        try:
            v = [int(t) for t in rest]
        except ValueError:
            print(f"line {number}: not an integer", file=sys.stderr)
            sys.exit(2)
        total += 1
        why = None
        if name in ("fft", "ctl-twiddle", "ctl-nobitrev"):
            m, w, s = v[:3]
            n = 2 ** s
            x, y = v[3:3 + n], v[3 + n:]
            if len(y) != n:
                why = "wrong length"
            elif name == "fft":
                if not params_ok(m, w, s):
                    why = "parameters"
                elif y != dft(m, w, x):
                    why = "fft differs from the direct transform"
                elif recursive(m, w, x) != y:
                    why = "the oracle's recursive transform differs from the direct transform"
            elif name == "ctl-twiddle":
                # The premise of the control: w^8 = 1 but w^4 is not m - 1.
                if not (is_prime(m) and n == 8 and pow(w, 8, m) == 1 and pow(w, 4, m) != m - 1):
                    why = "control parameters"
                else:
                    r = recursive(m, w, x)
                    if y != r:
                        why = "control differs from the oracle's recursive transform"
                    else:
                        ctl["twiddle"][1] += 1
                        ctl["twiddle"][0] += r != dft(m, w, x)
            else:
                r = network(m, w, x) if params_ok(m, w, s) and s >= 2 else None
                if r is None:
                    why = "control parameters"
                elif network(m, w, bit_reversed(x)) != dft(m, w, x):
                    why = "the oracle's network with bit reversal differs from the direct transform"
                elif y != r:
                    why = "control differs from the oracle's network without bit reversal"
                else:
                    ctl["nobitrev"][1] += 1
                    ctl["nobitrev"][0] += r != dft(m, w, x)
        elif name == "fft8":
            x, y = v[:8], v[8:]
            if y != dft(65521, 7669, x):
                why = "fft8 differs from the direct transform"
        elif name in ("inv", "corr", "conv", "conv-padded", "conv-short"):
            m, w, winv, ninv, s = v[:5]
            n = 2 ** s
            if not params_ok(m, w, s, winv, ninv):
                why = "parameters"
            elif name == "inv":
                x, y = v[5:5 + n], v[5 + n:]
                if y != [t % m for t in x]:
                    why = "inverse of the transform is not the input"
            elif name == "corr":
                a, b, y = v[5:5 + n], v[5 + n:5 + 2 * n], v[5 + 2 * n:]
                if y != [c % m for c in correlation(a, b)]:
                    why = "correlation differs"
            else:
                la, lb = v[5:7]
                a, b, y = v[7:7 + n], v[7 + n:7 + 2 * n], v[7 + 2 * n:]
                if any(a[la:]) or any(b[lb:]) or len(y) != n:
                    why = "not zero from la, lb"
                elif name != "conv" and not max(a) * max(b) * n < m:
                    why = "terms not bounded: max(a) * max(b) * n >= m"
                elif y != [c % m for c in cyclic(a, b)]:
                    why = "cyclic convolution differs"
                elif name == "conv-padded":
                    lin = linear(a[:la], b[:lb])
                    if la + lb > n + 1 or y != lin + [0] * (n - len(lin)):
                        why = "padded convolution is not the linear one"
                    else:
                        padded += 1
                elif name == "conv-short":
                    if la + lb <= n + 1 or la > n or lb > n or a[la - 1] == 0 or b[lb - 1] == 0:
                        why = "not a short pair"
                    else:
                        lin = linear(a[:la], b[:lb])[:n]
                        ctl["short"][1] += 1
                        ctl["short"][0] += y != lin
        else:
            why = f"unknown name {name}"
        if why:
            mismatches += 1
            print(f"line {number}: {name}: {why}")
    print(f"oracle: {total} vectors, {mismatches} mismatches")
    print(f"oracle padded: {padded} vectors equal the integer linear convolution")
    print(f"oracle controls: twiddle {ctl['twiddle'][0]} of {ctl['twiddle'][1]}, "
          f"nobitrev {ctl['nobitrev'][0]} of {ctl['nobitrev'][1]}, "
          f"short {ctl['short'][0]} of {ctl['short'][1]}")
    sys.exit(1 if mismatches else 0)


if __name__ == "__main__":
    main()
