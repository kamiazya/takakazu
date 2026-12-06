#!/usr/bin/env python3
"""Check the vectors of experiments/radix2-fft against an oracle on Python integers.

Usage: check_vectors.py VECTORS_FILE

Written from the definitions of the pre-registration, not from the Lean code: the transform is
the plain sum of pow(w, j * k, m) * x[j], the convolution and the correlation are plain double
loops over the integers. It reads the vectors only. For every line it also checks the
parameters it is given: the modulus has no divisor from 2 to its square root, w^n = 1 and
w^(n/2) = m - 1 modulo m (so w has order exactly n), n * ninv = 1 and winv = w^(n-1).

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
            elif name == "ctl-twiddle":
                # The premise of the control: w^8 = 1 but w^4 is not m - 1.
                if not (is_prime(m) and n == 8 and pow(w, 8, m) == 1 and pow(w, 4, m) != m - 1):
                    why = "control parameters"
                else:
                    ctl["twiddle"][1] += 1
                    ctl["twiddle"][0] += y != dft(m, w, x)
            else:
                if not params_ok(m, w, s) or s < 2:
                    why = "control parameters"
                else:
                    ctl["nobitrev"][1] += 1
                    ctl["nobitrev"][0] += y != dft(m, w, x)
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
