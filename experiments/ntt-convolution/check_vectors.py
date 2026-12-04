#!/usr/bin/env python3
"""Compare the vectors of `lake exe generate vectors` with a computation on Python's int.

Each line is `NAME ARGS... RESULTS...` in decimal: eight arguments for ntt8 and intt8, sixteen
for conv8, and eight results. The expected results are computed here from the arguments with
integers of any size; the script shares no code and no table with the Lean generator. Its
constants are the modulus P = 65521, the root W = 7669 and the length 8, and it first checks
them itself: P has no divisor from 2 up to its square root, W^8 = 1 and W^4 = P - 1 modulo P
(so W has order exactly 8).

* ntt8: X[k] = sum over j of pow(W, j * k, P) * x[j], modulo P.
* intt8: x[k] = pow(8, -1, P) * sum over j of pow(W, -1, P)^(j * k) * X[j], modulo P.
* conv8: the plain integer cyclic convolution, c[k] = sum of a[i] * b[j] over the pairs with
  (i + j) % 8 == k, compared modulo P. No transform is used.
  When every integer coefficient is below P, the result must be the coefficient itself
  (counted as `exact`). When, moreover, the sequences are zero from the indices la and lb
  with la + lb <= 9, the result must be the plain integer linear convolution, the sum of
  a[i] * b[j] over i + j == k (counted as `linear`).

Every argument must be below P. The vectors must contain each of the three functions, and
conv8 vectors that are exact, that are not exact, that are linear, and that are exact and not
padded.

Usage: check_vectors.py VECTORS_FILE. Prints the counts, and a line `line N: NAME ...` for
each mismatch. Exit code 0 if every line agrees and the coverage is complete, 1 otherwise,
2 on a usage or input error.
"""
import sys

P = 65521
W = 7669
N = 8


def check_constants():
    d = 2
    while d * d <= P:
        if P % d == 0:
            sys.exit(f"{P} is divisible by {d}")
        d += 1
    if pow(W, N, P) != 1 or pow(W, N // 2, P) != P - 1:
        sys.exit(f"{W} is not a root of unity of order {N} modulo {P}")


def ntt(x):
    return [sum(pow(W, j * k, P) * x[j] for j in range(N)) % P for k in range(N)]


def intt(x):
    winv = pow(W, -1, P)
    ninv = pow(N, -1, P)
    return [ninv * sum(pow(winv, j * k, P) * x[j] for j in range(N)) % P for k in range(N)]


def cyclic(a, b):
    c = [0] * N
    for i in range(N):
        for j in range(N):
            c[(i + j) % N] += a[i] * b[j]
    return c


def linear(a, b):
    """The coefficients of the linear convolution, 2 * N - 1 of them."""
    c = [0] * (2 * N - 1)
    for i in range(N):
        for j in range(N):
            c[i + j] += a[i] * b[j]
    return c


def support(a):
    """The least la such that a is zero from the index la on."""
    la = N
    while la > 0 and a[la - 1] == 0:
        la -= 1
    return la


def main():
    if len(sys.argv) != 2:
        print("usage: check_vectors.py VECTORS_FILE", file=sys.stderr)
        return 2
    check_constants()
    count = {"ntt8": 0, "intt8": 0, "conv8": 0}
    bad = 0
    exact = not_exact = lin = exact_unpadded = 0
    with open(sys.argv[1]) as f:
        for number, line in enumerate(f, 1):
            parts = line.split()
            if not parts:
                continue
            name = parts[0]
            if name not in count:
                print(f"line {number}: unknown function {name}", file=sys.stderr)
                return 2
            arity = 2 * N if name == "conv8" else N
            try:
                nums = [int(p) for p in parts[1:]]
            except ValueError:
                print(f"line {number}: not a number", file=sys.stderr)
                return 2
            if len(nums) != arity + N or any(not 0 <= v < 2**32 for v in nums):
                print(f"line {number}: {name} needs {arity + N} words", file=sys.stderr)
                return 2
            args, got = nums[:arity], nums[arity:]
            if any(v >= P for v in args):
                print(f"line {number}: an argument of {name} is not below {P}", file=sys.stderr)
                return 2
            count[name] += 1
            if name == "ntt8":
                ok = got == ntt(args)
            elif name == "intt8":
                ok = got == intt(args)
            else:
                a, b = args[:N], args[N:]
                c = cyclic(a, b)
                ok = got == [v % P for v in c]
                if max(c) < P:
                    exact += 1
                    ok = ok and got == c
                    if support(a) + support(b) <= N + 1:
                        lin += 1
                        full = linear(a, b)
                        ok = ok and got == full[:N] and not any(full[N:])
                    else:
                        exact_unpadded += 1
                else:
                    not_exact += 1
            if not ok:
                bad += 1
                print(f"line {number}: {name} mismatch")
    for name in ("ntt8", "intt8", "conv8"):
        print(f"oracle {name}: {count[name]} vectors")
    print(f"oracle conv8 exact: {exact} vectors with every integer coefficient below {P}")
    print(f"oracle conv8 linear: {lin} of them padded, compared with the linear convolution")
    total = sum(count.values())
    print(f"oracle: {total} vectors, {bad} mismatches")
    missing = [n for n, c in count.items() if c == 0]
    missing += [n for n, c in (("conv8 exact", exact), ("conv8 not exact", not_exact),
                               ("conv8 linear", lin), ("conv8 exact and not padded", exact_unpadded))
                if c == 0]
    if missing:
        print(f"coverage: no vector of {', '.join(missing)}")
        return 1
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
