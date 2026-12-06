#!/usr/bin/env python3
"""Check the verdicts of the lsi-witness checker against an oracle on Python integers.

Usage: check_vectors.py VECTORS

VECTORS is the output of `lake exe generate vectors`: one line per operator,

    case NAME N M | OP | VERDICT

with the operator in prefix form and the verdict as Main.lean of the experiment describes.
This oracle shares no code with the generator: it parses the operator, evaluates it with its
own evaluator on lists of residues, and

- for every `lsi h`: compares the operator with the cyclic convolution with h, written as the
  plain double loop over h[i] * x[j] with (i + j) % n == k, reduced modulo m, on 20 random
  inputs;
- for every negative verdict: evaluates the witness and requires it to break the stated
  property (additivity, homogeneity, or commutation with the cyclic delay);
- for every operator built from input, shift, scale and add only: requires the verdict lsi;
- for every `lsi h` with n = 8 and m = 65521: computes the inverse transform of the pointwise
  product of the transforms of h and of 20 random inputs, with pow and the root 7669 (whose
  order 8 it checks), and compares it with the operator;
- for every `unknown`: searches 20 random inputs for each of additivity, homogeneity and shift
  invariance, and counts the operators it refutes (a refutation the checker's probes missed)
  and those it does not (which proves nothing).

It prints one line `line N: REASON` for each failed line and the counts, and exits with 1 when
a line failed, with 2 when the input cannot be read.
"""

import random
import sys

ROUTE_M, ROUTE_N, ROUTE_W = 65521, 8, 7669
TRIALS = 20


class ParseError(Exception):
    pass


def take_list(toks, pos):
    length = int(toks[pos])
    vals = [int(t) for t in toks[pos + 1:pos + 1 + length]]
    if len(vals) != length:
        raise ParseError("list shorter than its length")
    return vals, pos + 1 + length


def parse_op(toks, pos):
    head = toks[pos]
    if head == "input":
        return ("input",), pos + 1
    if head in ("shift", "scale", "zshift", "trunc"):
        k = int(toks[pos + 1])
        a, pos = parse_op(toks, pos + 2)
        return (head, k, a), pos
    if head in ("add", "mul"):
        a, pos = parse_op(toks, pos + 1)
        b, pos = parse_op(toks, pos)
        return (head, a, b), pos
    if head == "addConst":
        c, pos = take_list(toks, pos + 1)
        a, pos = parse_op(toks, pos)
        return (head, c, a), pos
    if head == "square":
        a, pos = parse_op(toks, pos + 1)
        return (head, a), pos
    raise ParseError(f"unknown operator {head!r}")


def evaluate(op, n, m, x):
    """The output on the indices below n, for the input list x of length n."""
    kind = op[0]
    if kind == "input":
        return [v % m for v in x]
    if kind == "shift":
        a = evaluate(op[2], n, m, x)
        return [a[(i - op[1]) % n] for i in range(n)]
    if kind == "scale":
        return [op[1] * v % m for v in evaluate(op[2], n, m, x)]
    if kind == "add":
        a, b = evaluate(op[1], n, m, x), evaluate(op[2], n, m, x)
        return [(u + v) % m for u, v in zip(a, b)]
    if kind == "mul":
        a, b = evaluate(op[1], n, m, x), evaluate(op[2], n, m, x)
        return [u * v % m for u, v in zip(a, b)]
    if kind == "addConst":
        a = evaluate(op[2], n, m, x)
        c = op[1]
        return [(a[i] + (c[i] if i < len(c) else 0)) % m for i in range(n)]
    if kind == "square":
        return [v * v % m for v in evaluate(op[1], n, m, x)]
    if kind == "zshift":
        a = evaluate(op[2], n, m, x)
        return [a[i - op[1]] if i >= op[1] else 0 for i in range(n)]
    if kind == "trunc":
        a = evaluate(op[2], n, m, x)
        return [a[i] if i < op[1] else 0 for i in range(n)]
    raise ValueError(kind)


def basic(op):
    kind = op[0]
    if kind == "input":
        return True
    if kind in ("shift", "scale"):
        return basic(op[2])
    if kind == "add":
        return basic(op[1]) and basic(op[2])
    return False


def cyclic_conv(h, x, n, m):
    out = [0] * n
    for i in range(n):
        for j in range(n):
            out[(i + j) % n] += h[i] * x[j]
    return [v % m for v in out]


def rotate(x, s, n):
    """The cyclic delay by s: x[(i - s) mod n] at index i."""
    return [x[(i - s) % n] for i in range(n)]


def pad(x, n):
    return (x + [0] * n)[:n]


def additive_fails(op, n, m, x, y, i):
    lhs = evaluate(op, n, m, [u + v for u, v in zip(x, y)])
    a, b = evaluate(op, n, m, x), evaluate(op, n, m, y)
    return lhs[i] != (a[i] + b[i]) % m


def homogeneous_fails(op, n, m, c, x, i):
    return evaluate(op, n, m, [c * v for v in x])[i] != c * evaluate(op, n, m, x)[i] % m


def shift_fails(op, n, m, x, s, i):
    return evaluate(op, n, m, rotate(x, s, n))[i] != rotate(evaluate(op, n, m, x), s, n)[i]


def ntt(x, w, n, m):
    return [sum(pow(w, j * k, m) * x[j] for j in range(n)) % m for k in range(n)]


def route(h, x):
    n, m, w = ROUTE_N, ROUTE_M, ROUTE_W
    fh, fx = ntt(h, w, n, m), ntt(x, w, n, m)
    prod = [a * b % m for a, b in zip(fh, fx)]
    winv, ninv = pow(w, -1, m), pow(n, -1, m)
    return [ninv * v % m for v in ntt(prod, winv, n, m)]


def main(argv):
    if len(argv) != 2:
        print(__doc__.strip().splitlines()[2], file=sys.stderr)
        return 2
    # The root of the transform route: 65521 is prime (no divisor up to its square root), and
    # 7669 has order 8 modulo it.
    if any(ROUTE_M % d == 0 for d in range(2, int(ROUTE_M ** 0.5) + 1)):
        print("the modulus of the transform route is not prime", file=sys.stderr)
        return 2
    if pow(ROUTE_W, 8, ROUTE_M) != 1 or pow(ROUTE_W, 4, ROUTE_M) == 1:
        print("the root of the transform route does not have order 8", file=sys.stderr)
        return 2

    rng = random.Random(20261206)
    counts = {"lsi": 0, "notLinear": 0, "notShiftInvariant": 0, "unknown": 0}
    failures = []
    lsi_checked = witnesses = fragment = route_checked = 0
    unknown_refuted = unknown_open = 0
    total = 0
    try:
        lines = open(argv[1], encoding="utf-8").read().splitlines()
    except OSError as e:
        print(f"cannot read {argv[1]}: {e}", file=sys.stderr)
        return 2
    for number, line in enumerate(lines, 1):
        if not line:
            continue
        try:
            head, op_text, verdict_text = (part.split() for part in line.split("|"))
            if head[0] != "case" or len(head) != 4:
                raise ParseError("bad head")
            n, m = int(head[2]), int(head[3])
            op_toks = op_text
            op, end = parse_op(op_toks, 0)
            if end != len(op_toks):
                raise ParseError("trailing tokens after the operator")
            kind = verdict_text[0]
            if kind not in counts:
                raise ParseError(f"unknown verdict {kind!r}")
        except (ParseError, ValueError, IndexError) as e:
            print(f"cannot parse line {number}: {e}", file=sys.stderr)
            return 2
        total += 1
        counts[kind] += 1
        reason = None
        rand_seq = lambda: [rng.randrange(2 * m) for _ in range(n)]
        if kind == "lsi":
            h, _ = take_list(verdict_text, 1)
            lsi_checked += 1
            if len(h) != n:
                reason = "impulse response of the wrong length"
            for _ in range(TRIALS):
                x = rand_seq()
                direct = evaluate(op, n, m, x)
                if reason is None and direct != cyclic_conv(h, x, n, m):
                    reason = f"lsi: the operator differs from the convolution with h on {x}"
                if reason is None and (n, m) == (ROUTE_N, ROUTE_M):
                    if route(h, x) != direct:
                        reason = f"lsi: the transform route differs on {x}"
            if (n, m) == (ROUTE_N, ROUTE_M):
                route_checked += 1
        elif kind == "notLinear":
            witnesses += 1
            if verdict_text[1] == "additive":
                i = int(verdict_text[2])
                x, pos = take_list(verdict_text, 3)
                y, _ = take_list(verdict_text, pos)
                if not (i < n and additive_fails(op, n, m, pad(x, n), pad(y, n), i)):
                    reason = "notLinear: the additive witness does not break additivity"
            else:
                c, i = int(verdict_text[2]), int(verdict_text[3])
                x, _ = take_list(verdict_text, 4)
                if not (i < n and homogeneous_fails(op, n, m, c, pad(x, n), i)):
                    reason = "notLinear: the homogeneous witness does not break homogeneity"
        elif kind == "notShiftInvariant":
            witnesses += 1
            s, i = int(verdict_text[1]), int(verdict_text[2])
            x, _ = take_list(verdict_text, 3)
            if not (i < n and shift_fails(op, n, m, pad(x, n), s, i)):
                reason = "notShiftInvariant: the witness does not break shift invariance"
        else:
            refuted = False
            for _ in range(TRIALS):
                x, y = rand_seq(), rand_seq()
                c, s = rng.randrange(m), rng.randrange(1, n) if n > 1 else 0
                if (any(additive_fails(op, n, m, x, y, i) for i in range(n))
                        or any(homogeneous_fails(op, n, m, c, x, i) for i in range(n))
                        or any(shift_fails(op, n, m, x, s, i) for i in range(n))):
                    refuted = True
                    break
            if refuted:
                unknown_refuted += 1
            else:
                unknown_open += 1
        if basic(op):
            fragment += 1
            if kind != "lsi" and reason is None:
                reason = "an operator of input, shift, scale and add without the verdict lsi"
        if reason is not None:
            failures.append(number)
            print(f"line {number}: {reason}")

    print(f"oracle: {total} operators, lsi {counts['lsi']}, notLinear {counts['notLinear']}, "
          f"notShiftInvariant {counts['notShiftInvariant']}, unknown {counts['unknown']}")
    print(f"oracle lsi: {lsi_checked} verdicts on {TRIALS} inputs each")
    print(f"oracle witnesses: {witnesses} checked")
    print(f"oracle fragment: {fragment} operators of input, shift, scale and add")
    print(f"oracle transform route: {route_checked} lsi verdicts with n 8 and m 65521")
    print(f"oracle unknown: {counts['unknown']}, refuted by sampling {unknown_refuted}, "
          f"not refuted {unknown_open}")
    print(f"oracle: {len(failures)} failed lines")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
