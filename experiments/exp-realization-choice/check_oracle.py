#!/usr/bin/env python3
"""H11 of PREREGISTRATION.md: both compiled rows against paper * wash * e^(-v k) to 60 digits.

The input is the file of oracle_cpu.rs: one line per input, "paper wash v k native polynomial
ref64" (f32 bit patterns in decimal, and the bits of an f64 reference as a decimal u64). For each
line the reference is computed with Python's decimal module at 60 significant digits from the
inputs taken as exact; the f64 reference of the line must be within 2^-50 relative of it (a check
of the input file and of the decoding), and each result is compared with it: a result is outside
n·u, u = 2^-24, when it is not finite or |z - r| > n·u·r, decided in decimal arithmetic.

Usage:
  check_oracle.py check FILE [NATIVE_BOUND POLY_BOUND]   (default 21 25)
      Prints "reference: ...", "native: ...", "polynomial: ..."; exit code 1 when a reference is
      off or a result is outside its bound, 2 on an input error.
  check_oracle.py perturb-ref FILE OUT LINE
      Writes FILE with the f64 reference of LINE (1-based) changed by 2^-40 relative.
  check_oracle.py perturb-poly FILE OUT LINE BOUND
      Writes FILE with the polynomial result of LINE replaced by the least f32 above r·(1 + BOUND·u).
"""
import decimal
import multiprocessing
import struct
import sys

D = decimal.Decimal
CTX = decimal.Context(prec=60)
U = D(1) / D(2) ** 24
MARGIN = D(1) / D(2) ** 50


def f32(bits):
    return struct.unpack("<f", struct.pack("<I", bits))[0]


def f64(bits):
    return struct.unpack("<d", struct.pack("<Q", bits))[0]


def reference(p, w, v, k):
    with decimal.localcontext(CTX):
        return D(f32(p)) * D(f32(w)) * (-(D(f32(v)) * D(f32(k)))).exp()


def judge(args):
    """(reference off by more than the margin, |ref64 - r| / r in units of 2^-53, then for each
    result: outside native_bound / poly_bound, error / u as a float)."""
    line, nb, pb = args
    p, w, v, k, zn, zp, r64 = (int(x) for x in line.split())
    with decimal.localcontext(CTX):
        r = reference(p, w, v, k)
        dref = abs(D(f64(r64)) - r) / r
        out = [dref > MARGIN, float(dref * D(2) ** 53)]
        for z, n in ((zn, nb), (zp, pb)):
            x = f32(z)
            if x != x or x in (float("inf"), float("-inf")):
                out += [True, float("inf")]
            else:
                e = abs(D(x) - r)
                out += [e > n * U * r, float(e / (U * r))]
    return out


def read(path):
    try:
        lines = open(path).read().split("\n")
    except OSError as e:
        print(f"cannot read {path}: {e}", file=sys.stderr)
        sys.exit(2)
    lines = [l for l in lines if l]
    for l in lines:
        if len(l.split()) != 7:
            print(f"expected 7 words: {l}", file=sys.stderr)
            sys.exit(2)
    return lines


def check(path, nb, pb):
    lines = read(path)
    with multiprocessing.Pool() as pool:
        res = pool.map(judge, [(l, nb, pb) for l in lines], chunksize=4096)
    bad = 0
    for i, r in enumerate(res):
        if r[0]:
            print(f"mismatch: line {i + 1}, the f64 reference differs from decimal by {r[1]:.3f} units of 2^-53")
            bad += 1
    n = len(res)
    print(f"reference: {n} inputs, {bad} off by more than 2^-50, the largest difference {max(r[1] for r in res):.3f} units of 2^-53")
    fails = bad
    for name, bound, j in (("native", nb, 2), ("polynomial", pb, 4)):
        outside = sum(1 for r in res if r[j])
        fails += outside
        for i, r in enumerate(res):
            if r[j] and outside <= 20:
                print(f"  {name} outside {bound}u: line {i + 1}: {lines[i]}")
        print(f"{name}: {n} inputs, {outside} outside {bound}u, largest error {max(r[j + 1] for r in res):.4f} u")
    sys.exit(1 if fails else 0)


def write(lines, out):
    with open(out, "w") as f:
        f.write("\n".join(lines) + "\n")


def perturb_ref(path, out, line):
    lines = read(path)
    w = lines[line - 1].split()
    w[6] = str(int(w[6]) + 4096)  # 2^12 units of the f64 significand: 2^-40 relative
    lines[line - 1] = " ".join(w)
    write(lines, out)


def perturb_poly(path, out, line, bound):
    lines = read(path)
    w = lines[line - 1].split()
    p, wa, v, k = (int(x) for x in w[:4])
    with decimal.localcontext(CTX):
        target = reference(p, wa, v, k) * (1 + bound * U)
        b = struct.unpack("<I", struct.pack("<f", float(target)))[0]
        while D(f32(b)) <= target:
            b += 1
        while b > 0 and D(f32(b - 1)) > target:
            b -= 1
    w[5] = str(b)
    lines[line - 1] = " ".join(w)
    write(lines, out)


def main(argv):
    if len(argv) in (2, 4) and argv[0] == "check":
        nb, pb = (int(argv[2]), int(argv[3])) if len(argv) == 4 else (21, 25)
        check(argv[1], nb, pb)
    elif len(argv) == 4 and argv[0] == "perturb-ref":
        perturb_ref(argv[1], argv[2], int(argv[3]))
    elif len(argv) == 5 and argv[0] == "perturb-poly":
        perturb_poly(argv[1], argv[2], int(argv[3]), int(argv[4]))
    else:
        print(__doc__, file=sys.stderr)
        sys.exit(2)


if __name__ == "__main__":
    main(sys.argv[1:])
