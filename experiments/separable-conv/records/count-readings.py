#!/usr/bin/env python3
"""Products of the cyclic separable form `sepC` under the three readings of Departure 2.

sepC per output (a, b): the column pass sums, over i < n1 and p < n1 with (i + p) % n1 = a and
p < k1, the product u p * r(i, b); the row value r(i, b) sums, over j < n2 and q < n2 with
(j + q) % n2 = b and q < k2, the product x i j * v q.

(i)   per output of each pass, the row pass stored: rows n1 n2 k2, columns n1 n2 k1.
(ii)  section 3.4's rule on the nested expression: a row value is counted inside each term of
      the column pass whose condition holds.
(iii) every row value the column pass can read (each i < n1) recomputed for each output.
"""
import sys


def row_products(n2, k2, b):
    return sum(1 for j in range(n2) for q in range(n2) if (j + q) % n2 == b and q < k2)


def col_terms(n1, k1, a):
    return [i for i in range(n1) for p in range(n1) if (i + p) % n1 == a and p < k1]


def readings(n1, n2, k1, k2):
    outs = [(a, b) for a in range(n1) for b in range(n2)]
    i_ = sum(row_products(n2, k2, b) for a, b in outs) + sum(len(col_terms(n1, k1, a)) for a, b in outs)
    ii = sum(sum(1 + row_products(n2, k2, b) for _ in col_terms(n1, k1, a)) for a, b in outs)
    iii = sum(n1 * row_products(n2, k2, b) + len(col_terms(n1, k1, a)) for a, b in outs)
    return i_, ii, iii


if __name__ == "__main__":
    got = readings(4, 4, 3, 3)
    print("4x4 image, 3x3 kernel: (i) %d, (ii) %d, (iii) %d" % got)
    sys.exit(0 if got == (96, 192, 240) else 1)
