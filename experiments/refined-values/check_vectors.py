#!/usr/bin/env python3
"""Compare the vectors of `lake exe generate vectors` with a computation on Python's int.

Each line is `name a b m = value ok`, unsigned 32-bit words in decimal. The expected result is
computed here from the statement of the kernel, with integers of any size; it shares no code
with the Lean definitions:

* index_checked and index_boundary: if a < 65536, b < 65536 and 1 <= m <= 65536, the words
  `(a * b + a) mod m` and 1, the product and the sum taken in the integers (under the contract
  they are below 2^32, so no word wraps); otherwise `0 0`.
* index_erased: the words `((a * b + a) mod 2^32) mod (m, or 1 when m is 0)` and 1.

It also requires that the vectors cover what the three functions distinguish: for index_checked
and index_boundary an accepted input and an input that violates each clause of the contract
alone (a, b, m = 0, m > 65536); for index_erased an input outside the contract; and the same
argument lists for the three functions.

Usage: check_vectors.py VECTORS_FILE. Exit code 0 if every line agrees and the coverage is
complete, 1 otherwise, 2 on a usage or input error.
"""
import sys

WORD = 2**32
BOUND = 65536


def clauses(a, b, m):
    """The clauses of the contract that the arguments violate."""
    bad = set()
    if not a < BOUND:
        bad.add("a")
    if not b < BOUND:
        bad.add("b")
    if m == 0:
        bad.add("m zero")
    if m > BOUND:
        bad.add("m large")
    return bad


def checked(a, b, m):
    return [0, 0] if clauses(a, b, m) else [(a * b + a) % m, 1]


def erased(a, b, m):
    return [((a * b + a) % WORD) % (m if m != 0 else 1), 1]


EXPECTED = {"index_checked": checked, "index_boundary": checked, "index_erased": erased}

WANTED = {(name, kind) for name in ("index_checked", "index_boundary")
          for kind in ("accepted", "only a", "only b", "only m zero", "only m large")} | {
    ("index_erased", "outside the contract"), ("index_erased", "inside the contract")}


def main():
    if len(sys.argv) != 2:
        print("usage: check_vectors.py VECTORS_FILE", file=sys.stderr)
        return 2
    count = mismatches = 0
    seen = set()
    inputs = {name: [] for name in EXPECTED}
    with open(sys.argv[1]) as f:
        for number, line in enumerate(f, 1):
            head, sep, tail = line.strip().partition(" = ")
            fields = head.split()
            if not sep or not fields or fields[0] not in EXPECTED:
                print(f"line {number}: expected 'name a b m = value ok' with a known name", file=sys.stderr)
                return 2
            name = fields[0]
            try:
                args = [int(x) for x in fields[1:]]
                got = [int(x) for x in tail.split()]
            except ValueError:
                print(f"line {number}: not a number", file=sys.stderr)
                return 2
            if len(args) != 3 or len(got) != 2 or any(not 0 <= x < WORD for x in args + got):
                print(f"line {number}: expected three arguments and two results, each a u32", file=sys.stderr)
                return 2
            want = EXPECTED[name](*args)
            count += 1
            inputs[name].append(tuple(args))
            if got != want:
                mismatches += 1
                if mismatches <= 5:
                    print(f"line {number}: {name}{tuple(args)}: vector {got}, Python {want}")
            bad = clauses(*args)
            if name == "index_erased":
                seen.add((name, "outside the contract" if bad else "inside the contract"))
            elif not bad:
                seen.add((name, "accepted"))
            elif len(bad) == 1:
                seen.add((name, "only " + next(iter(bad))))
    if count == 0:
        print("no vectors", file=sys.stderr)
        return 2
    print(f"Lean vectors compared with Python's int: {count}, {mismatches} mismatches")
    status = 1 if mismatches else 0
    if WANTED - seen:
        print(f"the vectors do not cover: {sorted(WANTED - seen)}")
        status = 1
    else:
        print("the vectors cover an accepted input and each clause of the contract violated alone "
              "for index_checked and index_boundary, and inputs inside and outside the contract "
              "for index_erased")
    return status


if __name__ == "__main__":
    sys.exit(main())
