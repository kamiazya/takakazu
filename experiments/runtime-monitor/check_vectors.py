#!/usr/bin/env python3
"""Compare the vectors of `lake exe generate vectors` with a computation on Python's int.

Each line is `name args = results`, unsigned 32-bit words in decimal. The expected result is
computed here from the statement of the kernel and of the two contracts, with integers of any
size; it shares no code with the Lean definitions:

* midpoint a b: the word `((a + b) mod 2^32) div 2`.
* monitor_between a b y: 1 if `a <= y <= b` or `b <= y <= a`, else 0.
* monitor_near a b y: 1 if `|a - b| > 32` or `|y - a| <= 16`, else 0.
* midpoint_monitored a b: the midpoint y, then monitor_between of (a, b, y).
* midpoint_enforced a b: `y 1` if monitor_between of (a, b, y) is 1, else `0 0`.

It also requires that the vectors cover what the functions distinguish: for each monitor the
verdicts 1 and 0, for monitor_near an argument list on which `|a - b| > 32`, and for
midpoint_monitored and midpoint_enforced inputs on which between holds and on which it fails.

Usage: check_vectors.py VECTORS_FILE. Exit code 0 if every line agrees and the coverage is
complete, 1 otherwise, 2 on a usage or input error.
"""
import sys

WORD = 2**32


def midpoint(a, b):
    return ((a + b) % WORD) // 2


def between(a, b, y):
    return 1 if (a <= y <= b or b <= y <= a) else 0


def near(a, b, y):
    return 1 if (abs(a - b) > 32 or abs(y - a) <= 16) else 0


def monitored(a, b):
    y = midpoint(a, b)
    return [y, between(a, b, y)]


def enforced(a, b):
    y = midpoint(a, b)
    return [y, 1] if between(a, b, y) else [0, 0]


EXPECTED = {
    "midpoint": (2, lambda a, b: [midpoint(a, b)]),
    "monitor_between": (3, lambda a, b, y: [between(a, b, y)]),
    "monitor_near": (3, lambda a, b, y: [near(a, b, y)]),
    "midpoint_monitored": (2, monitored),
    "midpoint_enforced": (2, enforced),
}

WANTED = {(name, verdict) for name in ("monitor_between", "monitor_near", "midpoint_monitored",
                                       "midpoint_enforced") for verdict in (0, 1)} | {
    ("monitor_near", "precondition fails"), ("midpoint", "any")}


def main():
    if len(sys.argv) != 2:
        print("usage: check_vectors.py VECTORS_FILE", file=sys.stderr)
        return 2
    count = mismatches = 0
    seen = set()
    with open(sys.argv[1]) as f:
        for number, line in enumerate(f, 1):
            head, sep, tail = line.strip().partition(" = ")
            fields = head.split()
            if not sep or not fields or fields[0] not in EXPECTED:
                print(f"line {number}: expected 'name args = results' with a known name", file=sys.stderr)
                return 2
            name = fields[0]
            arity, expected = EXPECTED[name]
            try:
                args = [int(x) for x in fields[1:]]
                got = [int(x) for x in tail.split()]
            except ValueError:
                print(f"line {number}: not a number", file=sys.stderr)
                return 2
            if len(args) != arity or any(not 0 <= x < WORD for x in args + got):
                print(f"line {number}: expected {arity} arguments, each word a u32", file=sys.stderr)
                return 2
            want = expected(*args)
            count += 1
            if got != want:
                mismatches += 1
                if mismatches <= 5:
                    print(f"line {number}: {name}{tuple(args)}: vector {got}, Python {want}")
            if name == "midpoint":
                seen.add((name, "any"))
            else:
                seen.add((name, want[-1]))
            if name == "monitor_near" and abs(args[0] - args[1]) > 32:
                seen.add((name, "precondition fails"))
    if count == 0:
        print("no vectors", file=sys.stderr)
        return 2
    print(f"Lean vectors compared with Python's int: {count}, {mismatches} mismatches")
    status = 1 if mismatches else 0
    if WANTED - seen:
        print(f"the vectors do not cover: {sorted(WANTED - seen, key=str)}")
        status = 1
    else:
        print("the vectors cover the verdicts 1 and 0 of each monitor and of the monitored and "
              "enforced kernel, and a failing precondition of near")
    return status


if __name__ == "__main__":
    sys.exit(main())
