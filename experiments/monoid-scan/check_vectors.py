#!/usr/bin/env python3
"""Compare the vectors of `lake exe generate vectors` with a computation on Python's int.

Each line is `name s x0 .. x7 y0 .. y7 out z0 .. z7 zout`, unsigned 32-bit words in decimal:
the instance, the incoming state and eight words, the states and the outgoing state of the
sequential scan, and the states and the outgoing state of the blocked form on the blocks
x0 .. x3 and x4 .. x7. The expected values are computed here with integers of any size reduced
modulo 2^32; this file shares no code with the Lean definitions:

* sequential: the state after each word is `op(state, word)`;
* blocked: the first block is scanned from s; its summary is the fold of its words from 0; the
  second block is scanned from `op(s, summary)`; the outgoing state is that state combined
  with the summary of the second block.

with `op(a, b)` equal to `a xor b` (xor), `a + b` (wrapping_add) or `a - b` (wrapping_sub).

It also requires that every instance has the same inputs, that the first input of each is the
control input (the state 100, the words 1 to 8), with the values of the Lean theorems for
wrapping_sub (MonoidScan.sub32_seq, MonoidScan.sub32_blocked), and it prints on how many lines
of each instance the blocked form differs from the sequential scan. The lawful instances must
have none, and wrapping_sub at least one.

Usage: check_vectors.py VECTORS_FILE. Exit code 0 if every line agrees and the requirements
hold, 1 otherwise, 2 on a usage or input error.
"""
import sys

WORD = 2**32
OPS = {
    "xor": lambda a, b: a ^ b,
    "wrapping_add": lambda a, b: (a + b) % WORD,
    "wrapping_sub": lambda a, b: (a - b) % WORD,
}
LAWFUL = ("xor", "wrapping_add")
CONTROL = (100, (1, 2, 3, 4, 5, 6, 7, 8))
SUB_SEQ = ([99, 97, 94, 90, 85, 79, 72, 64], 64)
SUB_BLOCKED = ([99, 97, 94, 90, 105, 99, 92, 84], 136)


def sequential(op, s, xs):
    out = []
    for x in xs:
        s = op(s, x)
        out.append(s)
    return out, s


def fold(op, xs):
    a = 0
    for x in xs:
        a = op(a, x)
    return a


def blocked(op, s, xs):
    first, second = xs[:4], xs[4:]
    t = op(s, fold(op, first))
    return sequential(op, s, first)[0] + sequential(op, t, second)[0], op(t, fold(op, second))


def main(argv):
    if len(argv) != 1:
        print(__doc__, file=sys.stderr)
        return 2
    with open(argv[0], encoding="utf-8") as f:
        lines = f.read().splitlines()
    mismatches = 0
    inputs = {name: [] for name in OPS}
    differs = {name: 0 for name in OPS}
    problems = []
    for number, line in enumerate(lines, 1):
        fields = line.split()
        if len(fields) != 28 or fields[0] not in OPS:
            print(f"line {number}: not an instance name and 27 words: {line}", file=sys.stderr)
            return 2
        name = fields[0]
        words = [int(w) for w in fields[1:]]
        if any(not 0 <= w < WORD for w in words):
            print(f"line {number}: a word is out of range: {line}", file=sys.stderr)
            return 2
        s, xs = words[0], words[1:9]
        seq = (words[9:17], words[17])
        blk = (words[18:26], words[26])
        want_seq = sequential(OPS[name], s, xs)
        want_blk = blocked(OPS[name], s, xs)
        if seq != want_seq or blk != want_blk:
            mismatches += 1
            print(f"line {number}: {name}({s}; {' '.join(map(str, xs))}): vector {seq} {blk}, "
                  f"Python {want_seq} {want_blk}")
        inputs[name].append((s, tuple(xs)))
        if want_seq != want_blk:
            differs[name] += 1
        if name == "wrapping_sub" and (s, tuple(xs)) == CONTROL:
            if want_seq != SUB_SEQ or want_blk != SUB_BLOCKED:
                problems.append("Python does not give the values of the Lean theorems on the control input")
    print(f"Lean vectors compared with Python's int: {len(lines)}, {mismatches} mismatches")
    print("blocked form differs from the sequential scan: "
          + ", ".join(f"{name} {differs[name]}" for name in OPS))
    for name in OPS:
        if not inputs[name] or inputs[name][0] != CONTROL:
            problems.append(f"the first input of {name} is not the control input")
        if inputs[name] != inputs["xor"]:
            problems.append(f"the inputs of {name} differ from those of xor")
    for name in LAWFUL:
        if differs[name] != 0:
            problems.append(f"the blocked form of the lawful instance {name} differs from the sequential scan")
    if differs["wrapping_sub"] == 0:
        problems.append("the blocked form of wrapping_sub never differs from the sequential scan")
    for p in problems:
        print(f"requirement not met: {p}")
    return 1 if mismatches or problems else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
