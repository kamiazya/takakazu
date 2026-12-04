#!/usr/bin/env python3
"""Count the instructions of the functions scan4_* in two LLVM IR files and compare them.

Usage: count_ops.py GENERIC.ll EMITTED.ll NAME...

GENERIC.ll is the optimized LLVM IR of probe_generic.rs (the hand-written generic scan at each
instance, monomorphized by rustc) and EMITTED.ll that of the emitted Rust (`generate rust`),
both from `rustc --emit=llvm-ir -C opt-level=3 -C codegen-units=1`. For each NAME (for example
scan4_xor) the one function whose symbol contains NAME is taken from each file. Printed for
each: `llvm-ops NAME.generic: ...` and `llvm-ops NAME.emitted: ...`, the numbers of its
arithmetic and bitwise instructions by opcode (`xor=4`; `none` when there is none); and
`llvm-seq NAME: same` or `different`, whether the two functions have the same opcodes in the
same order, every instruction counted (stores, address computations and the return included).
Last, `llvm-same: K of N functions`.

A difference is a result, not a failure. Exit code 0 when every NAME was found once in each
file, 1 otherwise, 2 on a usage error. This is a count of one compiler's output at one
optimization level on one target, not a benchmark.
"""
import re
import sys

ARITHMETIC = ("add", "sub", "mul", "udiv", "urem", "and", "or", "xor", "shl", "lshr", "ashr")
DEFINE = re.compile(r"^define .*@([A-Za-z0-9_.$]+)\(")
INSTRUCTION = re.compile(r"^\s+(?:%[A-Za-z0-9_.]+ = )?(?:tail |musttail |notail )?([a-z]+)\b")


def functions(path):
    """Symbol -> the opcodes of its instructions, in order."""
    found, current = {}, None
    with open(path, encoding="utf-8") as f:
        for line in f:
            m = DEFINE.match(line)
            if m:
                current = found.setdefault(m.group(1), [])
            elif line.startswith("}"):
                current = None
            elif current is not None:
                m = INSTRUCTION.match(line)
                if m:
                    current.append(m.group(1))
    return found


def pick(fns, name, path):
    hits = [ops for symbol, ops in fns.items() if re.search(rf"{name}(?![a-z0-9_])", symbol)]
    if len(hits) != 1:
        sys.exit(f"{path}: {len(hits)} functions whose symbol contains {name}, expected 1")
    return hits[0]


def counts(ops):
    parts = [f"{op}={ops.count(op)}" for op in ARITHMETIC if op in ops]
    return " ".join(parts) if parts else "none"


def main(argv):
    if len(argv) < 3:
        print(__doc__, file=sys.stderr)
        return 2
    generic_path, emitted_path, names = argv[0], argv[1], argv[2:]
    generic, emitted = functions(generic_path), functions(emitted_path)
    same = 0
    for name in names:
        g, e = pick(generic, name, generic_path), pick(emitted, name, emitted_path)
        print(f"llvm-ops {name}.generic: {counts(g)}")
        print(f"llvm-ops {name}.emitted: {counts(e)}")
        print(f"llvm-seq {name}: {'same' if g == e else 'different'} ({len(g)} and {len(e)} instructions)")
        same += g == e
    print(f"llvm-same: {same} of {len(names)} functions")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
