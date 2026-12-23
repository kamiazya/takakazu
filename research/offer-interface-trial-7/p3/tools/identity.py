#!/usr/bin/env python3
"""Check the wrapper copies of trial 7 against F's text (PREREGISTRATION.md, section 5.1:
"The replacement texts in P3 are byte for byte those below"). Text only: it builds nothing.

Usage: python3 -I tools/identity.py FDIR WRAPPERS_DIR

FDIR is a checkout of F (or any directory holding F's `Evidentc/Realization/` files);
WRAPPERS_DIR is `lean/OfferTrial/Wrappers/`, one module per row (`<row>.lean`, `O8p.lean` for
O8′). Each module must hold the wrapper of its own row and of no other. For each line
`-- wrapper <row> <file> <declaration>` of a module, the wrapper is the text from the next line up to the first empty line. F's declaration is the text
from the line that begins with `def <declaration> ` or `private def <declaration> ` up to the
first empty line (it must occur once). The check: F's declaration, with `private ` removed from
its first line, with the declared name replaced by the wrapper's name in the first line, and with
the row's target replaced by its replacement (`tools/mutate.py`'s table, exactly one occurrence
inside the declaration), is byte for byte the wrapper. Every row of the table must have exactly
one wrapper. Exits 0 only when every check passes.
"""
import importlib.util
import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent


def load_mutations():
    # Loading `mutate.py` must not write `tools/__pycache__/` into the trial directory.
    sys.dont_write_bytecode = True
    spec = importlib.util.spec_from_file_location("mutate", HERE / "mutate.py")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod.MUTATIONS


def block_from(lines, i):
    out = []
    while i < len(lines) and lines[i] != "":
        out.append(lines[i])
        i += 1
    return out


def f_declaration(text, name):
    lines = text.split("\n")
    starts = [i for i, l in enumerate(lines)
              if l.startswith(f"def {name} ") or l.startswith(f"private def {name} ")]
    if len(starts) != 1:
        return None, f"declaration {name} occurs {len(starts)} times"
    return block_from(lines, starts[0]), None


def main(argv):
    if len(argv) != 2:
        print(__doc__, file=sys.stderr)
        return 2
    fdir, wdir = Path(argv[0]), Path(argv[1])
    table = load_mutations()
    seen = {}
    ok = True
    items = []
    for path in sorted(wdir.glob("*.lean")):
        lines = path.read_text(encoding="utf-8").split("\n")
        for i, line in enumerate(lines):
            m = re.fullmatch(r"-- wrapper (\S+) (\S+) (\S+)", line)
            if m:
                items.append((path, lines, i, m))
    for path, lines, i, m in items:
        row, file, decl = m.groups()
        seen[row] = seen.get(row, 0) + 1
        if row.replace("′", "p") != path.stem:
            print(f"FAIL {row}: its wrapper is in {path.name}, not in its own module"); ok = False; continue
        wrapper = block_from(lines, i + 1)
        if row not in table:
            print(f"FAIL {row}: not a row of mutate.py"); ok = False; continue
        _, tfile, _, old, new, _ = table[row]
        if tfile != file:
            print(f"FAIL {row}: file {file}, the table says {tfile}"); ok = False; continue
        fdecl, err = f_declaration((fdir / file).read_text(encoding="utf-8"), decl)
        if err:
            print(f"FAIL {row}: {err}"); ok = False; continue
        wm = re.match(r"def (\S+) ", wrapper[0]) if wrapper else None
        if not wm:
            print(f"FAIL {row}: the wrapper does not begin with `def <name> `"); ok = False; continue
        first = fdecl[0].removeprefix("private ")
        first = first.replace(f"def {decl} ", f"def {wm.group(1)} ", 1)
        body = "\n".join([first] + fdecl[1:])
        n = body.count(old)
        if n != 1:
            print(f"FAIL {row}: the target occurs {n} times in {decl}"); ok = False; continue
        expected = body.replace(old, new, 1)
        if expected == "\n".join(wrapper):
            print(f"PASS {row}: {wm.group(1)} is {decl} with the replacement, byte for byte")
        else:
            print(f"FAIL {row}: {wm.group(1)} differs from {decl} with the replacement"); ok = False
    for row in table:
        if seen.get(row, 0) != 1:
            print(f"FAIL {row}: {seen.get(row, 0)} wrappers (one is required)"); ok = False
    print("identity: all pass" if ok else "identity: FAIL")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
