#!/usr/bin/env python3
"""Prepare the controls N4 of the trial (PREREGISTRATION.md, Negative controls).

Usage: python3 -I controls/n4.py OUTDIR

Reads the guards of PlanCheck/*.lean and the controls of controls/N4.lean, run from the
directory of the trial. Every `#guard` of the sources must be directly preceded by a line
`-- guard <id>`, with ids unique; every block of controls/N4.lean starts with `-- control <id>`.
For the predictions that N4 serves (H1, H2, H8, H9, H10, H11) the ids of the controls must be
exactly the ids of the guards, and each control must keep the guard's left side of `==` (the
value under test) and change its right side (the expected value). Writes OUTDIR/<id>.lean for
each control, the header of controls/N4.lean followed by the control, and prints the number of
guards and of controls per prediction. Exit code 0 when every condition holds, 1 otherwise.
"""
import re
import sys
from pathlib import Path

SERVED = ("H1", "H2", "H8", "H9", "H10", "H11")
SOURCES = sorted(Path("PlanCheck").glob("*.lean"))
CONTROLS = Path("controls/N4.lean")


def blocks(lines, tag):
    """The pairs (id, text) of the blocks that start with `-- <tag> <id>`: the `#guard` line
    after the tag, and the lines after it up to a blank line or the next comment or command."""
    out = []
    for i, line in enumerate(lines):
        m = re.fullmatch(r"-- " + tag + r" (\S+)", line)
        if not m:
            continue
        body = []
        for later in lines[i + 1:]:
            if body and (later.strip() == "" or later.startswith(("--", "/-", "#", "theorem", "def", "end"))):
                break
            body.append(later)
        if not body or not body[0].startswith("#guard "):
            sys.exit(f"n4: the {tag} {m.group(1)} is not followed by a #guard line")
        out.append((m.group(1), "\n".join(body)))
    return out


def prediction(ident):
    return ident.split(".", 1)[0]


def sides(text):
    left, sep, right = text.partition("==")
    if not sep:
        sys.exit(f"n4: no `==` in {text!r}")
    return left, right


def main():
    if len(sys.argv) != 2:
        print("usage: n4.py OUTDIR", file=sys.stderr)
        return 2
    outdir = Path(sys.argv[1])
    problems = []
    guards = {}
    for source in SOURCES:
        lines = source.read_text().splitlines()
        for number, line in enumerate(lines):
            if line.startswith("#guard") and not re.fullmatch(r"-- guard \S+", lines[number - 1]):
                problems.append(f"{source}:{number + 1}: a #guard without a `-- guard <id>` line")
        for ident, text in blocks(lines, "guard"):
            if ident in guards:
                problems.append(f"guard id {ident} twice")
            guards[ident] = text
    text = CONTROLS.read_text()
    first = text.index("\n-- control ")
    header = text[:first + 1]
    controls = {}
    for ident, body in blocks(text.splitlines(), "control"):
        if ident in controls:
            problems.append(f"control id {ident} twice")
        controls[ident] = body
    preds = sorted({prediction(i) for i in list(guards) + list(controls)},
                   key=lambda p: int(p[1:]))
    for pred in preds:
        g = sorted(i for i in guards if prediction(i) == pred)
        c = sorted(i for i in controls if prediction(i) == pred)
        served = pred in SERVED
        print(f"{pred}: {len(g)} guards, {len(c)} controls"
              + ("" if served else " (N4 is not registered for this prediction)"))
        if served and g != c:
            problems.append(f"{pred}: guards without a control: {sorted(set(g) - set(c))}; "
                            f"controls without a guard: {sorted(set(c) - set(g))}")
        if not served and c:
            problems.append(f"{pred}: controls for a prediction that N4 does not serve")
    for pred in SERVED:
        if not any(prediction(i) == pred for i in guards):
            problems.append(f"{pred}: no guard")
    for ident in sorted(set(guards) & set(controls)):
        gl, gr = sides(guards[ident])
        cl, cr = sides(controls[ident])
        if gl != cl:
            problems.append(f"{ident}: the control changes the value under test")
        if gr == cr:
            problems.append(f"{ident}: the control does not change the expected value")
    if problems:
        for p in problems:
            print("n4: " + p, file=sys.stderr)
        return 1
    outdir.mkdir(parents=True, exist_ok=True)
    for old in outdir.glob("*.lean"):
        old.unlink()
    for ident, body in sorted(controls.items()):
        (outdir / f"{ident}.lean").write_text(header + body + "\n")
    served_guards = sum(1 for i in guards if prediction(i) in SERVED)
    print(f"N4: {served_guards} guards of H1, H2, H8-H11, {len(controls)} controls written to {outdir}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
