#!/usr/bin/env python3
"""Write the guard twins of the trial (PREREGISTRATION.md, Controls, "Guard twins").

Usage: python3 -I tools/twins.py SRCDIR OUTDIR

Reads every SRCDIR/OfferTrial/*.lean. Every `#guard` must be directly preceded by a line
`-- guard <id>` (ids unique; the prediction is the part of the id before the first dot) and
followed, after its last line, by a line `-- twin: <old> ==> <new>`. The twin is the guard with
the first occurrence of `<old>` after the guard's first `==` replaced by `<new>` (which may be
empty). Writes OUTDIR/<id>.lean: the imports `import OfferTrial.<Module>`, the `open` lines of the
module, `namespace OfferTrial`, the twin, `end OfferTrial`. Prints the number of guards and of
twins per prediction, and exits 1 when they differ, when a twin does not change its guard, or
when a guard has no id or no twin. Each twin must then fail on its own (check.sh compiles it).
"""
import re
import sys
from pathlib import Path


def main():
    if len(sys.argv) != 3:
        print(__doc__, file=sys.stderr)
        return 2
    src, out = Path(sys.argv[1]), Path(sys.argv[2])
    out.mkdir(parents=True, exist_ok=True)
    problems, guards, twins = [], {}, {}
    for f in sorted((src / "OfferTrial").glob("*.lean")):
        module = "OfferTrial." + f.stem
        lines = f.read_text().splitlines()
        opens = [l for l in lines if l.startswith("open ")]
        i = 0
        while i < len(lines):
            line = lines[i]
            if not line.startswith("#guard"):
                i += 1
                continue
            m = re.fullmatch(r"-- guard (\S+)", lines[i - 1]) if i > 0 else None
            if not m:
                problems.append(f"{f}:{i + 1}: a #guard without `-- guard <id>`")
                i += 1
                continue
            ident = m.group(1)
            body = [line]
            j = i + 1
            while j < len(lines) and not lines[j].startswith("-- twin:") \
                    and not lines[j].startswith(("-- guard ", "#guard")) and lines[j].strip() != "":
                body.append(lines[j])
                j += 1
            if j >= len(lines) or not lines[j].startswith("-- twin:"):
                problems.append(f"{f}:{i + 1}: guard {ident} has no `-- twin:` line after it")
                i = j
                continue
            tm = re.fullmatch(r"-- twin: (.+?) ==>(?: (.*))?", lines[j])
            if not tm:
                problems.append(f"{f}:{j + 1}: malformed twin line")
                i = j + 1
                continue
            old, new = tm.group(1), tm.group(2) or ""
            text = "\n".join(body)
            k = text.find("==")
            if k < 0:
                problems.append(f"{f}:{i + 1}: guard {ident} has no `==`")
                i = j + 1
                continue
            pos = text.find(old, k + 2)
            if pos < 0:
                problems.append(f"{f}:{i + 1}: the twin's text {old!r} is not on the right of `==` in {ident}")
                i = j + 1
                continue
            twin = text[:pos] + new + text[pos + len(old):]
            if twin == text:
                problems.append(f"{f}:{i + 1}: the twin of {ident} does not change it")
            if ident in guards:
                problems.append(f"guard id {ident} twice")
            pred = ident.split(".", 1)[0]
            guards.setdefault(ident, pred)
            twins[ident] = pred
            (out / f"{ident}.lean").write_text(
                f"import {module}\n\n" + "\n".join(opens) + "\n\nnamespace OfferTrial\n\n"
                + twin + "\n\nend OfferTrial\n")
            i = j + 1
    preds = sorted(set(guards.values()) | set(twins.values()))
    for p in preds:
        g = sum(1 for v in guards.values() if v == p)
        t = sum(1 for v in twins.values() if v == p)
        print(f"{p}: {g} guards, {t} twins")
        if g != t:
            problems.append(f"{p}: {g} guards but {t} twins")
    print(f"total: {len(guards)} guards, {len(twins)} twins")
    for p in problems:
        print("twins:", p, file=sys.stderr)
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main())
