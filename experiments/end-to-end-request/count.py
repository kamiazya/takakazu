"""Count the declarations of reuse.txt: per group, the declarations, their lines and their
theorems (H6 of PREREGISTRATION.md). The counts are a proxy for the work of writing them, not
a measurement of it.

A declaration is the line that starts with `def`, `theorem`, `abbrev` or `model_frontend`
followed by its name (with any of `private`, `protected`, `noncomputable` before it), and the
indented lines that follow it; its doc comment is not counted. Each declaration must occur
exactly once in its file, or the script fails.

Usage: python3 count.py reuse.txt. Prints one line per group, in the order of the file:
`group G: D declarations, L lines, T theorems`.
"""
import re
import sys

DECL = re.compile(r"^(?:(?:private|protected|noncomputable)\s+)*(def|theorem|abbrev|model_frontend)\s+(\S+)")


def declarations(path):
    lines = open(path, encoding="utf-8").read().split("\n")
    found = {}
    for i, line in enumerate(lines):
        m = DECL.match(line)
        if not m:
            continue
        n = 1
        while i + n < len(lines) and lines[i + n][:1] in (" ", "\t") and lines[i + n].strip():
            n += 1
        found.setdefault(m.group(2), []).append((m.group(1), n))
    return found


def main(argv):
    if len(argv) != 2:
        print(__doc__, file=sys.stderr)
        return 2
    groups, cache = {}, {}
    for raw in open(argv[1], encoding="utf-8"):
        line = raw.rstrip("\n")
        if not line or line.startswith("#"):
            continue
        group, path, name = line.split("\t")
        decls = cache.setdefault(path, declarations(path)).get(name, [])
        if len(decls) != 1:
            sys.exit(f"count.py: {name} occurs {len(decls)} times in {path}, expected once")
        kind, n = decls[0]
        d, l, t = groups.get(group, (0, 0, 0))
        groups[group] = (d + 1, l + n, t + (kind == "theorem"))
    for g, (d, l, t) in groups.items():
        print(f"group {g}: {d} declarations, {l} lines, {t} theorems")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
