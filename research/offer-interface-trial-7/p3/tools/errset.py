#!/usr/bin/env python3
"""ES: the set of declarations that report an error in a build log (trial 6, a trial copy of
trial 4's `tools/errset.py` with the correction registered in PREREGISTRATION.md, Instruments).

Usage: python3 -I tools/errset.py LOG ROOT [--expect NAME ... | --quote | --names]

Reads the `error: <file>:<line>:<col>: ...` lines of a `lake build` log. For each, it finds the
declaration of ROOT/<file> to which the error belongs, by the corrected rule:

1. A declaration's span starts at its doc comment: the line of the `/--` that opens the
   comment ending on the line directly above the declaration, or the line of an attribute
   `@[` directly above it. Otherwise it starts at the declaration's keyword line.
2. An error at line L is attributed to the declaration with the largest span start <= L.

(Trial 4's rule attributed the error to the nearest line at or above L that starts a
declaration, so an error reported at the first line of a doc comment went to the declaration
before it.) A declaration is a line, outside a block comment, that declares (`theorem`, `lemma`,
`def`, `abbrev`, `instance`, `structure`, `inductive`, `example`, possibly after attributes and
modifiers). Its name is the full name: the namespaces open at that line (`namespace` and `end`
lines outside block comments; `section`, `mutual` and their `end` add nothing), then the name
as written (`<command at FILE:LINE>` for a command without a name).

Prints the set, sorted, one `error set: <full name> (<file>)` per line. With --names, prints only
the full names, sorted, one per line (the self-test's form). With --expect, compares the set of
full names with the names given and exits 1 when they differ. With --quote (mutations), also
prints, for each declaration of the set, its text from the keyword line up to the line with `:=`
(at most 12 lines), and the first error reported in it. An error without a file location is
printed (not with --names) and makes the comparison fail.
"""
import re
import sys
from pathlib import Path

ERR = re.compile(r"error: (?:\./)*([^\s:]+\.lean):(\d+):(\d+):")
DECL = re.compile(r"^(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|partial|unsafe)\s+)*"
                  r"(theorem|lemma|def|abbrev|instance|structure|inductive|example)\b\s*([^\s:({\[]*)")
NAMESPACE = re.compile(r"^namespace\s+(\S+)")
SECTION = re.compile(r"^(?:section|mutual)\b")
END = re.compile(r"^end\b")


def comment_depths(lines):
    """The block-comment depth at the start of each line (Lean block comments nest). A `--`
    outside a block comment ends the scan of its line."""
    depths, depth = [], 0
    for line in lines:
        depths.append(depth)
        i = 0
        while i < len(line):
            two = line[i:i + 2]
            if depth == 0 and two == "--":
                break
            if two == "/-":
                depth += 1
                i += 2
            elif depth > 0 and two == "-/":
                depth -= 1
                i += 2
            else:
                i += 1
    return depths


def declarations(text, file):
    """[(span start, keyword line, full name)], lines 0-based, in file order."""
    lines = text.splitlines()
    depths = comment_depths(lines)
    scopes = []  # ("ns", [components]) or ("sec", [])
    out = []
    for i, line in enumerate(lines):
        if depths[i] > 0:
            continue
        m = NAMESPACE.match(line)
        if m:
            scopes.append(("ns", m.group(1).split(".")))
            continue
        if SECTION.match(line):
            scopes.append(("sec", []))
            continue
        if END.match(line):
            if scopes:
                scopes.pop()
            continue
        m = DECL.match(line)
        if not m:
            continue
        name = m.group(2)
        if m.group(1) == "example" or not name:
            full = f"<command at {file}:{i + 1}>"
        elif name.startswith("_root_."):
            full = name[len("_root_."):]
        else:
            prefix = [c for kind, cs in scopes if kind == "ns" for c in cs]
            full = ".".join(prefix + [name])
        start = i
        if start > 0 and lines[start - 1].startswith("@["):
            start -= 1
        j = start - 1
        if j >= 0 and lines[j].rstrip().endswith("-/") and depths[start] == 0:
            # The comment that ends on line j: the latest line at or above j where it opened,
            # at depth 0 at the start of that line. It counts only when it is a doc comment.
            k = j
            while k > 0 and not (depths[k] == 0 and "/-" in lines[k]):
                k -= 1
            if depths[k] == 0 and lines[k].lstrip().startswith("/--"):
                start = k
        out.append((start, i, full))
    return out


_cache = {}


def decls_of(root, file):
    if file not in _cache:
        _cache[file] = declarations((root / file).read_text(), file)
    return _cache[file]


def enclosing(root, file, line):
    """(full name, keyword line) of the declaration with the largest span start <= line - 1."""
    best = None
    for start, kw, full in decls_of(root, file):
        if start <= line - 1 and (best is None or start >= best[0]):
            best = (start, kw, full)
    if best is None:
        return f"<before any declaration at {file}:{line}>", None
    return best[2], best[1]


def statement(root, file, start):
    lines = (root / file).read_text().splitlines()
    out = []
    for l in lines[start:start + 12]:
        out.append(l)
        if ":=" in l:
            break
    return out


def main(argv):
    if len(argv) < 2:
        print(__doc__, file=sys.stderr)
        return 2
    log, root = Path(argv[0]), Path(argv[1])
    expect, quote, names = None, False, False
    if len(argv) > 2:
        if argv[2:] == ["--quote"]:
            quote = True
        elif argv[2:] == ["--names"]:
            names = True
        elif argv[2] != "--expect":
            print(__doc__, file=sys.stderr)
            return 2
        else:
            expect = set(argv[3:])
    found, unlocated, first = {}, [], {}
    for l in log.read_text(errors="replace").splitlines():
        if "error" not in l:
            continue
        m = ERR.search(l)
        if m:
            name, kw = enclosing(root, m.group(1), int(m.group(2)))
            found.setdefault(name, m.group(1))
            first.setdefault(name, (kw, l.strip()))
        elif re.search(r"(^|\s)error:", l) and "build failed" not in l.lower():
            unlocated.append(l.strip())
    if names:
        for name in sorted(found):
            print(name)
        return 0
    for name in sorted(found):
        print(f"error set: {name} ({found[name]})")
        if quote:
            kw, err = first[name]
            if kw is not None:
                for t in statement(root, found[name], kw):
                    print(f"    | {t}")
            print(f"    first error: {err[:400]}")
    for u in unlocated:
        print(f"error without a location: {u}")
    print(f"error set: {len(found)} declarations")
    if expect is None:
        return 0
    got = set(found)
    if got == expect and not unlocated:
        print("error set: equal to the expected set")
        return 0
    for n in sorted(expect - got):
        print(f"error set: expected but absent: {n}")
    for n in sorted(got - expect):
        print(f"error set: present but not expected: {n}")
    return 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
