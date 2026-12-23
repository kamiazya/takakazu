#!/usr/bin/env python3
"""B1 (PREREGISTRATION.md, section 6.2, line 581; section 2, line 177): the declarations that tool E
is expected to report as added, removed or restated between `main` and F, and the comparison of
tool E's output with that list.

Usage:
  python3 -I tools/b1.py modules REPO COMMIT          the modules tool E is given at COMMIT
  python3 -I tools/b1.py expected REPO                the expected list (B1-EXPECTED.tsv)
  python3 -I tools/b1.py check REPO EXPECTED MAIN_OUT F_OUT
                                                      compare tool E's two outputs with it

`main` and F are fixed below. Text only: it reads `git show` and files, and runs no Lean.

**The modules.** Tool E is given, at each commit, the module of every `.lean` file that
`git diff --name-only main F` lists and that exists at that commit (a file under `std/` is the
module of its path below `std/`).

**The source declarations.** In those files, a declaration is a line outside a block comment
that begins, after attributes `@[...]` and the modifiers `private`, `protected`,
`noncomputable`, `partial`, `unsafe`, `nonrec`, with `theorem`, `lemma`, `def`, `abbrev`,
`instance`, `structure`, `class`, `inductive`, `opaque` or `axiom`. Its full name is that of the
namespaces open at that line (`namespace` and `end`; `section`, `mutual` and their `end` add
nothing) and the name as written (`_root_.` drops them). A `private` declaration is named as Lean
names it: `_private.<module>.0.<full name>`. An `instance` without a name has no name here and is
listed as `instance <file>:<line>`. Its **statement** is its text from the declaration's keyword
up to the first `:=`, ` where` or `|` that ends the header, with runs of white space made one
space. Its **body** is the rest of its text, up to the next declaration or section line.

**The expected list** (`expected`):
- `added`: a source declaration at F whose name is not one at `main`;
- `removed`: the converse;
- `restated`: a name at both whose statement differs;
- `value`: one of tool E's 22 fixed constants (`tools/toolE/StmtDiff.lean`, `valueNames`) whose
  body differs.
Unnamed instances that are added, removed or changed are listed with their position. Their
lines in tool E's output are generated names, so rule G3 below treats them.

**The rule for generated constants** (`check`). Tool E prints every constant of
`moduleData.constNames`. A printed name is a **source name** if it is the name of a source
declaration at either commit. Otherwise it is **generated** when one of these holds:
- G1: a component-wise proper prefix of it is a source name (constructors, projections,
  `match_<n>`, `proof_<n>`, `eq_<n>`, `eq_def`, `rec`, `casesOn`, `_unary`, `induct`, …);
- G2: one of its components begins with `_`, or it contains `✝` or `_hyg` (auxiliary lemmas,
  macro scopes);
- G3: its last component begins with `inst` (derived and unnamed instances).
`check` compares, between the two outputs, the type line of every source name and the value line
of the 22 fixed constants. It derives `added`, `removed`, `restated` and `value` as above, and
requires that set to equal the expected list, with the unnamed instances left out. A generated
constant is not compared. A printed name that differs between the outputs and is neither a source
name nor generated is reported as `UNLISTED`, and makes the comparison fail.

Prints `MISSING <kind> <name>` (listed, not reported), `EXTRA <kind> <name>` (reported, not
listed), `UNLISTED <name>`, then `b1: <n> listed, <m> reported, <k> differences`. Exit codes: 0
equal, 1 different, 2 malformed input.

**Known limits of the rule (a reading, stated in advance).** The statement is compared as text.
A type that changes without a change of its text is not listed. That happens through a changed
`variable` line it uses, a changed name it resolves to, or an auto-bound implicit. A text change
that leaves the type equal is listed. Either way the comparison fails: by the strict reading of
section 6.1a, B1 is then refuted.
"""
import re
import subprocess
import sys

MAIN = "fee578cefa04ec2d875954e787448a3b29d0167f"
F = "49b2f4250ec34c67722acd4ef473ab8b8286e6da"

R = "Evidentc.Realization."
PRIV = "_private.Evidentc.Realization.Select.0." + R
VALUE_NAMES = [R + n for n in (
    "Selection.Facts.value?", "Selection.retarget", "Selection.Candidate.profile",
    "Selection.Candidate.facts", "repeated", "ambiguities", "hardExclusions",
    "assuranceExclusions", "exclusions")] + [PRIV + "survivors", R + "best",
    PRIV + "compareByObjectives", PRIV + "decideSurvivors", R + "keptBy", R + "applyTie",
    R + "sortNames", PRIV + "selectSorted", PRIV + "select", R + "selectWith",
    R + "bestCandidates", R + "AtLeastAsGood", R + "admitted"]

KEYWORDS = ("theorem", "lemma", "def", "abbrev", "instance", "structure", "class", "inductive",
            "opaque", "axiom")
DECL = re.compile(r"^(?:@\[[^\]]*\]\s*)*((?:(?:private|protected|noncomputable|partial|unsafe|nonrec)\s+)*)"
                  r"(" + "|".join(KEYWORDS) + r")\b\s*([^\s:({\[]*)")
NAMESPACE = re.compile(r"^namespace\s+(\S+)")
SECTION = re.compile(r"^(?:section|mutual|noncomputable section)\b")
END = re.compile(r"^end\b\s*(\S*)")
BOUNDARY = re.compile(r"^(?:/-!|section\b|end\b|namespace\b|open\b|variable\b|set_option\b|#)")


def git(repo, *args):
    return subprocess.run(["git", "-C", repo, *args], check=True, capture_output=True,
                          text=True).stdout


def changed(repo):
    return [p for p in git(repo, "diff", "--name-only", MAIN, F, "--", "*.lean").split() if p]


def module_of(path):
    p = path[len("std/"):] if path.startswith("std/") else path
    return p[:-len(".lean")].replace("/", ".")


def files_at(repo, commit):
    have = set(git(repo, "ls-tree", "-r", "--name-only", commit).split())
    return [p for p in changed(repo) if p in have]


def strip_comments(lines):
    """Blank out block comments (doc comments included) and line comments, keeping line numbers."""
    out, depth = [], 0
    for line in lines:
        res, i = [], 0
        while i < len(line):
            if line.startswith("/-", i):
                depth += 1; i += 2; continue
            if depth and line.startswith("-/", i):
                depth -= 1; i += 2; continue
            if not depth and line.startswith("--", i):
                break
            if not depth:
                res.append(line[i])
            i += 1
        out.append("".join(res).rstrip())
    return out


def header_end(text):
    """Index where the header ends: the first `:=`, ` where` or `|` at bracket depth 0."""
    depth = 0
    for i, ch in enumerate(text):
        if ch in "([{⟨":
            depth += 1
        elif ch in ")]}⟩":
            depth -= 1
        elif depth == 0:
            if text.startswith(":=", i) or ch == "|" or re.match(r"\swhere\b", text[i:]):
                return i
    return len(text)


def declarations(repo, commit, path):
    """[(name, kind, statement, body, line)] of PATH at COMMIT."""
    raw = git(repo, "show", f"{commit}:{path}").split("\n")
    lines = strip_comments(raw)
    mod = module_of(path)
    stack, starts = [], []
    for n, line in enumerate(lines):
        m = NAMESPACE.match(line)
        if m:
            stack.append(("ns", m.group(1).split("."))); continue
        if SECTION.match(line):
            stack.append(("sec", [])); continue
        m = END.match(line)
        if m:
            # `end A.B` closes `namespace A.B`; `end` and `end S` close a section or `mutual`.
            if stack:
                stack.pop()
            continue
        m = DECL.match(line)
        if m:
            ns = [c for kind, comps in stack if kind == "ns" for c in comps]
            starts.append((n, m.group(1), m.group(2), m.group(3), ns))
        elif BOUNDARY.match(line) and starts and starts[-1][0] != n:
            starts.append((n, None, None, None, None))
    out = []
    for j, (n, mods, kw, name, ns) in enumerate(starts):
        if kw is None:
            continue
        stop = starts[j + 1][0] if j + 1 < len(starts) else len(lines)
        text = " ".join(" ".join(lines[n:stop]).split())
        text = re.sub(r"^(?:@\[[^\]]*\]\s*)*", "", text)
        h = header_end(text)
        stmt, body = text[:h].strip(), text[h:].strip()
        if name.startswith("_root_."):
            full = name[len("_root_."):]
        elif name:
            full = ".".join(ns + [name])
        else:
            full = ""
        if full and "private" in mods.split():
            full = f"_private.{mod}.0.{full}"
        if not full:
            full = f"instance {path}:{n + 1}"
        out.append((full, kw, stmt, body, n + 1))
    return out


def table(repo, commit):
    t = {}
    for p in files_at(repo, commit):
        for full, kw, stmt, body, line in declarations(repo, commit, p):
            t[full] = (stmt, body, p)
    return t


def expected(repo):
    a, b = table(repo, MAIN), table(repo, F)
    rows = []
    for n in sorted(set(b) - set(a)):
        rows.append(("added", n, b[n][2]))
    for n in sorted(set(a) - set(b)):
        rows.append(("removed", n, a[n][2]))
    for n in sorted(set(a) & set(b)):
        if a[n][0] != b[n][0]:
            rows.append(("restated", n, b[n][2]))
    for n in VALUE_NAMES:
        if n in a and n in b and a[n][1] != b[n][1]:
            rows.append(("value", n, b[n][2]))
    return rows


def read_out(path):
    types, values = {}, {}
    for k, line in enumerate(open(path, encoding="utf-8"), 1):
        line = line.rstrip("\n")
        if not line:
            continue
        parts = line.split("\t")
        if len(parts) == 2:
            types[parts[0]] = parts[1]
        elif len(parts) == 3 and parts[1] == "value":
            values[parts[0]] = parts[2]
        else:
            raise ValueError(f"{path}:{k}: not a line of tool E")
    return types, values


def generated(name, sources):
    comps = name.split(".")
    if any(".".join(comps[:i]) in sources for i in range(1, len(comps))):
        return True
    if any(c.startswith("_") for c in comps) or "✝" in name or "_hyg" in name:
        return True
    return comps[-1].startswith("inst")


def check(repo, exp_path, main_out, f_out):
    exp = set()
    for line in open(exp_path, encoding="utf-8"):
        if line.startswith("#") or not line.strip():
            continue
        kind, name, _ = line.rstrip("\n").split("\t")
        if not name.startswith("instance "):
            exp.add((kind, name))
    (ta, va), (tb, vb) = read_out(main_out), read_out(f_out)
    sources = set(table(repo, MAIN)) | set(table(repo, F))
    got, unlisted = set(), []
    for n in sorted(set(ta) | set(tb)):
        if n in sources:
            if n not in ta:
                got.add(("added", n))
            elif n not in tb:
                got.add(("removed", n))
            elif ta[n] != tb[n]:
                got.add(("restated", n))
        elif ta.get(n) != tb.get(n) and not generated(n, sources):
            unlisted.append(n)
    for n in VALUE_NAMES:
        if va.get(n) != vb.get(n):
            got.add(("value", n))
    for k, n in sorted(exp - got):
        print(f"MISSING {k} {n}")
    for k, n in sorted(got - exp):
        print(f"EXTRA {k} {n}")
    for n in unlisted:
        print(f"UNLISTED {n}")
    d = len(exp ^ got) + len(unlisted)
    print(f"b1: {len(exp)} listed, {len(got)} reported, {d} differences")
    return 1 if d else 0


def main(argv):
    try:
        if len(argv) == 3 and argv[0] == "modules":
            for p in files_at(argv[1], argv[2]):
                print(module_of(p))
            return 0
        if len(argv) == 2 and argv[0] == "expected":
            print(f"# B1's expected list: tools/b1.py expected, from {MAIN} to {F}")
            for kind, name, path in expected(argv[1]):
                print(f"{kind}\t{name}\t{path}")
            return 0
        if len(argv) == 5 and argv[0] == "check":
            return check(*argv[1:])
    except (ValueError, subprocess.CalledProcessError) as e:
        print(f"b1: {e}", file=sys.stderr)
        return 2
    print(__doc__, file=sys.stderr)
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
