#!/usr/bin/env python3
"""B1 (PREREGISTRATION.md, section 6.2, line 581; section 2, line 177): the declarations that tool E
is expected to report as added, removed or restated between `main` and F, and the comparison of
tool E's output with that list.

Usage:
  python3 -I tools/b1.py modules REPO COMMIT          the modules tool E is given at COMMIT
  python3 -I tools/b1.py expected REPO                the expected list (B1-EXPECTED.tsv)
  python3 -I tools/b1.py check REPO EXPECTED MAIN_OUT F_OUT
                                                      compare tool E's two outputs with it
  python3 -I tools/b1.py selftest                     the self-test (section 7.1), in a
                                                      scratch repository; no Lean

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
space. Its **body** is the rest of its text, up to the next declaration, `namespace`, `section`,
`end`, `open`, `variable`, `set_option` or `#` line.

Its **variables** are the binders of the `variable` commands in scope at its line (a `variable`
line and its indented continuation lines; a `section` or `namespace` drops those declared in it at
its `end`) that it uses: a named binder whose name occurs as a word in its statement, then, until
nothing changes, a named binder whose name occurs in a used binder, and an unnamed binder (`[C x]`)
whose text names a used one. Its **variable signature** is the list of the used binders' texts,
each with its white space made one space, in the order they were declared.

**The expected list** (`expected`):
- `added`: a source declaration at F whose name is not one at `main`;
- `removed`: the converse;
- `restated`: a name at both whose statement differs, or (**G4**) whose statement is the same
  text and whose variable signature differs (its type changes through a `variable` line);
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

**The self-test** (`selftest`). In a scratch git repository with two commits of one small Lean
file, it writes the expected list and checks: (1) the list holds the added, removed and restated
names and a G4 name (a theorem whose text is the same and whose `variable` binder changed), and no
unchanged name; (2) `check` gives 0 differences on two tool E outputs consistent with the list;
(3) a missing name (the G4 theorem's type line equal in both outputs) gives `MISSING`; (4) an
extra name (an unchanged theorem's type line differing) gives `EXTRA`; (5) an undeclared
differing name gives `UNLISTED`; (6) a generated name (`<source>.match_1`) that differs gives
nothing. It exits 0 only when all six hold. These are six inputs, not a proof of the rule.

**Known limits of the rule (a reading, stated in advance).** The statement is compared as text.
A type that changes without a change of its text, other than through a used `variable` binder
(G4), is not listed. That happens through a changed name it resolves to, or an auto-bound
implicit. A text change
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
VARIABLE = re.compile(r"^variable\b")
OPEN_B, CLOSE_B = "({[⦃", ")}]⦄"


def binders(text):
    """The binder groups of a `variable` command: [(names, text)], `names` empty when unnamed."""
    out, depth, start = [], 0, None
    for i, ch in enumerate(text):
        if ch in OPEN_B:
            if depth == 0:
                start = i
            depth += 1
        elif ch in CLOSE_B:
            depth -= 1
            if depth == 0 and start is not None:
                g = " ".join(text[start:i + 1].split())
                inner = g[1:-1]
                names = inner.split(" : ", 1)[0].split() if " : " in inner else []
                out.append((names, g))
                start = None
    return out


def words(s):
    return set(re.findall(r"[^\s()\[\]{}⦃⦄,:.→×]+", s))


def used(stmt, scope):
    """The variable signature of a statement under the binders `scope` (in declaration order)."""
    have, sig_idx = words(stmt), set()
    changed_ = True
    while changed_:
        changed_ = False
        for k, (names, g) in enumerate(scope):
            if k in sig_idx:
                continue
            if names and any(n in have for n in names) or not names and words(g) & used_names(scope, sig_idx):
                sig_idx.add(k); have |= words(g); changed_ = True
    return tuple(scope[k][1] for k in sorted(sig_idx))


def used_names(scope, idx):
    return {n for k in idx for n in scope[k][0]}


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
    stack, starts, top = [], [], []   # stack: (kind, components, variables); top: file-level variables
    for n, line in enumerate(lines):
        if BOUNDARY.match(line) and starts and starts[-1][0] != n:
            starts.append((n, None, None, None, None, None))
        m = NAMESPACE.match(line)
        if m:
            stack.append(("ns", m.group(1).split("."), [])); continue
        if SECTION.match(line):
            stack.append(("sec", [], [])); continue
        m = END.match(line)
        if m:
            # `end A.B` closes `namespace A.B`; `end` and `end S` close a section or `mutual`.
            if stack:
                stack.pop()
            continue
        if VARIABLE.match(line):
            k, text = n + 1, line
            while k < len(lines) and lines[k][:1] == " ":
                text += " " + lines[k]; k += 1
            (stack[-1][2] if stack else top).extend(binders(text[len("variable"):]))
            continue
        m = DECL.match(line)
        if m:
            ns = [c for kind, comps, _ in stack if kind == "ns" for c in comps]
            scope = top + [b for _, _, vs in stack for b in vs]
            starts.append((n, m.group(1), m.group(2), m.group(3), ns, list(scope)))
    out = []
    for j, (n, mods, kw, name, ns, scope) in enumerate(starts):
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
        out.append((full, kw, stmt, body, n + 1, used(stmt, scope)))
    return out


def table(repo, commit):
    t = {}
    for p in files_at(repo, commit):
        for full, kw, stmt, body, line, sig in declarations(repo, commit, p):
            t[full] = (stmt, body, p, sig)
    return t


def expected(repo):
    a, b = table(repo, MAIN), table(repo, F)
    rows = []
    for n in sorted(set(b) - set(a)):
        rows.append(("added", n, b[n][2]))
    for n in sorted(set(a) - set(b)):
        rows.append(("removed", n, a[n][2]))
    for n in sorted(set(a) & set(b)):
        if a[n][0] != b[n][0] or a[n][3] != b[n][3]:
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


SELF_MAIN = """namespace T
variable {ks : List Nat}
theorem keep : ks = ks := rfl
theorem g4 : ks.length = ks.length := rfl
theorem same (n : Nat) : n = n := rfl
theorem gone : True := trivial
theorem restate : 1 = 1 := rfl
def unchanged (n : Nat) : Nat := n
end T
"""
SELF_F = """namespace T
variable {ks : List Int}
theorem keep : ks = ks := rfl
theorem g4 : ks.length = ks.length := rfl
theorem same (n : Nat) : n = n := rfl
theorem new : True := trivial
theorem restate : 2 = 2 := rfl
def unchanged (n : Nat) : Nat := n
end T
"""


def selftest():
    """Section 7.1: the self-test of this tool, on a scratch repository (see the docstring)."""
    import tempfile
    global MAIN, F, VALUE_NAMES
    saved = (MAIN, F, VALUE_NAMES)
    ok = True

    def expect(name, cond):
        nonlocal ok
        print(("PASS " if cond else "FAIL ") + name)
        ok = ok and cond
    with tempfile.TemporaryDirectory() as d:
        env = ["-c", "user.name=b1", "-c", "user.email=b1@invalid", "-c", "commit.gpgsign=false"]
        subprocess.run(["git", "-C", d, "init", "-q"], check=True)
        path = f"{d}/T.lean"
        commits = []
        for text in (SELF_MAIN, SELF_F):
            open(path, "w", encoding="utf-8").write(text)
            subprocess.run(["git", "-C", d, "add", "T.lean"], check=True)
            subprocess.run(["git", "-C", d, *env, "commit", "-q", "-m", "x"], check=True)
            commits.append(git(d, "rev-parse", "HEAD").strip())
        MAIN, F, VALUE_NAMES = commits[0], commits[1], []
        try:
            rows = {(k, n) for k, n, _ in expected(d)}
            want = {("added", "T.new"), ("removed", "T.gone"), ("restated", "T.restate"),
                    ("restated", "T.g4"), ("restated", "T.keep")}
            expect("1 the expected list (added, removed, restated, G4; nothing unchanged)", rows == want)
            exp = f"{d}/expected.tsv"
            with open(exp, "w", encoding="utf-8") as f:
                for k, n in sorted(rows):
                    f.write(f"{k}\t{n}\tT.lean\n")
            base_a = {"T.keep": "@Eq (List Nat) ks ks", "T.g4": "ks.length = ks.length over Nat",
                      "T.same": "∀ (n : Nat), n = n", "T.gone": "True", "T.restate": "1 = 1",
                      "T.unchanged": "Nat → Nat", "T.unchanged.match_1": "a"}
            base_b = {"T.keep": "@Eq (List Int) ks ks", "T.g4": "ks.length = ks.length over Int",
                      "T.same": "∀ (n : Nat), n = n", "T.new": "True", "T.restate": "2 = 2",
                      "T.unchanged": "Nat → Nat", "T.unchanged.match_1": "a"}

            def run(a, b):
                fa, fb = f"{d}/a.txt", f"{d}/b.txt"
                for fn, tbl in ((fa, a), (fb, b)):
                    with open(fn, "w", encoding="utf-8") as f:
                        for n in sorted(tbl):
                            f.write(f"{n}\t{tbl[n]}\n")
                import contextlib
                import io
                buf = io.StringIO()
                with contextlib.redirect_stdout(buf):
                    rc = check(d, exp, fa, fb)
                return rc, buf.getvalue()
            rc, out = run(base_a, base_b)
            expect("2 consistent outputs: 0 differences", rc == 0 and " 0 differences" in out)
            rc, out = run(base_a, dict(base_b, **{"T.g4": base_a["T.g4"]}))
            expect("3 a missing name (G4) is reported", rc == 1 and "MISSING restated T.g4" in out)
            rc, out = run(base_a, dict(base_b, **{"T.same": "∀ (n : Int), n = n"}))
            expect("4 an extra name is reported", rc == 1 and "EXTRA restated T.same" in out)
            rc, out = run(base_a, dict(base_b, **{"T.stray": "x"}))
            expect("5 an undeclared differing name is UNLISTED", rc == 1 and "UNLISTED T.stray" in out)
            rc, out = run(base_a, dict(base_b, **{"T.unchanged.match_1": "b"}))
            expect("6 a generated name is not compared", rc == 0)
        finally:
            MAIN, F, VALUE_NAMES = saved
    print("b1 selftest: " + ("all pass" if ok else "FAIL"))
    return 0 if ok else 1


def main(argv):
    try:
        if len(argv) == 3 and argv[0] == "modules":
            for p in files_at(argv[1], argv[2]):
                print(module_of(p))
            return 0
        if argv == ["selftest"]:
            return selftest()
        if len(argv) == 2 and argv[0] == "expected":
            a, b = table(argv[1], MAIN), table(argv[1], F)
            g4 = sum(1 for n in set(a) & set(b) if a[n][0] == b[n][0] and a[n][3] != b[n][3])
            print(f"# B1's expected list: tools/b1.py expected, from {MAIN} to {F}")
            print(f"# restated by G4 (same statement text, a used variable binder changed): {g4}")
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
