#!/usr/bin/env python3
"""The statement diff of P1b (PREREGISTRATION.md, section 5) between B0 and T.

Usage: python3 -I tools/statements.py <git dir of a worktree> <B0> <T>

For the ten modules of Evidentc/Realization/ in the scope of P1b, it reads both commits with
`git show` and splits each file into declarations, keyed by the namespace and the declared name.

* Theorems: the statement is the text from the name to the first `:=` outside brackets, with
  comments removed and whitespace collapsed. Every theorem at B0 must be present at T with the
  same statement.
* Guards: every `#guard` / `#guard_msgs` block at B0 (the command up to the next blank line or
  declaration) must be present at T with the same text. That they hold is the build of T.
* Definitions (`def`, `abbrev`, `structure`, `inductive`, `instance`): the text without
  docstrings and comments, whitespace collapsed. A definition of B0 whose text differs at T, or
  that is missing at T, is a changed definition; it must be in the registered list.

It also lists the declarations added at T (Amendment 2: not changes, listed). It recounts the
registered counts (`grep -cE` method of section 5). Exit status 0 only if nothing outside the
registered list changed and every theorem and guard of B0 is present unchanged.
"""

import re
import subprocess
import sys

MODULES = ["Plan", "Select", "SelectControls", "Offer", "Feasible", "Examples", "OfferExamples",
           "FeasibleExamples", "Negative", "SelectChecks"]

ALLOWED_CHANGES = {"Plan.check", "Plan.admits", "Plan.toRust?", "Plan.toWgsl?", "selectWith",
                   "Candidate.allowingProfile", "Candidate.factsAllowing", "Candidate.refusals",
                   "Candidate.adopted", "selectRecordAllowing", "selectWithAllowing",
                   "Offer.selectFeasible"}

DECL = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)?((?:private |protected |noncomputable |partial |unsafe )*)"
                  r"(theorem|lemma|def|abbrev|structure|inductive|instance|class|opaque)\s+([^\s:(\[{]+)?")
BOUNDARY = re.compile(r"^\s*(/--|/-!|#guard|#eval|#print|namespace |end |section|variable|open |"
                      r"example|set_option|attribute|@\[|-- )|^\S")


def show(gitdir, rev, module):
    path = "Evidentc/Realization/%s.lean" % module
    return subprocess.run(["git", "-C", gitdir, "show", "%s:%s" % (rev, path)],
                          check=True, capture_output=True, text=True).stdout


def strip_comments(text):
    text = re.sub(r"/-.*?-/", " ", text, flags=re.S)
    text = re.sub(r"--[^\n]*", " ", text)
    return " ".join(text.split())


def statement(text):
    """The text up to the first `:=` outside brackets (or `|` arm start for pattern defs)."""
    depth = 0
    i = 0
    while i < len(text):
        c = text[i]
        if c in "([{⟨":
            depth += 1
        elif c in ")]}⟩":
            depth -= 1
        elif depth == 0 and text.startswith(":=", i):
            return text[:i]
        i += 1
    return text


def split(text):
    """Declarations `(kind, key, text)` and guard blocks."""
    lines = text.split("\n")
    ns = []
    decls = []
    guards = []
    i = 0
    while i < len(lines):
        line = lines[i]
        m = re.match(r"^namespace\s+(\S+)", line)
        if m:
            ns.append(m.group(1))
            i += 1
            continue
        m = re.match(r"^end\s+(\S+)", line)
        if m and ns and ns[-1] == m.group(1):
            ns.pop()
            i += 1
            continue
        if re.match(r"^\s*#guard", line):
            j = i + 1
            while j < len(lines) and lines[j].strip() and not BOUNDARY.match(lines[j]):
                j += 1
            guards.append("\n".join(lines[i:j]).rstrip())
            i = j
            continue
        m = DECL.match(line)
        if m and m.group(3) and not line.startswith(" " * 4):
            kind = m.group(2)
            j = i + 1
            while j < len(lines) and not (lines[j] and BOUNDARY.match(lines[j]) and
                                          not lines[j].startswith(" ")):
                j += 1
            body = "\n".join(lines[i:j])
            key = ".".join(ns + [m.group(3)])
            decls.append((kind, key, strip_comments(body)))
            i = j
            continue
        i += 1
    return decls, guards


def recount(text):
    th = len([l for l in text.split("\n")
              if re.match(r"^\s*(private |protected )?theorem ", l)])
    gd = len([l for l in text.split("\n") if re.match(r"^\s*#guard", l)])
    return th, gd


def short(key):
    for p in ("Evidentc.Realization.Selection.", "Evidentc.Realization.", "Selection."):
        if key.startswith(p):
            return key[len(p):]
    return key


def main(argv):
    gitdir, b0, t = argv[1], argv[2], argv[3]
    ok = True
    tot_b0 = [0, 0]
    tot_t = [0, 0]
    for mod in MODULES:
        a, b = show(gitdir, b0, mod), show(gitdir, t, mod)
        ca, cb = recount(a), recount(b)
        tot_b0[0] += ca[0]; tot_b0[1] += ca[1]; tot_t[0] += cb[0]; tot_t[1] += cb[1]
        da, ga = split(a)
        db, gb = split(b)
        mb = {}
        for kind, key, body in db:
            mb.setdefault(key, []).append((kind, body))
        ma = {}
        for kind, key, body in da:
            ma.setdefault(key, []).append((kind, body))
        print("== %s: B0 theorems %d guards %d; T theorems %d guards %d" % (mod, ca[0], ca[1],
                                                                          cb[0], cb[1]))
        for key, entries in ma.items():
            for kind, body in entries:
                there = mb.get(key, [])
                if kind in ("theorem", "lemma"):
                    if not any(statement(bb) == statement(body) for k, bb in there):
                        ok = False
                        print("  CHANGED or MISSING theorem statement: %s" % key)
                else:
                    if not any(bb == body for k, bb in there):
                        allowed = short(key) in ALLOWED_CHANGES
                        ok = ok and allowed
                        print("  changed definition: %s (%s)" % (
                            key, "in the registered list" if allowed else "OUTSIDE the list"))
        for key, entries in mb.items():
            if key not in ma:
                for kind, _ in entries:
                    print("  added at T: %s %s" % (kind, key))
        gbset = [" ".join(g.split()) for g in gb]
        missing = [g for g in ga if " ".join(g.split()) not in gbset]
        for g in missing:
            ok = False
            print("  CHANGED or MISSING guard: %s" % g.split("\n")[0])
        print("  guards of B0 present at T with the same text: %d of %d" % (len(ga) - len(missing),
                                                                         len(ga)))
    print("total: B0 theorems %d guards %d; T theorems %d guards %d" % (tot_b0[0], tot_b0[1],
                                                                       tot_t[0], tot_t[1]))
    print("P1b statement diff: %s" % ("as predicted" if ok else "NOT as predicted"))
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv))
