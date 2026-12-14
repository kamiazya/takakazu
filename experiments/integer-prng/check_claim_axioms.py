#!/usr/bin/env python3
"""Check the proven claims of a manifest against the axioms of their theorems.

Axiom reports. The output of `lake env lean Axioms.lean` has one report per `#print axioms`:

    'NAME' depends on axioms: [AXIOM, AXIOM, ...]
    'NAME' does not depend on any axioms

Lean breaks a long report over several lines, each further line starting with white space.
Such lines are joined to the line before them, with one space, before anything is read.
After that, every line that is not empty must be a report, and no theorem may be reported
twice; otherwise the output is rejected.

Evidence of a proven claim. The evidence must be a list of theorems, each with an optional
note in parentheses, and nothing else:

    evidence  := item (", " item)*
    item      := name (" (" note ")")?
    name      := component ("." component)+
    component := a Lean identifier: a letter or `_`, then letters, digits, `_`, `'`, `!`,
                 `?` and subscripts (U+2080 to U+209C); letters are those of Unicode
    note      := text without `(` and `)`, read as parts separated by "; "

A name has at least two components, so a theorem is written with its namespace. A note
states that its theorem depends on the axiom `Lean.ofReduceBool` (trust in the Lean
compiler) by a part that is exactly `trusts the Lean.ofReduceBool axiom`. A part that
mentions `Lean.ofReduceBool` in any other wording is rejected, so that a sentence such as
"does not use Lean.ofReduceBool" is never read as a statement in either direction.

For every claim of status `proven`: the evidence must follow this grammar, every theorem in
it must have an axiom report, and the note of a theorem must state the axiom exactly when the
theorem depends on it. A claim whose evidence does not follow the grammar gets that one
failure and is not checked further.

Usage: check_claim_axioms.py join AXIOMS_OUTPUT
         print the reports of AXIOMS_OUTPUT (`-` for standard input), one per line, joined
         as above; exit code 1 when a line is not a report or a theorem is reported twice
       check_claim_axioms.py check AXIOMS_OUTPUT MANIFEST_JSON
         exit code 0 when every proven claim passes, 1 otherwise (also when the axiom output
         is rejected or the manifest has no proven claim)
"""
import json
import re
import sys

REPORT = re.compile(r"'([^']+)' (?:depends on axioms: \[(.*)\]|does not depend on any axioms)")
COMPONENT = r"[^\W\d][\w'!?₀-ₜ]*"
ITEM = re.compile(rf"({COMPONENT}(?:\.{COMPONENT})+)(?: \(([^()]*)\))?")
TRUSTED = "Lean.ofReduceBool"
DISCLOSURE = f"trusts the {TRUSTED} axiom"
# The axiom that native_decide or bv_decide adds for one proof in Lean 4.36, after the name of
# the theorem; read as Lean.ofReduceBool, as scripts/check-axioms.py reads it.
NATIVE_AUX = r"\._native\.[A-Za-z_][A-Za-z0-9_]*\.ax(?:_[0-9]+)+"


class Rejected(Exception):
    pass


def join_reports(text):
    """The lines of `text`, each continuation line joined to the line before it."""
    lines = []
    for line in text.splitlines():
        if not line.strip():
            continue
        if line[0].isspace():
            if not lines:
                raise Rejected(f"continuation line before any report: {line!r}")
            lines[-1] += " " + line.strip()
        else:
            lines.append(line.rstrip())
    return lines


def read_reports(lines):
    """Theorem name to the list of its axioms."""
    axioms = {}
    for line in lines:
        m = REPORT.fullmatch(line)
        if not m:
            raise Rejected(f"not an axiom report: {line!r}")
        if m.group(1) in axioms:
            raise Rejected(f"reported twice: {m.group(1)}")
        name = m.group(1)
        axioms[name] = [TRUSTED if re.fullmatch(re.escape(name) + NATIVE_AUX, a) else a
                        for a in (x.strip() for x in (m.group(2) or "").split(",")) if a]
    return axioms


def parse_evidence(evidence):
    """The list of (theorem, states the trusted axiom) of an evidence text."""
    items = []
    pos = 0
    while True:
        m = ITEM.match(evidence, pos)
        if not m:
            raise Rejected(f"expected a theorem name with its namespace at column {pos + 1}")
        parts = m.group(2).split("; ") if m.group(2) is not None else []
        for part in parts:
            if TRUSTED in part and part != DISCLOSURE:
                raise Rejected(f"the note of {m.group(1)} mentions {TRUSTED} other than by "
                               f"the part '{DISCLOSURE}': '{part}'")
        items.append((m.group(1), DISCLOSURE in parts))
        pos = m.end()
        if pos == len(evidence):
            return items
        if not evidence.startswith(", ", pos):
            raise Rejected(f"expected ', ' or the end at column {pos + 1}")
        pos += 2


def check(axioms, claims):
    failures = []
    for c in claims:
        try:
            items = parse_evidence(c["evidence"])
        except Rejected as e:
            failures.append(f"{c['claim']}: the evidence does not follow the grammar: {e}")
            continue
        for theorem, stated in items:
            if theorem not in axioms:
                failures.append(f"{c['claim']}: no axiom report for {theorem} (add it to Axioms.lean)")
            elif TRUSTED in axioms[theorem] and not stated:
                failures.append(f"{c['claim']}: {theorem} depends on {TRUSTED}, which its note does not state")
            elif TRUSTED not in axioms[theorem] and stated:
                failures.append(f"{c['claim']}: the note of {theorem} states {TRUSTED}, on which it does not depend")
    return failures


def main(argv):
    if len(argv) == 3 and argv[1] == "join":
        text = sys.stdin.read() if argv[2] == "-" else open(argv[2], encoding="utf-8").read()
        lines = join_reports(text)
        read_reports(lines)
        for line in lines:
            print(line)
        return 0
    if len(argv) == 4 and argv[1] == "check":
        with open(argv[2], encoding="utf-8") as f:
            axioms = read_reports(join_reports(f.read()))
        with open(argv[3], encoding="utf-8") as f:
            claims = [c for c in json.load(f)["claims"] if c["status"] == "proven"]
        failures = check(axioms, claims)
        for msg in failures:
            print(f"FAIL: {msg}")
        print(f"proven claims checked against their axioms: {len(claims)}, failures: {len(failures)}")
        return 1 if failures or not claims else 0
    print(__doc__, file=sys.stderr)
    return 2


if __name__ == "__main__":
    try:
        sys.exit(main(sys.argv))
    except Rejected as e:
        print(f"FAIL: axiom output rejected: {e}", file=sys.stderr)
        sys.exit(1)
