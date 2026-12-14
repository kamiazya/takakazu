#!/usr/bin/env python3
"""Check the axiom reports that Lean prints for `#print axioms`.

Usage: check-axioms.py check [--allowed A,B,...] [--count N] [--native NAME]... [--exact] [FILE]
       check-axioms.py self-test

`check` reads the output of `lake env lean Axioms.lean` from FILE, or from standard input, for
example in a check.sh:

    axioms=$(lake env lean Axioms.lean)
    echo "$axioms"
    python3 -I ../../scripts/check-axioms.py check --count 12 <<<"$axioms"

A report is `'NAME' does not depend on any axioms` or `'NAME' depends on axioms: [A, B, ...]`.
Lean breaks a report that is longer than its line width after each comma, so a report may
take several lines; the continuation lines belong to the report that they follow. The whole
input must be reports: any other text (a warning, an error, a report cut short) is a failure,
not something to skip.

  --allowed A,B,...  The axioms a theorem may depend on. Default: Lean's three standard
                     axioms, propext,Classical.choice,Quot.sound.
  --count N          The number of reports expected: one for each `#print axioms` line.
                     A theorem reported twice is a failure, with or without --count.
  --native NAME      A theorem that may also depend on Lean.ofReduceBool, the axiom of native
                     evaluation (native_decide, bv_decide). NAME is the full name, exactly as
                     Lean prints it. May be given more than once. No other theorem may depend
                     on Lean.ofReduceBool unless --allowed has it.
  --exact            Every theorem must depend on exactly the allowed axioms, no fewer.

sorryAx is never accepted, whatever --allowed says.

Lean 4.19 reports a proof by native evaluation as depending on Lean.ofReduceBool. Later
versions (4.36) instead report an axiom that the tactic adds for that proof, named after the
theorem: NAME._native.TACTIC.ax_I or NAME._native.TACTIC.ax_I_J, as in
'M.t' depends on axioms: [propext, M.t._native.native_decide.ax_1_1]. Both forms are read as
Lean.ofReduceBool, for every option above, when the auxiliary axiom's prefix is the name of
the theorem reported or of a theorem that --native names: a theorem that uses a proof by
native evaluation depends on that proof's auxiliary axiom, named after the proof, and must
itself be named with --native to be accepted. An auxiliary axiom named after any other
theorem is an axiom like any other. Such a name could also be declared by hand with `axiom`; scripts/lint-experiments.py
reports the keyword `axiom` anywhere outside comments and strings in the Lean sources of the
experiments and shared packages, and the usual ways a program adds an axiom (axiomDecl,
axiomInfo, AxiomVal, mkAxiomVal). A metaprogram that parses a string, or builds the command
by the name of its syntax kind, is not found: it is read by the review of the change.

Prints one line for each report it accepted, then a summary, and exits with code 0. Otherwise
prints one line for each problem on standard error, which names the theorem and the axiom,
and exits with code 1. Exit code 2: wrong usage.

`self-test` runs the check on texts held in this file, among them output of Lean 4.19.0 with
reports of several lines, and fails unless each is accepted or rejected for the stated reason.
"""
import argparse
import re
import sys

STANDARD = ("propext", "Classical.choice", "Quot.sound")
NATIVE = "Lean.ofReduceBool"
SORRY = "sorryAx"
# The axiom that native_decide or bv_decide adds for one proof in Lean 4.36, after the name of
# the theorem (Lean.Meta.Native: mkAuxDeclName (`_native ++ tacticName ++ `ax)).
NATIVE_AUX = r"\._native\.[A-Za-z_][A-Za-z0-9_]*\.ax(?:_[0-9]+)+"


def as_native(name, axiom, native=()):
    """`axiom` as the check reads it in the report of `name`: Lean.ofReduceBool for an
    auxiliary axiom of native evaluation named after `name` or after a theorem in `native`,
    else unchanged."""
    if any(re.fullmatch(re.escape(owner) + NATIVE_AUX, axiom) for owner in (name, *native)):
        return NATIVE
    return axiom

# A report starts at the beginning of a line and may continue on the following lines.
REPORT = re.compile(r"'(?P<name>[^\n]+?)'\s+(?:does not depend on any axioms"
                    r"|depends on axioms:\s*\[(?P<axioms>[^\[\]]*)\])[ \t]*(?:\n|\Z)")
AXIOM = re.compile(r"[^\s,\[\]]+")


def parse(text):
    """The reports of `text` as pairs (theorem, list of axioms), and a problem for the first
    text that is not a report."""
    reports = []
    pos = 0
    while pos < len(text):
        if text[pos] == "\n":
            pos += 1
            continue
        m = REPORT.match(text, pos)
        axioms = []
        if m and m["axioms"] is not None:
            axioms = [a.strip() for a in m["axioms"].split(",")]
            if not all(AXIOM.fullmatch(a) for a in axioms):
                m = None
        if not m:
            line = text[pos:].split("\n", 1)[0]
            return reports, [f"line {text.count(chr(10), 0, pos) + 1} is not an axiom report "
                             f"(expected 'NAME' depends on axioms: [...]): {line[:200]}"]
        reports.append((m["name"], axioms))
        pos = m.end()
    return reports, []


def check(text, allowed=STANDARD, count=None, native=(), exact=False):
    """The lines for the accepted reports of `text`, and the problems found."""
    reports, problems = parse(text)
    complete = not problems
    accepted = []
    for name, printed in reports:
        axioms = list(dict.fromkeys(as_native(name, axiom, native) for axiom in printed))
        found = []
        for axiom in axioms:
            if axiom == SORRY:
                found.append(f"'{name}' depends on sorryAx: its proof is incomplete")
            elif axiom == NATIVE and axiom not in allowed and name not in native:
                found.append(f"'{name}' depends on {NATIVE}, and is not one of the theorems "
                             f"that may (--native): {', '.join(native) or 'none'}")
            elif axiom not in allowed and axiom != NATIVE:
                found.append(f"'{name}' depends on {axiom}, which is not an allowed axiom "
                             f"({', '.join(allowed)})")
        if exact and not found and set(axioms) != set(allowed):
            found.append(f"'{name}' depends on [{', '.join(axioms)}], expected exactly "
                         f"[{', '.join(allowed)}]")
        if found:
            problems += found
        else:
            accepted.append(f"accepted: '{name}': {', '.join(printed) or 'no axioms'}")
    # A theorem printed twice fills the count in the place of another theorem.
    names = [name for name, _ in reports]
    for name in dict.fromkeys(names):
        if names.count(name) > 1:
            problems.append(f"'{name}' is reported {names.count(name)} times: print the axioms "
                            "of each theorem once")
    # After text that is not a report the rest was not read, so there is no count to compare.
    if complete and count is not None and len(reports) != count:
        problems.append(f"expected axiom reports for {count} theorems, got {len(reports)}")
    return accepted, problems


# The output of `lean Wrap.lean` with Lean 4.19.0 (x86_64-unknown-linux-gnu, commit
# 6caaee842e94), unchanged. Wrap.lean declared, in the namespace Scratch.Wrapping, a theorem
# from Classical.em; one that also uses funext and sorry; one that uses native_decide; one
# proved by rfl; and one that uses an axiom declared in the file; then printed the axioms of
# each. Lean broke the three reports that are longer than 120 columns.
LEAN_OUTPUT = """\
Wrap.lean:5:8: warning: declaration uses 'sorry'
'Scratch.Wrapping.short_three' depends on axioms: [propext, Classical.choice, Quot.sound]
'Scratch.Wrapping.a_theorem_whose_name_is_long_enough_to_wrap_its_axiom_report' depends on axioms: [propext,
 sorryAx,
 Classical.choice,
 Quot.sound]
'Scratch.Wrapping.a_theorem_whose_name_is_long_enough_to_wrap_with_native_evaluation' depends on axioms: [propext,
 Classical.choice,
 Lean.ofReduceBool,
 Quot.sound]
'Scratch.Wrapping.no_axioms' does not depend on any axioms
'Scratch.Wrapping.a_theorem_whose_name_is_long_enough_and_uses_an_axiom_of_our_own' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Scratch.Wrapping.an_axiom_of_our_own_with_a_name_long_enough_to_force_wrapping]
"""
LEAN_REPORTS = LEAN_OUTPUT.split("\n", 1)[1]
LONG = "Scratch.Wrapping.a_theorem_whose_name_is_long_enough_to_wrap"

GOOD = """\
'M.one' depends on axioms: [propext, Classical.choice, Quot.sound]
'M.two' does not depend on any axioms
'M.a_theorem_with_a_name_long_enough_for_lean_to_break_its_report_after_each_comma' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'M.prime'' depends on axioms: [propext]
"""
WRAPPED_NATIVE = """\
'M.one' depends on axioms: [propext]
'M.bits_equal_by_bv_decide_with_a_name_long_enough_for_lean_to_break_the_report' depends on axioms: [propext,
 Classical.choice,
 Lean.ofReduceBool,
 Quot.sound]
"""
WRAPPED_NATIVE_NAME = "M.bits_equal_by_bv_decide_with_a_name_long_enough_for_lean_to_break_the_report"
# The form of Lean 4.36 (Lean.Meta.Native): an axiom of the proof, named after the theorem.
NEW_NATIVE = """\
'M.one' depends on axioms: [propext]
'M.t' depends on axioms: [propext, M.t._native.native_decide.ax_1_1]
"""

# Each case: a name, the text, the options of check, and either None (every report must be
# accepted) or the texts that must each occur in one problem; the number of problems must
# equal the number of texts.
CASES = [
    ("standard axioms, one report of several lines, a name ending with a quote",
     GOOD, {"count": 4}, None),
    ("no count given", GOOD, {}, None),
    ("empty output, no report expected", "", {"count": 0}, None),
    ("a theorem named with --native may depend on Lean.ofReduceBool",
     WRAPPED_NATIVE, {"count": 2, "native": (WRAPPED_NATIVE_NAME,)}, None),
    ("Lean.ofReduceBool among the allowed axioms",
     WRAPPED_NATIVE, {"allowed": STANDARD + (NATIVE,)}, None),
    ("exact match of two axioms",
     "'L.a' depends on axioms: [propext, Quot.sound]\n'L.b' depends on axioms: [Quot.sound,\n propext]\n",
     {"allowed": ("propext", "Quot.sound"), "exact": True, "count": 2}, None),
    ("Lean output: the warning before the reports is not a report",
     LEAN_OUTPUT, {}, ["line 1 is not an axiom report"]),
    ("Lean output: sorryAx, Lean.ofReduceBool and an axiom of the file, each in a report of several lines",
     LEAN_REPORTS, {"count": 5},
     [f"'{LONG}_its_axiom_report' depends on sorryAx",
      f"'{LONG}_with_native_evaluation' depends on Lean.ofReduceBool",
      "depends on Scratch.Wrapping.an_axiom_of_our_own_with_a_name_long_enough_to_force_wrapping, "
      "which is not an allowed axiom"]),
    ("Lean output: sorryAx is rejected even when it is listed as allowed",
     LEAN_REPORTS, {"allowed": STANDARD + (SORRY, NATIVE,
                    "Scratch.Wrapping.an_axiom_of_our_own_with_a_name_long_enough_to_force_wrapping")},
     [f"'{LONG}_its_axiom_report' depends on sorryAx"]),
    ("a report of several lines with an axiom outside the allowed set",
     GOOD.replace(" Classical.choice,\n", " Classical.choice,\n M.assumed,\n"), {"count": 4},
     ["long_enough_for_lean_to_break_its_report_after_each_comma' depends on M.assumed"]),
    ("a report of several lines with sorryAx",
     GOOD.replace(" Classical.choice,\n", " sorryAx,\n Classical.choice,\n"), {"count": 4},
     ["long_enough_for_lean_to_break_its_report_after_each_comma' depends on sorryAx"]),
    ("a report of one line with an axiom outside the allowed set",
     "'M.one' depends on axioms: [propext, M.assumed]\n", {},
     ["'M.one' depends on M.assumed"]),
    ("Lean.ofReduceBool in a theorem that --native does not name",
     WRAPPED_NATIVE, {"native": ("M.one",)},
     [f"'{WRAPPED_NATIVE_NAME}' depends on Lean.ofReduceBool"]),
    ("--native names a theorem by its full name, not by a prefix",
     WRAPPED_NATIVE, {"native": (WRAPPED_NATIVE_NAME[:-1],)},
     [f"'{WRAPPED_NATIVE_NAME}' depends on Lean.ofReduceBool"]),
    ("--native allows Lean.ofReduceBool only, not another axiom",
     WRAPPED_NATIVE.replace(" Quot.sound]", " M.assumed]"), {"native": (WRAPPED_NATIVE_NAME,)},
     [f"'{WRAPPED_NATIVE_NAME}' depends on M.assumed"]),
    ("Lean 4.36: an auxiliary axiom of native evaluation, in a theorem named with --native",
     NEW_NATIVE, {"count": 2, "native": ("M.t",)}, None),
    ("Lean 4.36: two auxiliary axioms of one theorem, and Lean.ofReduceBool, read as one",
     "'M.t' depends on axioms: [propext, M.t._native.native_decide.ax_1_1,\n"
     " M.t._native.native_decide.ax_2, Lean.ofReduceBool]\n",
     {"native": ("M.t",), "allowed": ("propext", "Lean.ofReduceBool"), "exact": True}, None),
    ("Lean 4.36: an auxiliary axiom, Lean.ofReduceBool among the allowed axioms",
     NEW_NATIVE, {"allowed": STANDARD + (NATIVE,)}, None),
    ("Lean 4.36: an auxiliary axiom in a theorem that --native does not name",
     NEW_NATIVE, {"native": ("M.one",)},
     ["'M.t' depends on Lean.ofReduceBool"]),
    ("Lean 4.36: an auxiliary axiom named after another theorem that --native names, "
     "in a theorem that --native names",
     "'M.u' depends on axioms: [propext, M.t._native.native_decide.ax_1_1]\n",
     {"native": ("M.t", "M.u")}, None),
    ("Lean 4.36: an auxiliary axiom named after another theorem that --native names, "
     "in a theorem that --native does not name",
     "'M.u' depends on axioms: [propext, M.t._native.native_decide.ax_1_1]\n",
     {"native": ("M.t",)},
     ["'M.u' depends on Lean.ofReduceBool"]),
    ("Lean 4.36: an auxiliary axiom named after a theorem that --native does not name",
     "'M.u' depends on axioms: [propext, M.t._native.native_decide.ax_1_1]\n",
     {"native": ("M.u",)},
     ["'M.u' depends on M.t._native.native_decide.ax_1_1, which is not an allowed axiom"]),
    ("Lean 4.36: a name that only starts like an auxiliary axiom",
     "'M.t' depends on axioms: [propext, M.t._native.native_decide.ax_1_1.extra]\n",
     {"native": ("M.t",)},
     ["'M.t' depends on M.t._native.native_decide.ax_1_1.extra, which is not an allowed axiom"]),
    ("Lean 4.36: an auxiliary axiom without its index",
     "'M.t' depends on axioms: [propext, M.t._native.native_decide.ax]\n",
     {"native": ("M.t",)},
     ["'M.t' depends on M.t._native.native_decide.ax, which is not an allowed axiom"]),
    ("Lean 4.36: sorryAx is rejected beside an auxiliary axiom",
     "'M.t' depends on axioms: [sorryAx, M.t._native.native_decide.ax_1_1]\n",
     {"native": ("M.t",)},
     ["'M.t' depends on sorryAx"]),
    ("a theorem reported twice, so that the count is met without another theorem",
     GOOD.replace("'M.two' does not depend on any axioms", "'M.one' depends on axioms: [propext]"),
     {"count": 4}, ["'M.one' is reported 2 times"]),
    ("fewer reports than expected", GOOD, {"count": 5},
     ["expected axiom reports for 5 theorems, got 4"]),
    ("more reports than expected", GOOD, {"count": 3},
     ["expected axiom reports for 3 theorems, got 4"]),
    ("empty output, reports expected", "", {"count": 1},
     ["expected axiom reports for 1 theorems, got 0"]),
    ("an error of Lean among the reports",
     GOOD + "Axioms.lean:9:14: error: unknown constant 'M.three'\n", {"count": 4},
     ["line 7 is not an axiom report"]),
    ("a report cut short inside its list",
     "'M.one' depends on axioms: [propext,\n Classical.choice,\n", {},
     ["line 1 is not an axiom report"]),
    ("text after the end of a report",
     "'M.one' depends on axioms: [propext] and more\n", {},
     ["line 1 is not an axiom report"]),
    ("a list with an empty member",
     "'M.one' depends on axioms: [propext, , Quot.sound]\n", {},
     ["line 1 is not an axiom report"]),
    ("an empty list", "'M.one' depends on axioms: []\n", {},
     ["line 1 is not an axiom report"]),
    ("exact match: a theorem with fewer axioms",
     "'L.a' depends on axioms: [propext, Quot.sound]\n'L.b' depends on axioms: [propext]\n",
     {"allowed": ("propext", "Quot.sound"), "exact": True},
     ["'L.b' depends on [propext], expected exactly [propext, Quot.sound]"]),
    ("exact match: a theorem with no axioms",
     "'L.a' does not depend on any axioms\n",
     {"allowed": ("propext", "Quot.sound"), "exact": True},
     ["'L.a' depends on [], expected exactly"]),
]


def self_test():
    failed = 0
    for name, text, options, expected in CASES:
        accepted, problems = check(text, **options)
        if expected is None:
            ok = not problems and len(accepted) == len(parse(text)[0])
        else:
            ok = len(problems) == len(expected) and all(
                sum(e in p for p in problems) == 1 for e in expected)
        if not ok:
            failed += 1
            print(f"self-test: {name}: expected {expected or 'no problem'}, got {problems}",
                  file=sys.stderr)
    # The command line: the exit codes and where the lines go.
    for argv, text, code in (
            (["check", "--count", "4"], GOOD, 0),
            (["check", "--count", "5"], GOOD, 1),
            (["check", "--native", WRAPPED_NATIVE_NAME], WRAPPED_NATIVE, 0),
            (["check"], WRAPPED_NATIVE, 1)):
        got = run(argv, text, out=None, err=None)
        if got != code:
            failed += 1
            print(f"self-test: {argv}: expected exit code {code}, got {got}", file=sys.stderr)
    if failed:
        return 1
    print(f"check-axioms.py self-test passed ({len(CASES)} cases)")
    return 0


def run(argv, text=None, out=sys.stdout, err=sys.stderr):
    parser = argparse.ArgumentParser(prog="check-axioms.py", allow_abbrev=False)
    sub = parser.add_subparsers(dest="command", required=True)
    sub.add_parser("self-test")
    p = sub.add_parser("check", allow_abbrev=False)
    p.add_argument("--allowed", default=",".join(STANDARD))
    p.add_argument("--count", type=int)
    p.add_argument("--native", action="append", default=[])
    p.add_argument("--exact", action="store_true")
    p.add_argument("file", nargs="?")
    args = parser.parse_args(argv)
    if args.command == "self-test":
        return self_test()
    allowed = tuple(a for a in args.allowed.split(",") if a)
    if text is None:
        if args.file:
            with open(args.file, encoding="utf-8") as f:
                text = f.read()
        else:
            text = sys.stdin.read()
    accepted, problems = check(text, allowed, args.count, tuple(args.native), args.exact)
    if out is not None:
        for line in accepted:
            print(line, file=out)
    if problems:
        if out is not None:
            out.flush()
        if err is not None:
            for problem in problems:
                print(f"check-axioms: {problem}", file=err)
        return 1
    if out is not None:
        print(f"check-axioms: {len(accepted)} reports accepted; allowed axioms: "
              f"{', '.join(allowed) or 'none'}"
              + (f"; {NATIVE} also in: {', '.join(args.native)}" if args.native else ""), file=out)
    return 0


if __name__ == "__main__":
    sys.exit(run(sys.argv[1:]))
