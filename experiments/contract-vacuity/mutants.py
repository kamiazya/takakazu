#!/usr/bin/env python3
"""Negative controls of the proofs: mutate the experiment and check that Lean rejects it.

Usage: mutants.py OUT_DIR

A mutant is one Lean file: the built modules of the experiment that it does not change,
imported, then the text of the modules that it changes or whose theorems it is meant to
break, each with its replacements (each must apply exactly once). For one mutant the
contract vocabulary of evident-std is inlined and changed too.

A mutant passes the control when Lean rejects its file and every error lies inside one
of the declarations that the mutant is meant to break, with at least one error in each:
a theorem that holds of the experiment must fail of the mutant, and for that reason. The
same file without the replacements must compile, so that an error of a mutant is the
mutation's and not the harness's.

Run from the experiment directory after `lake build`. Exits with code 1 on the first
mutant that Lean accepts or rejects elsewhere.
"""

import re
import subprocess
import sys
from pathlib import Path

CONTRACT = Path("../../std/Evident/Verification/Contract.lean")
TRIVIAL_PREDICATE = [
    ("  | nonzero\n", "  | nonzero\n  /-- Every state. -/\n  | any\n"),
    ("  | .nonzero, x => x ≠ 0\n", "  | .nonzero, x => x ≠ 0\n  | .any, _ => True\n"),
    ("def StatePred.all : List StatePred := [.nonzero]",
     "def StatePred.all : List StatePred := [.nonzero, .any]"),
]

# name: (imports, [(source, [(old, new)])], declarations that must fail).
# A source is a module of the experiment, or "contract" for evident-std's vocabulary.
MUTANTS = {
    # The strict policy ignores certificates: its characterization, the rejection of vacuous
    # and of unreviewed specifications, and the controls fail.
    "strict-ignores-certificates": (
        ["Evident.Assurance", "Evident.Verification.Assurance", "ContractVacuity.Spec", "ContractVacuity.Vocabulary",
         "ContractVacuity.Controls"],
        [("Policy", [("(if ks.any (r.meets ·.record) then [] else [.noCertificate r])", "[]")]),
         ("Profiles", [])],
        ["theorem vacuityFailures_eq_nil_iff ", "theorem strict_rejects_vacuous ",
         "theorem strict_adequacy_proven ", "theorem controls_strict ",
         "theorem controls_strict_reviewed "],
    ),
    # A review counts as proof of adequacy.
    "review-is-proof": (
        ["Evident.Assurance", "Evident.Verification.Assurance"],
        [("Spec", [("| .reviewed _ _ => .assumed", "| .reviewed _ _ => .proven")])],
        ["theorem Review.status_ne_proven "],
    ),
    # The strict policy no longer reports an empty profile that is not marked intended.
    "empty-profile-not-reported": (
        ["Evident.Assurance", "Evident.Verification.Assurance", "ContractVacuity.Spec", "ContractVacuity.Vocabulary",
         "ContractVacuity.Controls"],
        [("Policy", [("(if p.requirements.isEmpty && !p.allowEmpty then [.emptyProfile] else [])",
                      "[]")]),
         ("Profiles", [])],
        ["theorem strictFailures_eq_nil_iff ", "theorem empty_strict "],
    ),
    # The strict policy no longer reports a non-vacuity requirement on a claim that the
    # profile does not require.
    "not-required-not-reported": (
        ["Evident.Assurance", "Evident.Verification.Assurance", "ContractVacuity.Spec", "ContractVacuity.Vocabulary",
         "ContractVacuity.Controls"],
        [("Policy", [("(if p.requires r.claim then [] else [.notRequired r])", "[]")]),
         ("Profiles", [])],
        ["theorem vacuityFailures_eq_nil_iff ", "theorem controls_not_required "],
    ),
    # A sample may be empty: tested coverage no longer implies an accepted input.
    "empty-sample": (
        ["Evident.Assurance", "Evident.Verification.Assurance"],
        [("Spec", [("  | sampled (xs : List α) (ne : xs ≠ []) (h : ∀ x ∈ xs, D x ∧ s.pre x)",
                    "  | sampled (xs : List α) (h : ∀ x ∈ xs, D x ∧ s.pre x)"),
                   ("| .sampled _ _ _ => .tested", "| .sampled _ _ => .tested")])],
        ["theorem Coverage.exists_of_tested "],
    ),
    # A review may be anonymous.
    "anonymous-review": (
        ["Evident.Assurance", "Evident.Verification.Assurance"],
        [("Spec", [("  | reviewed (by_ : String) (named : by_ ≠ \"\")", "  | reviewed (by_ : String)"),
                   ("| .reviewed _ _ => .assumed", "| .reviewed _ => .assumed")])],
        ["theorem Review.named_of_assumed "],
    ),
    # A sampled coverage counts as proven coverage.
    "sample-is-proof": (
        ["Evident.Assurance", "Evident.Verification.Assurance"],
        [("Spec", [("| .sampled _ _ _ => .tested", "| .sampled _ _ _ => .proven")])],
        ["theorem Coverage.covers_of_status "],
    ),
    # The unsatisfiable precondition made satisfiable (x > 2^32 - 2 holds of 2^32 - 1).
    "unsat-control-satisfiable": (
        ["ContractVacuity.Vocabulary"],
        [("Controls", [("def unsatPre : Spec W W := ⟨fun x => x.toNat > 2 ^ 32 - 1,",
                        "def unsatPre : Spec W W := ⟨fun x => x.toNat > 2 ^ 32 - 2,")])],
        ["theorem unsatPre_vacuous ", "theorem unsatPre_post_false ",
         "theorem unsatPre_no_tested_coverage "],
    ),
    # The trivial postcondition over BitVec 6 made non-trivial: the kernel's enumeration
    # finds the output 0, so the decision of vacuity fails.
    "finite-post-not-trivial": (
        ["ContractVacuity.Spec"],
        [("Finite", [("fun _ y => y ≠ 0 ∨ y = 0⟩", "fun _ y => y ≠ 0 ∨ y = 1⟩"),
                       ("inferInstanceAs (Decidable (y ≠ 0 ∨ y = 0))",
                        "inferInstanceAs (Decidable (y ≠ 0 ∨ y = 1))")])],
        ["theorem smallTrivial_vacuous "],
    ),
    # A predicate that every state satisfies, added to evident-std's vocabulary, with a
    # candidate state for each of its two inputs: a contract with `ensures := .any` is
    # vacuous, and the proof that every predicate has a state outside it fails. The
    # vocabulary then has four contracts, not one.
    "vocabulary-trivial-predicate": (
        ["Evident.Assurance", "Evident.Verification.Assurance", "ContractVacuity.Spec"],
        [("contract", TRIVIAL_PREDICATE),
         ("Vocabulary", [("  | .nonzero => 1\n", "  | .nonzero => 1\n  | .any => 0\n"),
                         ("  | .nonzero => 0\n", "  | .nonzero => 0\n  | .any => 0\n")])],
        ["theorem StatePred.not_holds_no ", "theorem Contract.all_eq "],
    ),
}

DECL = re.compile(r"(theorem|def|instance|/--|/-!|end |abbrev|structure|inductive|class)")


def source(imports, parts, mutate):
    """The lines of the Lean file, with or without the replacements."""
    lines = [f"import {i}" for i in imports]
    for name, replacements in parts:
        path = CONTRACT if name == "contract" else Path(f"ContractVacuity/{name}.lean")
        text = path.read_text(encoding="utf-8")
        text = re.sub(r"^import .*\n", "", text, flags=re.M)
        if mutate:
            for old, new in replacements:
                if text.count(old) != 1:
                    sys.exit(f"the replacement does not apply once in {name}: {old!r}")
                text = text.replace(old, new)
        lines += text.splitlines()
    return lines


def ranges(lines, decls):
    """The 1-based line range [start, end) of each declaration."""
    found = {}
    for decl in decls:
        starts = [i for i, line in enumerate(lines) if line.startswith(decl)]
        if len(starts) != 1:
            sys.exit(f"declaration not found once: {decl!r}")
        start = starts[0]
        # Lean reports some errors at the declaration's doc comment, so the range starts there.
        if start > 0 and lines[start - 1].rstrip().endswith("-/"):
            doc = start - 1
            while doc > 0 and not lines[doc].startswith("/--"):
                doc -= 1
            if lines[doc].startswith("/--"):
                start = doc
        end = starts[0] + 1
        while end < len(lines) and not DECL.match(lines[end]):
            end += 1
        found[decl.split()[1]] = (start + 1, end + 1)
    return found


def run(path):
    result = subprocess.run(["lake", "env", "lean", str(path)], capture_output=True, text=True)
    return result.returncode, result.stdout + result.stderr


def main(argv):
    if len(argv) != 2:
        sys.exit("usage: mutants.py OUT_DIR")
    out = Path(argv[1])
    out.mkdir(parents=True, exist_ok=True)
    for name, (imports, parts, decls) in MUTANTS.items():
        base = out / f"{name}.unmutated.lean"
        base.write_text("\n".join(source(imports, parts, False)) + "\n", encoding="utf-8")
        code, log = run(base)
        if code != 0:
            print(log)
            sys.exit(f"{name}: the file without the replacements does not compile")
        lines = source(imports, parts, True)
        path = out / f"{name}.lean"
        path.write_text("\n".join(lines) + "\n", encoding="utf-8")
        where = ranges(lines, decls)
        code, log = run(path)
        errors = [int(m.group(1)) for m in re.finditer(r"\.lean:(\d+):\d+: error", log)]
        if code == 0 or not errors:
            print(log)
            sys.exit(f"{name}: Lean accepted the mutant")
        outside = [e for e in errors if not any(a <= e < b for a, b in where.values())]
        if outside:
            print(log)
            sys.exit(f"{name}: errors outside {', '.join(where)}: lines {outside}")
        missing = [d for d, (a, b) in where.items() if not any(a <= e < b for e in errors)]
        if missing:
            print(log)
            sys.exit(f"{name}: no error in {', '.join(missing)}")
        print(f"{name}: rejected, {len(errors)} error(s), in {', '.join(where)}")
    print(f"all {len(MUTANTS)} mutants rejected")


if __name__ == "__main__":
    main(sys.argv)
