#!/usr/bin/env python3
"""Apply one mutation of the result in a scratch worktree (PREREGISTRATION.md, Controls, M1-M8).

Usage: python3 -I tools/mutate.py M<n> WORKTREE

Replaces exactly one occurrence of the registered text in the product file of WORKTREE (a
scratch worktree at the mutation's commit; never a result branch). Exits 1, changing nothing,
when the text does not occur exactly once. Prints the commit the mutation belongs to, the file,
and the predictions that must fail.
"""
import sys
from pathlib import Path

PROFILE = ("def Candidate.profile (p : Assurance.Profile) (c : Candidate) : Assurance.Profile :=\n"
           "  c.own ++ p.map (retarget c.subject)\n")

MUTATIONS = {
    "M1": ("C2", "Evidentc/Realization/Offer.lean",
           "values := o.values, claims, own := [o.ownRequirement req b code] }",
           "values := o.values, claims, own := [] }",
           "P13(a), P16, P18-O"),
    "M2": ("C2", "Evidentc/Realization/Offer.lean",
           "some { name := o.chosen.name, subject := subject o.chosen.site code.print,",
           "some { name := o.chosen.name, subject := subject o.chosen.site o.chosen.name,",
           "P11, P13"),
    "M3": ("C6a", "Evidentc/Realization/Feasible.lean",
           "    if available.contains o.chosen.site then\n",
           "    if true then\n",
           "P19, P20(b), P22 (GPU only, unavailable site)"),
    "M4": ("C6a", "Evidentc/Realization/Feasible.lean",
           "some { c with own := c.own ++ req.further.map (·.requirement) }",
           "some { c with own := c.own }",
           "P19, P21(c), P22 (further)"),
    "M5": ("C6a", "Evidentc/Realization/Feasible.lean",
           "  | .tieBroken n names =>\n"
           "    match Offer.findFeasible req b claims available name offers n with\n",
           "  | .tieBroken n names =>\n"
           "    match offers.find? (fun o => (o.feasibleCandidate req b claims available name).any\n"
           "        fun c => names.contains c.name) with\n",
           "P19, P21(a)"),
    "M6": ("E′", "Evidentc/Realization/Select.lean", PROFILE,
           PROFILE.replace("  c.own ++ p.map (retarget c.subject)",
                           "  p.map (retarget c.subject)"),
           "P3, P4, P8, P13"),
    "M7": ("E′", "Evidentc/Realization/Select.lean", PROFILE,
           PROFILE.replace("  c.own ++ p.map (retarget c.subject)",
                           "  p.map (retarget c.subject) ++ c.own"),
           "P4"),
    "M8": ("E′", "Evidentc/Realization/Select.lean", PROFILE,
           PROFILE.replace("  c.own ++ p.map (retarget c.subject)",
                           "  c.own.map (retarget c.subject) ++ p.map (retarget c.subject)"),
           "P3(c)"),
    "K1": ("E′", "Evidentc/Realization/Select.lean", PROFILE,
           PROFILE.replace("  c.own ++ p.map (retarget c.subject)",
                           "  c.own.reverse ++ p.map (retarget c.subject)"),
           "descriptive: T4a"),
    "K2": ("E′", "Evidentc/Realization/Select.lean", PROFILE,
           PROFILE.replace("  c.own ++ p.map (retarget c.subject)",
                           "  (c.own.filter (·.subject.isSome)) ++ p.map (retarget c.subject)"),
           "descriptive: T3x, T8, T4a"),
    "K3": ("E′", "Evidentc/Realization/Select.lean", PROFILE,
           PROFILE.replace("  c.own ++ p.map (retarget c.subject)",
                           "  c.own ++ c.own ++ p.map (retarget c.subject)"),
           "descriptive: none of the five (boundary)"),
}


def main(argv):
    if len(argv) != 2 or argv[0] not in MUTATIONS:
        print(__doc__, file=sys.stderr)
        return 2
    commit, file, old, new, must = MUTATIONS[argv[0]]
    path = Path(argv[1]) / file
    text = path.read_text()
    if text.count(old) != 1:
        print(f"mutate: {argv[0]}: the text occurs {text.count(old)} times in {file}", file=sys.stderr)
        return 1
    path.write_text(text.replace(old, new, 1))
    print(f"{argv[0]}: commit {commit}, file {file}; must fail: {must}")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
