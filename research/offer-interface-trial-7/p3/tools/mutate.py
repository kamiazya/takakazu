#!/usr/bin/env python3
"""Apply one mutation of trial 7 in a scratch worktree of F (PREREGISTRATION.md, sections 5.1
and 5.2). A trial copy of trial 4's `tools/mutate.py`, with trial 7's table.

Usage: python3 -I tools/mutate.py <id> WORKTREE
       python3 -I tools/mutate.py --list

Replaces exactly one occurrence of the registered text in the file of WORKTREE (a scratch
worktree of F, never committed). Exits 1, changing nothing, when the text does not occur
exactly once. For a row marked `lines`, the occurrence must also begin at the start of a line
and end at the end of a line (section 5.1: "counted as their three lines with their two-space
indentation"; section 5.4.1: "as whole lines"); otherwise it exits 1, changing nothing. Prints
the file and the theorems the row names.

Kinds: `library` rows are the 15 library mutants of section 9 ("15 library mutants (A1 to A12,
O6, O7, O8′)"); `output` rows (H1, H2, H3) are held-out mutants of section 5.2, whose texts are
fixed in P3 for their wrapper copies (H2's choice and its reason: p3/CHOICES.md).
"""
import sys
from pathlib import Path

RANGE = "Evidentc/Realization/Range.lean"
OFFER = "Evidentc/Realization/Offer.lean"
SELECT = "Evidentc/Realization/Select.lean"
FEASIBLE = "Evidentc/Realization/Feasible.lean"

LINK_BLOCK = ("  claim := codeLinkClaim\n"
              "  required := req.evidence.toStatus\n"
              "  subject := some (subject o.site code.print)")
ENTRY_BLOCK = ("  claim := e.1.claim\n"
               "  required := req.evidence.toStatus\n"
               "  subject := some (subject o.site code.print)")
PROFILE_LINE = ("  o.asks e input.request input.range.bounds code ++ "
                "input.request.further.map (·.requirement)")
DECIDE_BODY = ("  if ha : c.accuracy.implies need.accuracy = true then\n"
               "    if hs : need.sites s = true then\n"
               "      match cv with\n"
               "      | .covered h => .fits ⟨h, ha, hs⟩\n"
               "      | .notCovered h => .unfit .domain fun f => h f.covers\n"
               "      | .unknown => .unknown .domain\n"
               "    else .unfit .site fun f => hs f.site\n"
               "  else .unfit .accuracy fun f => ha f.accuracy")
# id -> (kind, file, lines, target, replacement, theorems named)
MUTATIONS = {
    "A1": ("library", RANGE, False,
           "| .unknown => .unknown .domain",
           "| .unknown => .unknown .accuracy",
           "decideFit_unknown"),
    "A2": ("library", RANGE, False,
           "| .covered h => .fits ⟨h, ha, hs⟩",
           "| .covered h => .unknown .domain",
           "decideFit_fits_iff"),
    "A3": ("library", RANGE, False,
           "then .covered (f.covers d h)",
           "then .unknown",
           "coverCheck_covered"),
    "A4": ("library", OFFER, False,
           "| .fits h, some ⟨pf⟩ => some (o.planOf e h pf)",
           "| .fits h, some ⟨pf⟩ => none",
           "Offer.plan?_some_iff"),
    "A5": ("library", OFFER, False,
           "[o.linkRequirement req b code, o.entryRequirement e req b code]",
           "[o.entryRequirement e req b code]",
           "Offer.asks_link, Offer.asks_eq"),
    "A6": ("library", OFFER, True, LINK_BLOCK,
           LINK_BLOCK.replace("  subject := some (subject o.site code.print)",
                              "  subject := some (subject .rust code.print)"),
           "Offer.asks_link"),
    "A7": ("library", OFFER, True, LINK_BLOCK,
           LINK_BLOCK.replace("  required := req.evidence.toStatus",
                              "  required := .proven"),
           "Offer.asks_link"),
    "A8": ("library", OFFER, False,
           "| .exact => 0",
           "| .exact => 1",
           "Offer.values_entry"),
    "A9": ("library", OFFER, False,
           "| .wgsl => 1",
           "| .wgsl => 0",
           "siteCode_injective"),
    "A10": ("library", OFFER, False,
            "siteCode c.site :: Encoding.model c.impl.model",
            "Encoding.model c.impl.model",
            "CandidateId.encode_injective"),
    "A11": ("library", SELECT, False,
            "some (l.foldl (fun x y => if o.le x y then x else y) a)",
            "some (l.foldl (fun x y => if o.le x y then y else x) a)",
            "KeyOrder.least_eq_some_iff"),
    "A12": ("library", SELECT, False,
            "if (cs.map (·.key)).Nodup then selectSorted o q (sortByKey o cs)",
            "if true then selectSorted o q (sortByKey o cs)",
            "selectWith_duplicateKeys_iff"),
    "O6": ("library", FEASIBLE, True, PROFILE_LINE,
           "  input.request.further.map (·.requirement)",
           "Offer.selectFeasible_ok, FeasibleOffer.check_of_valid"),
    "O7": ("library", FEASIBLE, True, PROFILE_LINE,
           "  input.request.further.map (·.requirement) ++ "
           "o.asks e input.request input.range.bounds code",
           "Offer.generate_own_support"),
    "O8′": ("library", OFFER, True, ENTRY_BLOCK,
            ENTRY_BLOCK.replace("  subject := some (subject o.site code.print)",
                                "  subject := some (subject .rust code.print)"),
            "Offer.selectFeasible_ok, Offer.generate_own_support"),
    "H1": ("output", RANGE, True, DECIDE_BODY,
           "  if hs : need.sites s = true then\n"
           "    if ha : c.accuracy.implies need.accuracy = true then\n"
           "      match cv with\n"
           "      | .covered h => .fits ⟨h, ha, hs⟩\n"
           "      | .notCovered h => .unfit .domain fun f => h f.covers\n"
           "      | .unknown => .unknown .domain\n"
           "    else .unfit .accuracy fun f => ha f.accuracy\n"
           "  else .unfit .site fun f => hs f.site",
           "none (held out, section 5.2)"),
    "H2": ("output", OFFER, False,
           "CandidateId := ⟨o.implId, o.site⟩",
           "CandidateId :=\n"
           "  ⟨o.implId, if o.label = \"copy\" then (match o.site with | .rust => .wgsl | .wgsl => .rust)\n"
           "    else o.site⟩",
           "none (held out, section 5.2)"),
    "H3": ("output", OFFER, True, ENTRY_BLOCK,
           ENTRY_BLOCK.replace("  claim := e.1.claim", "  claim := codeLinkClaim"),
           "none (held out, section 5.2)"),
}


def whole_lines(text, i, n):
    return (i == 0 or text[i - 1] == "\n") and (i + n == len(text) or text[i + n] == "\n")


def main(argv):
    if argv == ["--list"]:
        for k, (kind, file, lines, _, _, names) in MUTATIONS.items():
            print(f"{k}\t{kind}\t{file}\t{'lines' if lines else 'text'}\t{names}")
        return 0
    if len(argv) != 2 or argv[0] not in MUTATIONS:
        print(__doc__, file=sys.stderr)
        return 2
    kind, file, lines, old, new, names = MUTATIONS[argv[0]]
    path = Path(argv[1]) / file
    text = path.read_text(encoding="utf-8")
    n = text.count(old)
    if n != 1:
        print(f"mutate: {argv[0]}: the text occurs {n} times in {file}", file=sys.stderr)
        return 1
    i = text.index(old)
    if lines and not whole_lines(text, i, len(old)):
        print(f"mutate: {argv[0]}: the text does not occur as whole lines in {file}", file=sys.stderr)
        return 1
    path.write_text(text[:i] + new + text[i + len(old):], encoding="utf-8")
    print(f"{argv[0]}: {kind}, file {file}; named: {names}")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
