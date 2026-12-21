#!/usr/bin/env python3
"""Apply the registered mutations M1 to M14 (PREREGISTRATION.md, section 6) to Copy/Path.lean.

Each mutation is one textual patch: a list of hunks `(old, new)`, each `old` occurring exactly
once in the zero copy. The script writes `Mutants/M<k>.lean` and prints, for each mutant, its
description, every hunk, the SHA-256 of the result and its status:

  applied      every hunk matched once and the result differs from the zero copy;
  not applied  a hunk did not match exactly once (no file is written);
  invalid      the result hashes the same as the zero copy.

Run from the package directory: `python3 -I tools/mutate.py`.
"""

import hashlib
import os
import sys

ZERO = "Copy/Path.lean"
C = "AssurancePolicyTrial.Copy."

RANGE_HALF = ("(fun (r : Assurance.Requirement) => { r with domain := Option.map (fun d =>\n"
              "          (⟨List.map (fun vi => (Prod.fst vi, (⟨0, 32767⟩ : Assurance.Interval)))\n"
              "            (Assurance.Domain.constraints d)⟩ : Assurance.Domain))\n"
              "          (Assurance.Requirement.domain r) })")

ASKED = "    let asked := " + C + "Plan.policyRequirements pol p l b code\n"
SELECT_HEAD = ("    Except Selection.Decision (Evidentc.Realization.Offer.PolicySelected m need conv) :=\n"
               "  Except.map")
CHECK_HEAD = "    (name : String) : Except (List Refusal) Generated :=\n"
DROP_REFUTED = ("  let claims := List.filter\n"
                "    (fun k => Assurance.Claim.status k != Assurance.Status.refuted) claims\n")
RECORD_CALL = ("record := selectWithAllowingWith (" + C + "Policy.allowOwn pol) [] q\n"
               "        (List.filterMap")
DECIDE_CALL = "(selectWithAllowingWith (" + C + "Policy.allowOwn pol) [] q cs)))"

MUTANTS = [
    (1, "in Plan.checkUnder, the own requirement's allowed list is the union of every list of "
        "the policy",
     [(ASKED,
       "    let asked := " + C + "Plan.policyRequirements\n"
       "      { pol with ownAllowed := List.flatten (" + C + "Policy.lists pol) } p l b code\n")]),
    (2, "in Plan.checkUnder, the further requirement's allowed list is ownAllowed",
     [(ASKED,
       "    let asked := " + C + "Plan.policyRequirements\n"
       "      { pol with further := List.map\n"
       "          (fun f => { f with allowed := Evidentc.Realization.Policy.ownAllowed pol })\n"
       "          (Evidentc.Realization.Policy.further pol) } p l b code\n")]),
    (3, "Plan.checkUnder calls Assurance.check on Plan.requirements: the policy is ignored at "
        "plan time",
     [("    match site ++ List.map (fun r => Refusal.unmetAssurance\n"
       "        (Assurance.AllowingRequirement.toRequirement r)) (Assurance.checkAllowing claims asked) with\n",
       "    match site ++ (match Assurance.check claims (Evidentc.Realization.Plan.requirements\n"
       "        (" + C + "Policy.request pol) p l b code) with\n"
       "      | Assurance.Verdict.met => []\n"
       "      | Assurance.Verdict.unmet failing => List.map Refusal.unmetAssurance failing) with\n")]),
    (4, "in Policy.allowOwn, every own requirement allows every name that any claim carries",
     [("    List.map (fun (r, a) => { toRequirement := r, allowed := a })\n",
       "    List.map (fun (r, a) => { toRequirement := r,\n"
       "      allowed := a ++ List.flatMap Assurance.Claim.carried (Selection.Candidate.claims c) })\n")]),
    (5, "Generated.adopted is each requirement's allowed list",
     [("adopted := " + C + "adoptedBy claims asked }",
       "adopted := List.map (fun r => (r, Assurance.AllowingRequirement.allowed r)) asked }")]),
    (6, "Generated.adopted is []",
     [("adopted := " + C + "adoptedBy claims asked }", "adopted := [] }")]),
    (7, "Generated.policy is pol.request.strict",
     [("{ code, policy := pol, adopted",
       "{ code, policy := " + C + "Request.strict (" + C + "Policy.request pol), adopted")]),
    (8, "Offer.selectUnder and Plan.checkUnder drop refuted records from the claims before use",
     [(SELECT_HEAD, SELECT_HEAD.replace("  Except.map", DROP_REFUTED + "  Except.map")),
      (CHECK_HEAD, CHECK_HEAD + DROP_REFUTED)]),
    (9, "Plan.checkUnder, and Policy.allowOwn for selection, drop every requirement that reads "
        "no claim",
     [(ASKED,
       "    let asked := List.filter (fun r => List.any claims\n"
       "        (Assurance.Requirement.reads (Assurance.AllowingRequirement.toRequirement r)))\n"
       "      (" + C + "Plan.policyRequirements pol p l b code)\n"),
      ("  if " + C + "Policy.shaped pol c then\n",
       "  List.filter (fun (r : Assurance.AllowingRequirement) => List.any (Selection.Candidate.claims c)\n"
       "      (Assurance.Requirement.reads (Assurance.AllowingRequirement.toRequirement r))) <|\n"
       "  if " + C + "Policy.shaped pol c then\n")]),
    (10, "Offer.selectUnder and Plan.checkUnder rewrite the subject of every claim with the "
         "realization's id to the subject asked, before use",
     [("  | Except.ok code =>\n    let asked",
       "  | Except.ok code =>\n"
       "    let claims := List.map (fun k =>\n"
       "      if Assurance.Claim.id k == Realization.claim (Evidentc.Realization.Plan.chosen p) then\n"
       "        { k with subject := some (Evidentc.Realization.subject\n"
       "          (Realization.site (Evidentc.Realization.Plan.chosen p)) (Code.print code)) }\n"
       "      else k) claims\n"
       "    let asked"),
      (SELECT_HEAD, SELECT_HEAD.replace("  Except.map",
       "  let rw := fun (cs : List Selection.Candidate) => List.map (fun c =>\n"
       "    match Selection.Candidate.own c with\n"
       "    | r :: _ => { c with claims := List.map (fun k =>\n"
       "        if Assurance.Claim.id k == Assurance.Requirement.claim r then\n"
       "          { k with subject := some (Selection.Candidate.subject c) } else k)\n"
       "        (Selection.Candidate.claims c) }\n"
       "    | [] => c) cs\n"
       "  Except.map")),
      (RECORD_CALL, RECORD_CALL.replace("(List.filterMap", "(rw <| List.filterMap")),
      (DECIDE_CALL, DECIDE_CALL.replace("q cs)))", "q (rw cs))))"))]),
    (11, "Policy.allowOwn and Plan.policyRequirements rewrite the range of the own requirement "
         "to [0, 32767] after it is built",
     [("  { toRequirement := Evidentc.Realization.Plan.claimRequirement\n"
       "      (" + C + "Policy.request pol) p l b code,\n",
       "  { toRequirement := " + RANGE_HALF + "\n"
       "      (Evidentc.Realization.Plan.claimRequirement\n"
       "      (" + C + "Policy.request pol) p l b code),\n"),
      ("      (List.zip (Selection.Candidate.own c) (" + C + "Policy.lists pol))\n",
       "      (List.zip (match Selection.Candidate.own c with\n"
       "        | r :: rs => " + RANGE_HALF + " r :: rs\n"
       "        | [] => []) (" + C + "Policy.lists pol))\n")]),
    (12, "the strict entry check is checkUnder on { req.strict with ownAllowed := [h] }",
     [("    (" + C + "Request.strict req) claims available p l b name)",
       "    { " + C + "Request.strict req with ownAllowed := [\"h\"] } claims available p l b name)")]),
    (13, "Offer.selectUnder removes reviewedAbout from each candidate's own and passes it to the "
         "selection in a caller profile allowing r; Plan.checkUnder is unchanged",
     [(SELECT_HEAD, SELECT_HEAD.replace("  Except.map",
       "  let cands := fun (cs : List Selection.Candidate) => List.map (fun c =>\n"
       "    { c with own := List.filter (fun r => !List.contains (List.map (fun f =>\n"
       "        Evidentc.Realization.Further.requirement (Evidentc.Realization.AllowingFurther.toFurther f))\n"
       "        (Evidentc.Realization.Policy.further pol)) r) (Selection.Candidate.own c) }) cs\n"
       "  let caller : Assurance.AllowingProfile := List.map (fun f =>\n"
       "    { toRequirement := Evidentc.Realization.Further.requirement\n"
       "        (Evidentc.Realization.AllowingFurther.toFurther f), allowed := [\"r\"] })\n"
       "    (Evidentc.Realization.Policy.further pol)\n"
       "  Except.map")),
      (RECORD_CALL, RECORD_CALL.replace("[] q\n        (List.filterMap",
                                        "caller q\n        (cands <| List.filterMap")),
      (DECIDE_CALL, DECIDE_CALL.replace("[] q cs)))", "caller q (cands cs))))"))]),
    (14, "Policy.request drops the further requirements",
     [("    further := List.map Evidentc.Realization.AllowingFurther.toFurther\n"
       "      (Evidentc.Realization.Policy.further pol) }\n",
       "    further := [] }\n")]),
]


def sha(b):
    return hashlib.sha256(b).hexdigest()


def main():
    zero = open(ZERO, encoding="utf-8").read()
    zsha = sha(zero.encode())
    print("zero copy %s sha256 %s" % (ZERO, zsha))
    os.makedirs("Mutants", exist_ok=True)
    statuses = {}
    for k, desc, hunks in MUTANTS:
        out = zero
        status = "applied"
        print("\n== M%d: %s" % (k, desc))
        for i, (old, new) in enumerate(hunks, 1):
            n = zero.count(old)
            print("-- hunk %d (matches in the zero copy: %d)\n<<<<<<< old\n%s=======\n%s>>>>>>> new"
                  % (i, n, old if old.endswith("\n") else old + "\n",
                     new if new.endswith("\n") else new + "\n"))
            if n != 1:
                status = "not applied"
            else:
                out = out.replace(old, new)
        path = "Mutants/M%d.lean" % k
        if status == "not applied":
            if os.path.exists(path):
                os.remove(path)
            print("M%d: not applied" % k)
        else:
            if sha(out.encode()) == zsha:
                status = "invalid"
            with open(path, "w", encoding="utf-8") as f:
                f.write(out)
            print("M%d: %s, %s sha256 %s" % (k, status, path, sha(out.encode())))
        statuses[k] = status
    print("\nsummary: " + " ".join("M%d=%s" % (k, s.replace(" ", "_")) for k, s in statuses.items()))
    return 0


if __name__ == "__main__":
    sys.exit(main())
