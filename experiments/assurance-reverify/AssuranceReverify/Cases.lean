import AssuranceReverify.Path.AssuredScenarios

/-!
# The cases added by the re-verification on the model of `main`

The inputs and the predicted verdicts are those of `PREREGISTRATION.md` (P0.5 to P0.8, NC2,
NC3). Each case asks the model of `main` through the adapter's requirement for one claim of a
candidate, and, beside it, the reference `formA`, a copy of the snapshot's reading, so that the
old verdict can be printed next to the new one. `formA` decides nothing on the path.

The predicted verdicts are written as literal lists and compared with `#guard`. These are
evaluations on the listed inputs, not statements for every input; the statements for every input
are the model's theorems and those of `AssuranceReverify.Path.Assured`. One kernel-checked
statement is here: `formA_differs`, that the snapshot's `Satisfied.supporting` is false on `main`.
-/

namespace AssuranceReverify.Cases

open Evident.Verification
open AssuranceReverify.Path.AssuranceAdapter (Evidence Unmet unmet requirement subject)
open AssuranceReverify.Path.AssuredScenarios

/-! ## The reference: the snapshot's reading (form A) -/

/-- The snapshot's `Requirement.holdsAllowing`, copied from
`std/Evident/Verification/Assurance.lean` at `d2e097d` (the snapshot `1cf179a`): some claim
supports, every supporting claim reaches the level and carries only allowed assumptions, and
every refutation that applies is at least the level. `supports` and `refutes` are those of
`main`, whose definitions are the snapshot's (`Domain.sub` and `Domain.disjoint` differ only in
writing `decide (a = b)` for `a == b`). A reference for the old column only. -/
def formA (allowed : List String) (cs : List Assurance.Claim) (r : Assurance.Requirement) :
    Bool :=
  cs.any r.supports && cs.all fun c =>
    (!r.supports c || (r.required.ble c.status && c.carried.all (· ∈ allowed))) &&
      (!r.refutes c || r.required.ble c.status)

/-! ## One requirement and its claims -/

/-- The range asked: `x` in `[0, 65535]`. -/
def asked : Assurance.Domain := xRange 0 65535

/-- A range wider than the one asked. -/
def wide : Assurance.Domain := xRange 0 613566756

/-- The requirement on the claim of `direct`: proven, about its printed code, over `asked`,
allowing `no-overflow`. -/
def req : Assurance.AllowingRequirement :=
  requirement "scale.direct.realizes" .proven (subject "rust" directCode) asked ["no-overflow"]

/-- A claim with the id of `direct`, about the Rust function with the text `code`. -/
def mk (status : Assurance.Status) (code : String) (domain : Option Assurance.Domain)
    (assumptions : List String) : Assurance.Claim :=
  { id := "scale.direct.realizes", status, evidence := "", scope := "", premises := [],
    assumptions, subject := some ("rust: " ++ code), domain }

/-- The verdict of `main` on the claims, through the adapter. -/
def onMain (cs : List Assurance.Claim) : Bool := (unmet { claims := cs } [req]).isEmpty

/-- The verdict of the snapshot's reading. -/
def onSnapshot (cs : List Assurance.Claim) : Bool := formA req.allowed cs req.toRequirement

/-- The reasons of `main`. -/
def reasonsOnMain (cs : List Assurance.Claim) : List Assurance.Refusal :=
  req.toRequirement.refusals req.allowed cs

/-- The reasons as text. -/
def reasonsText (cs : List Assurance.Claim) : String :=
  match reasonsOnMain cs with
  | [] => "satisfied"
  | rs => ", ".intercalate (rs.map AssuranceReverify.Path.Assured.Text.modelRefusal)

/-! ## P0.5: subject x range x named assumption, 24 cases -/

def subjects : List (String × String) := [("own", directCode), ("split's", splitCode)]

/-- The four ranges: covering, narrower, disjoint, not well-formed (`x` constrained twice). -/
def ranges : List (String × Assurance.Domain) :=
  [("covering", wide), ("narrower", xRange 0 1000), ("disjoint", xRange 70000 80000),
   ("ill-formed", ⟨[("x", ⟨0, 70000⟩), ("x", ⟨0, 65535⟩)]⟩)]

def assumptionSets : List (String × List String) :=
  [("none", []), ("allowed", ["no-overflow"]), ("not allowed", ["no-panic"])]

/-- The 24 cases, in the order subject, range, assumption. -/
def grid : List (String × List Assurance.Claim) :=
  subjects.flatMap fun (sn, code) => ranges.flatMap fun (rn, d) =>
    assumptionSets.map fun (an, as) => (s!"{sn}, {rn}, {an}", [mk .proven code (some d) as])

/-- Predicted on `main` (P0.5): satisfied exactly for the own subject, the covering range, and
no assumption or the allowed one. -/
def predictedMain : List Bool :=
  [true, true, false,  false, false, false,  false, false, false,  false, false, false,
   false, false, false,  false, false, false,  false, false, false,  false, false, false]

/-- Predicted of the snapshot's reading (P0.5): the same, and also the own subject with the
range that is not well-formed, with no assumption or the allowed one. -/
def predictedSnapshot : List Bool :=
  [true, true, false,  false, false, false,  false, false, false,  true, true, false,
   false, false, false,  false, false, false,  false, false, false,  false, false, false]

#guard grid.length == 24
#guard grid.map (onMain ·.2) == predictedMain
#guard grid.map (onSnapshot ·.2) == predictedSnapshot

/-! ## P0.6, P0.8: pairs of records -/

def P : Assurance.Claim := mk .proven directCode (some asked) []

def W1 : List Assurance.Claim := [P, mk .tested directCode (some asked) []]
def W2 : List Assurance.Claim := [P, mk .tested directCode (some wide) []]
def W3 : List Assurance.Claim :=
  [mk .proven directCode (some wide) [], mk .tested directCode (some asked) []]
def W4 : List Assurance.Claim := [P, mk .proven directCode (some wide) ["no-panic"]]
def W5 : List Assurance.Claim := [P, mk .refuted directCode (some (xRange 60000 70000)) []]
def W6 : List Assurance.Claim := [P, mk .refuted directCode (some (xRange 70000 80000)) []]
def W7 : List Assurance.Claim :=
  [P, mk .proven directCode (some ⟨[("x", ⟨0, 65535⟩), ("x", ⟨0, 65535⟩)]⟩) []]
def W8 : List Assurance.Claim := W1.reverse
/-- P0.8: a proven claim over a wider range, and a refutation over an overlapping range. -/
def W9 : List Assurance.Claim :=
  [mk .proven directCode (some wide) [], mk .refuted directCode (some (xRange 60000 70000)) []]
/-- P0.10: the pair of W2 (scenario F's pair) in the other order. -/
def W2r : List Assurance.Claim := W2.reverse

def pairs : List (String × List Assurance.Claim) :=
  [("W1", W1), ("W2", W2), ("W3", W3), ("W4", W4), ("W5", W5), ("W6", W6), ("W7", W7),
   ("W8", W8), ("W9", W9), ("W2r", W2r)]

--                                 W1     W2    W3    W4    W5     W6    W7     W8     W9     W2r
#guard pairs.map (onMain ·.2) ==     [false, true, true, true, false, true, false, false, false, true]
#guard pairs.map (onSnapshot ·.2) == [false, false, false, false, false, true, true, false, false, false]

-- W7 is refused for its range, and only for it.
#guard reasonsOnMain W7 == [.illFormedRange]

-- W8: the same reasons as W1, in any order.
#guard (reasonsOnMain W1).all (· ∈ reasonsOnMain W8) && (reasonsOnMain W8).all (· ∈ reasonsOnMain W1)

-- NC2: a weaker record over the witness's own range defeats it (W1).
#guard reasonsOnMain W1 == [.level .tested]

/-! ## P0.7: missing entries of the evidence list -/

def stating (n : Nat) : Assurance.ClaimInventory := fun _ _ => n

/-- I1: the pair of W1, an inventory stating 2: refused. -/
def I1 : Evidence := { claims := W1, inventory := some (stating 2), inventoryRequired := true }
/-- I2: the tested record of W1 deleted, the inventory still stating 2: refused, with the counts. -/
def I2 : Evidence := { claims := [P], inventory := some (stating 2), inventoryRequired := true }
/-- I3: the deletion of I2 without an inventory: satisfied, since nothing states the record. -/
def I3 : Evidence := { claims := [P] }

#guard !(unmet I1 [req]).isEmpty
#guard unmet I2 [req] == [.requirement req [] (some (1, 2))]
#guard (unmet I3 [req]).isEmpty

/-! ## NC3: the reference against the old pins, on every scenario of `d2e097d` -/

/-- The candidates' claim ids and printed code. -/
def candidates : List (String × String × String) :=
  [("direct", "scale.direct.realizes", directCode), ("split", "scale.split.realizes", splitCode),
   ("fixed", "scale.fixed.realizes", fixedCode)]

/-- For a setting, the requirement on each candidate's claim as `Assured.Candidate.requirement`
builds it (the parameter `x` with the request's one bound), and the verdict of the reference
and of `main`. -/
def compare (s : Setting) : List (String × Bool × Bool) :=
  candidates.map fun (n, id, code) =>
    let r := requirement id s.level (subject "rust" code) ⟨[("x", s.bounds.headD ⟨0, 0⟩)]⟩
      s.allowed
    (n, formA r.allowed s.claims r.toRequirement, r.toRequirement.holdsAllowing r.allowed s.claims)

/-- The settings of `d2e097d` other than F. H2 is a request and not a setting; its only claim
is about another text than any printed here. -/
def unchanged : List Setting :=
  [S1A, S1B, S1E, R, S2, S3a, S3b, S4a, S4b, S5, S6a, S6b, S7a, S7b, S7c, S8, C1, C1iii, C3c,
   C4c1, C4c2, C4c3, C4c4, C4c5, C6, L3a, L3b, E1, C4c6, C4c7, L4]

#guard unchanged.all fun s => (compare s).all fun (_, a, m) => a == m
-- On F the two readings differ on `direct` only, as the old and the new pins say.
#guard compare F == [("direct", false, true), ("split", true, true), ("fixed", true, true)]

/-! ## The snapshot's `Satisfied.supporting` is false on `main` -/

/-- A requirement over `x` in `[0, 1]`, proven, about the subject `s`. -/
def small : Assurance.Requirement :=
  { claim := "c", required := .proven, subject := some "s", domain := some ⟨[("x", ⟨0, 1⟩)]⟩ }

/-- Proven over the range asked, and tested over a wider one. -/
def smallClaims : List Assurance.Claim :=
  [{ id := "c", status := .proven, evidence := "", scope := "", premises := [], assumptions := [],
     subject := some "s", domain := some ⟨[("x", ⟨0, 1⟩)]⟩ },
   { id := "c", status := .tested, evidence := "", scope := "", premises := [], assumptions := [],
     subject := some "s", domain := some ⟨[("x", ⟨0, 2⟩)]⟩ }]

/-- **The statement of `Satisfied.supporting` of the snapshot does not hold on `main`.** A
requirement can be satisfied, with nothing allowed, while a claim that supports it is below its
level. -/
theorem formA_differs :
    ∃ (cs : List Assurance.Claim) (r : Assurance.Requirement),
      r.SatisfiedAllowing [] cs ∧ ∃ c ∈ cs, r.Supports c ∧ ¬ r.required ≤ c.status := by
  refine ⟨smallClaims, small, (Assurance.Requirement.holdsAllowing_iff _ _ _).1 (by decide),
    smallClaims[1], List.getElem_mem .., (small.supports_iff _).1 (by decide), by decide⟩

/-! ## The record of the cases -/

def row (label : String) (cs : List Assurance.Claim) : String :=
  s!"{label}: snapshot {if onSnapshot cs then "satisfied" else "refused"}; main {reasonsText cs}"

/--
info: own, covering, none: snapshot satisfied; main satisfied
own, covering, allowed: snapshot satisfied; main satisfied
own, covering, not allowed: snapshot refused; main a claim carries no-panic, which is not allowed
own, narrower, none: snapshot refused; main no claim with this id and subject is over a range that covers the range asked
own, narrower, allowed: snapshot refused; main no claim with this id and subject is over a range that covers the range asked
own, narrower, not allowed: snapshot refused; main no claim with this id and subject is over a range that covers the range asked
own, disjoint, none: snapshot refused; main no claim with this id and subject is over a range that covers the range asked
own, disjoint, allowed: snapshot refused; main no claim with this id and subject is over a range that covers the range asked
own, disjoint, not allowed: snapshot refused; main no claim with this id and subject is over a range that covers the range asked
own, ill-formed, none: snapshot satisfied; main a range that the requirement compares is not well-formed
own, ill-formed, allowed: snapshot satisfied; main a range that the requirement compares is not well-formed
own, ill-formed, not allowed: snapshot refused; main a range that the requirement compares is not well-formed, a claim carries no-panic, which is not allowed
split's, covering, none: snapshot refused; main no claim with this id is about this subject
split's, covering, allowed: snapshot refused; main no claim with this id is about this subject
split's, covering, not allowed: snapshot refused; main no claim with this id is about this subject
split's, narrower, none: snapshot refused; main no claim with this id is about this subject
split's, narrower, allowed: snapshot refused; main no claim with this id is about this subject
split's, narrower, not allowed: snapshot refused; main no claim with this id is about this subject
split's, disjoint, none: snapshot refused; main no claim with this id is about this subject
split's, disjoint, allowed: snapshot refused; main no claim with this id is about this subject
split's, disjoint, not allowed: snapshot refused; main no claim with this id is about this subject
split's, ill-formed, none: snapshot refused; main no claim with this id is about this subject
split's, ill-formed, allowed: snapshot refused; main no claim with this id is about this subject
split's, ill-formed, not allowed: snapshot refused; main no claim with this id is about this subject
W1: snapshot refused; main a claim that applies is tested
W2: snapshot refused; main satisfied
W3: snapshot refused; main satisfied
W4: snapshot refused; main satisfied
W5: snapshot refused; main a claim that applies is refuted
W6: snapshot satisfied; main satisfied
W7: snapshot satisfied; main a range that the requirement compares is not well-formed
W8: snapshot refused; main a claim that applies is tested
W9: snapshot refused; main a claim that applies is refuted
W2r: snapshot refused; main satisfied
-/
#guard_msgs in
#eval IO.println ("\n".intercalate ((grid ++ pairs).map fun (l, cs) => row l cs))

end AssuranceReverify.Cases
