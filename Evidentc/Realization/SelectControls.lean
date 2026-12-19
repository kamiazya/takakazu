import Lean.Elab.Command
import Evidentc.Realization.Select

/-!
# Controls of the selection, from outside its module

`Evidentc.Realization.Select` has one entry that selects, `selectWith`, which computes every
verdict with the assurance model. This module is another module on purpose: it shows what a
caller of the selection can and cannot do. Each refusal of the elaborator is pinned by
`#guard_msgs`. A pinned message shows what the elaborator answers and is not a kernel-checked
fact, so where a refusal is a fact about the definitions it is also a theorem here. The
records are compared by `#guard`, evaluated and not checked by the kernel: the selection
orders the candidates with `List.mergeSort`, which the kernel does not reduce. The fixtures
are those of `Evidentc.Realization.Example`.

1. **The comparison on given verdicts is not reachable.** `select`, `selectSorted`,
   `survivors`, `decideSurvivors` and `compareByObjectives` take verdicts as they are given,
   and are private to their module: here their names are unknown, and the call that passes a
   hand-written `met` does not elaborate. What this is, exactly: a rule of name resolution.
   The constants exist in the environment under a private name (`#private_names_exist`
   below, which fails if one of them is renamed or made public), so a metaprogram can refer
   to them, and the kernel does not tell them from any other constant.
2. **A verdict cannot be handed to the entry.** A candidate has no field for a verdict, and
   `selectWith` does not take `Selection.Facts`.
3. **Evidence that is absent or does not meet the profile.** A candidate without a claim, or
   with a tested claim where proven is required, is never chosen, whatever the other
   candidates are (`unclaimed_never_chosen`, `tested_never_chosen`).
4. **A claim about another subject, or over another range.** The profile `realizesAbout`
   asks for `realizes` proven, about `scale`, on the inputs from `0` to `65535`. The verdict
   is that of `Assurance.check`, which this module does not restate. A candidate whose claim
   is proven and has the id is excluded when the claim is about another subject, about no
   subject, over a range that does not cover, over no range, or when two claims cover the
   range only together; and it is never chosen, whatever the other candidates are
   (`other_subject_never_chosen`, `narrow_range_never_chosen`). The claim of another
   candidate does not stand for it.
5. **A tie.** With no tie rule stated, a tie is refused, for every list of candidates
   (`tie_refused_by_default`).
6. **A checked candidate cannot be made up.** No value of `Selection.Admitted` exists for a
   candidate that the check excludes (`unclaimed_not_admitted`), and the attempt to write one
   does not elaborate.
-/

namespace Evidentc.Realization.SelectControls

open Evident.Computation Evident.Verification
open Evidentc.Realization Evidentc.Realization.Selection Evidentc.Realization.Example

/-! ## 1. The comparison on given verdicts is not reachable -/

/-- error: Unknown identifier `Evidentc.Realization.select` -/
#guard_msgs in
#check Evidentc.Realization.select

/-- error: Unknown identifier `Evidentc.Realization.selectSorted` -/
#guard_msgs in
#check Evidentc.Realization.selectSorted

/-- error: Unknown identifier `Evidentc.Realization.survivors` -/
#guard_msgs in
#check Evidentc.Realization.survivors

/-- error: Unknown identifier `Evidentc.Realization.decideSurvivors` -/
#guard_msgs in
#check Evidentc.Realization.decideSurvivors

/-- error: Unknown identifier `Evidentc.Realization.compareByObjectives` -/
#guard_msgs in
#check Evidentc.Realization.compareByObjectives

/-- error: Unknown identifier `select` -/
#guard_msgs in
example := select accuracyFirst [{ name := "direct", values := direct.values, assurance := .met }]

open Lean Elab Command in
/-- `#private_names_exist M [a, b]`: each name is that of a private declaration of the
module `M`, and is not a public name. -/
elab "#private_names_exist " m:ident " [" names:ident,* "]" : command => do
  let env ← getEnv
  for n in names.getElems do
    if env.contains n.getId then
      throwError "{n.getId} is a public name"
    unless env.contains (mkPrivateNameCore m.getId n.getId) do
      throwError "{n.getId} is not a private declaration of {m.getId}"

-- The five functions are in the environment, under private names.
#private_names_exist Evidentc.Realization.Select
  [Evidentc.Realization.select, Evidentc.Realization.selectSorted,
   Evidentc.Realization.survivors, Evidentc.Realization.decideSurvivors,
   Evidentc.Realization.compareByObjectives]

/-! ## 2. A verdict cannot be handed to the entry -/

/-- error: `assurance` is not a field of structure `Candidate` -/
#guard_msgs in
example : Candidate := { direct with assurance := Assurance.Verdict.met }

/--
error: Application type mismatch: The argument
  { name := "direct", values := direct.values, assurance := Assurance.Verdict.met }
has type
  Facts
but is expected to have type
  Candidate
in the application
  List.cons { name := "direct", values := direct.values, assurance := Assurance.Verdict.met }
-/
#guard_msgs in
example :=
  selectWith realizesProven accuracyFirst
    [({ name := "direct", values := direct.values, assurance := .met } : Facts)]

/-! ## 3. Evidence that is absent or does not meet the profile -/

/-- `direct` without any claim. -/
def directUnclaimed : Candidate := { direct with claims := [] }

/-- `direct` without any claim is never chosen under a profile that requires one. -/
theorem unclaimed_never_chosen {ks : List Candidate} (h : directUnclaimed ∈ ks)
    (d : Option Quality.Metric) :
    (selectWith realizesProven accuracyFirst ks).decision ≠ .chosen "direct" d :=
  (selectWith_excluded_not_chosen h (Candidate.excluded_of_unmet (by decide))).1 d

/-- `split` with a tested claim is never chosen where the profile requires it proven. -/
theorem tested_never_chosen {ks : List Candidate} (h : splitTested ∈ ks)
    (d : Option Quality.Metric) :
    (selectWith realizesProven accuracyFirst ks).decision ≠ .chosen "split" d :=
  (selectWith_excluded_not_chosen h (Candidate.excluded_of_unmet (by decide))).1 d

/-! ## 4. A claim about another subject, or over another range -/

/-- A range of the input, as the claims and the requirement below state it. -/
def inputs (lo hi : Int) : Assurance.Domain := ⟨[("x", ⟨lo, hi⟩)]⟩

/-- What is required of every candidate: `realizes` proven, about the model `scale`, on the
inputs from `0` to `65535`. -/
def realizesScale : Assurance.Requirement :=
  { claim := "realizes", required := .proven, subject := some "scale",
    domain := some (inputs 0 65535) }

def realizesAbout : Assurance.Profile := [realizesScale]

/-- The claim `realizes`, proven, about `subject`, on the inputs from `lo` to `hi`. -/
def claimAbout (subject : String) (lo hi : Int) : Assurance.Claim :=
  { proven "realizes" with subject := some subject, domain := some (inputs lo hi) }

/-- `direct` with the claims given. -/
def directWith (claims : List Assurance.Claim) : Candidate := { direct with claims }

/-- `split` with a claim about `scale` on every word. -/
def splitScale : Candidate := { split with claims := [claimAbout "scale" 0 4294967295] }

/-- The record when `direct` is excluded by the verdict and `split` is left. -/
def directExcluded : Selection.Record :=
  { profile := some realizesAbout, considered := ["direct", "split"],
    excluded := [("direct", [.unmetAssurance [realizesScale]])],
    comparison := [], decision := .chosen "split" none }

-- The positive case: both claims are about `scale` over a range that covers the asked one.
#guard selectWith realizesAbout accuracyFirst [directWith [claimAbout "scale" 0 613566756],
    splitScale] ==
  { profile := some realizesAbout, considered := ["direct", "split"], excluded := [],
    comparison := [{ metric := maxError, best := 0, kept := ["direct", "split"] },
      { metric := divisions, best := 1, kept := ["direct"] }],
    decision := .chosen "direct" (some divisions) }

-- The claim is right, and about another subject.
#guard selectWith realizesAbout accuracyFirst [directWith [claimAbout "half" 0 613566756],
    splitScale] == directExcluded

-- The claim is right, and about no subject.
#guard selectWith realizesAbout accuracyFirst
    [directWith [{ proven "realizes" with domain := some (inputs 0 613566756) }], splitScale] ==
  directExcluded

-- The claim is about `scale`, over a range that does not cover the asked one.
#guard selectWith realizesAbout accuracyFirst [directWith [claimAbout "scale" 0 100],
    splitScale] == directExcluded

-- The claim is about `scale`, and states no range: no range is not every input.
#guard selectWith realizesAbout accuracyFirst
    [directWith [{ proven "realizes" with subject := some "scale" }], splitScale] ==
  directExcluded

-- Two claims about `scale` whose ranges cover the asked one only together.
#guard selectWith realizesAbout accuracyFirst
    [directWith [claimAbout "scale" 0 40000, claimAbout "scale" 40001 65535], splitScale] ==
  directExcluded

-- The claim of another candidate does not stand for it: with `split` excluded for its own
-- claim, nothing is left, although `direct` holds a claim that would serve.
#guard selectWith realizesAbout accuracyFirst
    [directWith [claimAbout "half" 0 613566756],
      { split with claims := [claimAbout "scale" 0 100] }] ==
  { profile := some realizesAbout, considered := ["direct", "split"],
    excluded := [("direct", [.unmetAssurance [realizesScale]]),
      ("split", [.unmetAssurance [realizesScale]])],
    comparison := [], decision := .refused }

/-- A candidate whose claim is right and about another subject is never chosen, whatever the
other candidates are. -/
theorem other_subject_never_chosen {ks : List Candidate}
    (h : directWith [claimAbout "half" 0 613566756] ∈ ks) (d : Option Quality.Metric) :
    (selectWith realizesAbout accuracyFirst ks).decision ≠ .chosen "direct" d :=
  (selectWith_excluded_not_chosen h (Candidate.excluded_of_unmet (by decide))).1 d

/-- A candidate whose claim is over a range that does not cover the asked one is never
chosen, whatever the other candidates are. -/
theorem narrow_range_never_chosen {ks : List Candidate}
    (h : directWith [claimAbout "scale" 0 100] ∈ ks) (d : Option Quality.Metric) :
    (selectWith realizesAbout accuracyFirst ks).decision ≠ .chosen "direct" d :=
  (selectWith_excluded_not_chosen h (Candidate.excluded_of_unmet (by decide))).1 d

/-! ## 5. A tie -/

/-- `accuracyOnly` states no tie rule: no decision breaks a tie, for every list of
candidates and every profile. -/
theorem tie_refused_by_default (p : Assurance.Profile) (ks : List Candidate) (n : String)
    (names : List String) :
    (selectWith p accuracyOnly ks).decision ≠ .tieBroken n names :=
  selectWith_tie_not_broken rfl n names

-- The tie itself, under the profile with a subject and a range: no candidate.
#guard (selectWith realizesAbout accuracyOnly [directWith [claimAbout "scale" 0 613566756],
    splitScale]).decision == .tie ["direct", "split"]

/-! ## 6. A checked candidate cannot be made up -/

/-- No admitted candidate is `direct` without its claim. -/
theorem unclaimed_not_admitted :
    ¬ ∃ a : Admitted realizesProven accuracyFirst, a.candidate = directUnclaimed :=
  fun ⟨a, h⟩ =>
    Candidate.excluded_of_unmet (q := accuracyFirst) (c := a.candidate) (by rw [h]; decide)
      a.admitted

/--
error: Tactic `decide` proved that the proposition
  exclusions accuracyFirst (Candidate.facts realizesProven directUnclaimed) = []
is false
-/
#guard_msgs in
example : Admitted realizesProven accuracyFirst := ⟨directUnclaimed, by decide⟩

-- With its claim, `direct` is admitted, and `admitted` keeps it.
#guard (admitted realizesProven accuracyFirst [direct, directUnclaimed]).map
    (·.candidate.name) == ["direct"]

end Evidentc.Realization.SelectControls
