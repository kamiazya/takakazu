import Lean.Elab.Command
import Evidentc.Realization.Select

/-!
# Controls of the selection, from outside its module

`Evidentc.Realization.Select` has one entry that selects, `selectWith`, which computes every
verdict with the assurance model. This module is another module on purpose: it shows what a
caller of the selection can and cannot do. Each refusal of the elaborator is pinned by
`#guard_msgs`. A pinned message shows what the elaborator answers and is not a kernel-checked
fact, so where a refusal is a fact about the definitions it is also a theorem here. The
fixtures are those of `Evidentc.Realization.Example`.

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
4. **A requirement that states its subject is asked as written.** The profile
   `realizesAbout` asks for `realizes` proven, about `scale`, on the inputs from `0` to
   `65535`. The requirer named the subject, so it is the same for every candidate, and the
   candidate's own subject is not read. The verdict is that of `Assurance.check`, which this
   module does not restate. A candidate whose claim is proven and has the id is admitted
   when the claim is about `scale` over a range that covers (`scale_admitted`), and is
   excluded, with the requirement as the reason, when the claim is about another subject,
   about the candidate's own subject, about no subject, over a range that does not cover,
   over no range, or when two claims cover the range only together (`scale_other_subject`,
   `scale_own_subject`, `scale_no_subject`, `scale_narrow`, `scale_no_range`,
   `scale_two_ranges`). A candidate so excluded is never chosen, whatever the other
   candidates are (`never_chosen`).
5. **A requirement that states no subject is asked about the candidate's own.** The profile
   `realizesOver` asks for `realizes` proven on the inputs from `0` to `65535`, about no
   stated subject, so `selectWith` asks it of each candidate about that candidate's subject.
   A candidate is admitted with a claim about its own subject over a range that covers
   (`own_admitted`), and excluded when the claim is about no subject, over a range that does
   not cover, over no range, or when two claims cover the range only together
   (`own_no_subject`, `own_narrow`, `own_no_range`, `own_two_ranges`). **The claims of
   another candidate do not stand for it**: when `direct` holds its claim and `split` holds
   none, `split` is excluded and `direct` is chosen (`direct_chosen_split_unclaimed`), and
   the same when `split` holds a copy of the claim of `direct`
   (`direct_chosen_split_borrowing`); the mirrored cases choose `split`
   (`split_chosen_direct_unclaimed`, `split_chosen_direct_borrowing`). The general statement
   is `selectWith_other_subject_not_chosen`, and `borrowing_never_chosen` is its instance.
6. **A tie.** With no tie rule stated, a tie is refused, for every list of candidates
   (`tie_refused_by_default`); the positive statement, that the decision is then the tie of
   the candidates that the objectives leave, is `selectWith_tie`, and
   `selectWith_chosen_unique` says that a chosen candidate is not tied with another. Its
   hypotheses hold for the fixtures, each checked by the kernel (`tied_best`,
   `tied_decision`). **Two candidates with one subject** (6b): `directAsSplit` is `direct`
   under the subject of `split`, with the claim of `split`, and on its own each of the two
   would be admitted with that one claim (`shared_claim_admits_both`). Together they are
   refused with `duplicateSubjects` (`shared_subject_refused`), and no candidate is chosen
   from a list that holds both (`shared_subject_never_chosen`). That the subject was
   computed from the candidate's code is the caller's statement, and is not checked.
7. **A checked candidate cannot be made up.** No value of `Selection.Admitted` exists for a
   candidate that the check excludes (`unclaimed_not_admitted`), and the attempt to write one
   does not elaborate. `admitted` gives no candidate from the pair of section 6b, which
   share a subject (`shared_subject_not_admitted`), and `bestCandidates` gives none from it
   either (`shared_subject_no_best`).
8. **Allowed assumptions** (`selectWithAllowing`). `splitSqrt` is `split` with a proof that
   names the assumption `sqrtModel`. Under every allowing profile `realizesAllowing allowed`
   whose list does not hold `sqrtModel`, the default `[]` among them, it is never chosen,
   nor the name that a tie rule chose, whatever the other candidates are
   (`sqrt_not_allowed_never_chosen`); with a claim that is tested and names only `sqrtModel`,
   it is never chosen nor the name that a tie rule chose, whatever is allowed
   (`sqrt_tested_never_chosen`); with `sqrtModel` allowed, it is admitted
   (`sqrt_allowed_admitted`). The entry does not take `Selection.Facts` either.

**What is checked by the kernel, and what is evaluated.** The theorems of sections 3 to 8
are checked by the kernel: the reasons to exclude a candidate (`exclusions`, by `decide`),
and through the theorems of the selection, that an excluded candidate is never chosen and
that the only candidate without a reason is chosen. The `#guard`s compare whole records, or
a decision that needs the comparison of two candidates or more, and are evaluated by
compiled code: the selection puts the candidates in the order of their names with
`List.mergeSort`, which is defined by well-founded recursion and which the kernel does not
reduce, so `decide` and `rfl` do not reach a record. This holds for the positive case with
two admitted candidates and for the records that list the exclusions. For the tie of the
fixtures the order is given by `List.mergeSort_of_pairwise`, since the fixtures are already
in the order of their names, and the decision is then a theorem (`tied_decision`), as well as
evaluated.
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

/-- A candidate whose claims do not meet the profile as it is asked of the candidate is never
chosen, whatever the other candidates are. -/
theorem never_chosen {p : Assurance.Profile} {q : Quality.Requirement} {c : Candidate}
    (h : exclusions q (c.facts p) ≠ []) {ks : List Candidate} (hc : c ∈ ks)
    (d : Option Quality.Metric) : (selectWith p q ks).decision ≠ .chosen c.name d :=
  (selectWith_excluded_not_chosen hc h).1 d

/-- Of two candidates with different names and different subjects, one without a reason to
exclude it and one with a reason, the first is chosen, in either order. -/
theorem chosen_of_pair {p : Assurance.Profile} {q : Quality.Requirement} {a b : Candidate}
    (hn : a.name ≠ b.name) (hs : a.subject ≠ b.subject) (ha : exclusions q (a.facts p) = [])
    (hb : exclusions q (b.facts p) ≠ []) :
    (selectWith p q [a, b]).decision = .chosen a.name none ∧
      (selectWith p q [b, a]).decision = .chosen a.name none := by
  have h : (selectWith p q [a, b]).decision = .chosen a.name none :=
    selectWith_chosen_of_only (by simp [hn]) (by simp [hs]) (List.mem_cons_self ..) ha
      fun c' hc' hne => by
      rcases List.mem_cons.1 hc' with rfl | hc'
      · exact absurd rfl hne
      · rw [List.mem_singleton.1 hc']
        exact hb
  exact ⟨h, selectWith_perm (List.Perm.swap a b []) ▸ h⟩

/-- `direct` without any claim. -/
def directUnclaimed : Candidate := { direct with claims := [] }

/-- `direct` without any claim is never chosen under a profile that requires one. -/
theorem unclaimed_never_chosen {ks : List Candidate} (h : directUnclaimed ∈ ks)
    (d : Option Quality.Metric) :
    (selectWith realizesProven accuracyFirst ks).decision ≠ .chosen "direct" d :=
  never_chosen (c := directUnclaimed) (by decide) h d

/-- `split` with a tested claim is never chosen where the profile requires it proven. -/
theorem tested_never_chosen {ks : List Candidate} (h : splitTested ∈ ks)
    (d : Option Quality.Metric) :
    (selectWith realizesProven accuracyFirst ks).decision ≠ .chosen "split" d :=
  never_chosen (c := splitTested) (by decide) h d

/-! ## 4. A requirement that states its subject is asked as written -/

/-- A range of the input, as the claims and the requirements below state it. -/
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

/-- `split` with the claims given. -/
def splitWith (claims : List Assurance.Claim) : Candidate := { split with claims }

/-- `split` with a claim about `scale` on every word. -/
def splitScale : Candidate := splitWith [claimAbout "scale" 0 4294967295]

/-- The requirement is asked as written: the subject of the candidate is not put in. For a
candidate without own requirements, as every candidate here. -/
theorem realizesAbout_as_written (c : Candidate) (h : c.own = []) :
    c.profile realizesAbout = realizesAbout := by
  rw [Candidate.profile_of_own_nil h]
  rfl

/-- The reasons to exclude `direct` with the claims given, under `realizesAbout`. -/
def scaleReasons (claims : List Assurance.Claim) : List Exclusion :=
  exclusions accuracyFirst ((directWith claims).facts realizesAbout)

/-- The positive case: the claim is about `scale` over a range that covers the asked one. -/
theorem scale_admitted : scaleReasons [claimAbout "scale" 0 613566756] = [] := by decide

/-- The claim is right, and about another subject. -/
theorem scale_other_subject :
    scaleReasons [claimAbout "half" 0 613566756] = [.unmetAssurance [realizesScale]] := by
  decide

/-- The claim is right, and about the candidate's own subject, where the requirement names
`scale`. -/
theorem scale_own_subject :
    scaleReasons [claimAbout (code "direct") 0 613566756] =
      [.unmetAssurance [realizesScale]] := by
  decide

/-- The claim is right, and about no subject. -/
theorem scale_no_subject :
    scaleReasons [{ proven "realizes" with domain := some (inputs 0 613566756) }] =
      [.unmetAssurance [realizesScale]] := by
  decide

/-- The claim is about `scale`, over a range that does not cover the asked one. -/
theorem scale_narrow :
    scaleReasons [claimAbout "scale" 0 100] = [.unmetAssurance [realizesScale]] := by
  decide

/-- The claim is about `scale`, and states no range: no range is not every input. -/
theorem scale_no_range :
    scaleReasons [{ proven "realizes" with subject := some "scale" }] =
      [.unmetAssurance [realizesScale]] := by
  decide

/-- Two claims about `scale` whose ranges cover the asked one only together. -/
theorem scale_two_ranges :
    scaleReasons [claimAbout "scale" 0 40000, claimAbout "scale" 40001 65535] =
      [.unmetAssurance [realizesScale]] := by
  decide

/-- A candidate whose claim is right and about another subject is never chosen, whatever the
other candidates are. -/
theorem other_subject_never_chosen {ks : List Candidate}
    (h : directWith [claimAbout "half" 0 613566756] ∈ ks) (d : Option Quality.Metric) :
    (selectWith realizesAbout accuracyFirst ks).decision ≠ .chosen "direct" d :=
  never_chosen (c := directWith [claimAbout "half" 0 613566756]) (by decide) h d

/-- A candidate whose claim is over a range that does not cover the asked one is never
chosen, whatever the other candidates are. -/
theorem narrow_range_never_chosen {ks : List Candidate}
    (h : directWith [claimAbout "scale" 0 100] ∈ ks) (d : Option Quality.Metric) :
    (selectWith realizesAbout accuracyFirst ks).decision ≠ .chosen "direct" d :=
  never_chosen (c := directWith [claimAbout "scale" 0 100]) (by decide) h d

/-- With `direct` excluded for its claim about another subject, `split` is chosen, in either
order of the two. -/
theorem split_chosen_direct_other_subject :
    (selectWith realizesAbout accuracyFirst
        [splitScale, directWith [claimAbout "half" 0 613566756]]).decision =
        .chosen "split" none ∧
      (selectWith realizesAbout accuracyFirst
        [directWith [claimAbout "half" 0 613566756], splitScale]).decision =
        .chosen "split" none :=
  chosen_of_pair (by decide) (by decide) (by decide) (by decide)

-- Evaluated: the whole record of that selection, with the reason.
#guard selectWith realizesAbout accuracyFirst [directWith [claimAbout "half" 0 613566756],
    splitScale] ==
  { profile := some realizesAbout, considered := ["direct", "split"],
    excluded := [("direct", [.unmetAssurance [realizesScale]])],
    comparison := [], decision := .chosen "split" none }

-- Evaluated: the positive case with two admitted candidates, which are compared.
#guard selectWith realizesAbout accuracyFirst [directWith [claimAbout "scale" 0 613566756],
    splitScale] ==
  { profile := some realizesAbout, considered := ["direct", "split"], excluded := [],
    comparison := [{ metric := maxError, best := 0, kept := ["direct", "split"] },
      { metric := divisions, best := 1, kept := ["direct"] }],
    decision := .chosen "direct" (some divisions) }

/-! ## 5. A requirement that states no subject is asked about the candidate's own -/

/-- What is required of every candidate: `realizes` proven on the inputs from `0` to `65535`.
It states no subject. -/
def realizesRanged : Assurance.Requirement :=
  { claim := "realizes", required := .proven, domain := some (inputs 0 65535) }

def realizesOver : Assurance.Profile := [realizesRanged]

/-- `realizesRanged` as it is asked of the candidate with the name `name`. -/
def rangedFor (name : String) : Assurance.Requirement :=
  { realizesRanged with subject := some (code name) }

/-- The requirement is asked of a candidate about the candidate's own subject. -/
theorem realizesOver_about_own :
    direct.profile realizesOver = [rangedFor "direct"] ∧
      split.profile realizesOver = [rangedFor "split"] :=
  ⟨rfl, rfl⟩

/-- The claim `realizes`, proven, about the subject of the candidate with the name `name`,
on the inputs from `lo` to `hi`. -/
def own (name : String) (lo hi : Int) : Assurance.Claim := claimAbout (code name) lo hi

/-- The reasons to exclude a candidate under `realizesOver`. -/
def ownReasons (c : Candidate) : List Exclusion :=
  exclusions accuracyFirst (c.facts realizesOver)

/-- The claim of `direct`, and the claim of `split`. -/
def directClaim : Assurance.Claim := own "direct" 0 613566756

def splitClaim : Assurance.Claim := own "split" 0 4294967295

/-- The positive case: each candidate with a claim about its own subject, over a range that
covers the asked one. -/
theorem own_admitted :
    ownReasons (directWith [directClaim]) = [] ∧ ownReasons (splitWith [splitClaim]) = [] := by
  decide

/-- The claim is right, and about no subject. -/
theorem own_no_subject :
    ownReasons (directWith [{ proven "realizes" with domain := some (inputs 0 613566756) }]) =
      [.unmetAssurance [rangedFor "direct"]] := by
  decide

/-- The claim is about the candidate's subject, over a range that does not cover. -/
theorem own_narrow :
    ownReasons (directWith [own "direct" 0 100]) = [.unmetAssurance [rangedFor "direct"]] := by
  decide

/-- The claim is about the candidate's subject, and states no range. -/
theorem own_no_range :
    ownReasons (directWith [provenAbout (code "direct") "realizes"]) =
      [.unmetAssurance [rangedFor "direct"]] := by
  decide

/-- Two claims about the candidate's subject whose ranges cover the asked one only
together. -/
theorem own_two_ranges :
    ownReasons (directWith [own "direct" 0 40000, own "direct" 40001 65535]) =
      [.unmetAssurance [rangedFor "direct"]] := by
  decide

/-- The claim of the other candidate, in the list of a candidate: it is about the other
candidate's subject. -/
theorem own_borrowed :
    ownReasons (splitWith [directClaim]) = [.unmetAssurance [rangedFor "split"]] ∧
      ownReasons (directWith [splitClaim]) = [.unmetAssurance [rangedFor "direct"]] := by
  decide

/-- **The claims of another candidate are not substituted.** `direct` holds its claim and
`split` holds none: `split` is excluded and `direct` is chosen, in either order of the
two. -/
theorem direct_chosen_split_unclaimed :
    (selectWith realizesOver accuracyFirst [directWith [directClaim], splitWith []]).decision =
        .chosen "direct" none ∧
      (selectWith realizesOver accuracyFirst [splitWith [], directWith [directClaim]]).decision =
        .chosen "direct" none :=
  chosen_of_pair (by decide) (by decide) (by decide) (by decide)

/-- The mirrored case: `split` holds its claim and `direct` holds none. -/
theorem split_chosen_direct_unclaimed :
    (selectWith realizesOver accuracyFirst [splitWith [splitClaim], directWith []]).decision =
        .chosen "split" none ∧
      (selectWith realizesOver accuracyFirst [directWith [], splitWith [splitClaim]]).decision =
        .chosen "split" none :=
  chosen_of_pair (by decide) (by decide) (by decide) (by decide)

/-- `split` holds a copy of the claim of `direct`, which would serve `direct`: `split` is
excluded and `direct` is chosen. -/
theorem direct_chosen_split_borrowing :
    (selectWith realizesOver accuracyFirst
        [directWith [directClaim], splitWith [directClaim]]).decision = .chosen "direct" none ∧
      (selectWith realizesOver accuracyFirst
        [splitWith [directClaim], directWith [directClaim]]).decision = .chosen "direct" none :=
  chosen_of_pair (by decide) (by decide) (by decide) (by decide)

/-- The mirrored case: `direct` holds a copy of the claim of `split`. -/
theorem split_chosen_direct_borrowing :
    (selectWith realizesOver accuracyFirst
        [splitWith [splitClaim], directWith [splitClaim]]).decision = .chosen "split" none ∧
      (selectWith realizesOver accuracyFirst
        [directWith [splitClaim], splitWith [splitClaim]]).decision = .chosen "split" none :=
  chosen_of_pair (by decide) (by decide) (by decide) (by decide)

/-- A candidate that holds only the claim of another candidate is never chosen, whatever the
other candidates are: the instance of `selectWith_other_subject_not_chosen`. -/
theorem borrowing_never_chosen {ks : List Candidate} (h : splitWith [directClaim] ∈ ks)
    (d : Option Quality.Metric) :
    (selectWith realizesOver accuracyFirst ks).decision ≠ .chosen "split" d :=
  (selectWith_other_subject_not_chosen (c := splitWith [directClaim]) h
    (r := realizesRanged) (List.mem_singleton_self _) rfl (by decide)).1 d

-- Evaluated: the whole record, with the requirement as it was asked of `split`.
#guard selectWith realizesOver accuracyFirst
    [directWith [directClaim], splitWith [directClaim]] ==
  { profile := some realizesOver, considered := ["direct", "split"],
    excluded := [("split", [.unmetAssurance [rangedFor "split"]])],
    comparison := [], decision := .chosen "direct" none }

-- Evaluated: each with the claim of the other, and nothing is left.
#guard selectWith realizesOver accuracyFirst
    [directWith [splitClaim], splitWith [directClaim]] ==
  { profile := some realizesOver, considered := ["direct", "split"],
    excluded := [("direct", [.unmetAssurance [rangedFor "direct"]]),
      ("split", [.unmetAssurance [rangedFor "split"]])],
    comparison := [], decision := .refused }

-- Evaluated: the positive case with two admitted candidates, which are compared.
#guard (selectWith realizesOver accuracyFirst
    [directWith [directClaim], splitWith [splitClaim]]).decision ==
  .chosen "direct" (some divisions)

/-! ## 6. A tie -/

/-- `accuracyOnly` states no tie rule: no decision breaks a tie, for every list of
candidates and every profile. -/
theorem tie_refused_by_default (p : Assurance.Profile) (ks : List Candidate) (n : String)
    (names : List String) :
    (selectWith p accuracyOnly ks).decision ≠ .tieBroken n names :=
  selectWith_tie_not_broken rfl n names

/-- Whenever `accuracyOnly` leaves two candidates or more, with distinct names, distinct
subjects and a value of the error for each candidate without a reason, the decision is their
tie: `selectWith_tie` for this requirement, for every profile and every list of candidates. -/
theorem tie_is_the_decision (p : Assurance.Profile) {ks : List Candidate}
    (hn : (ks.map (·.name)).Nodup) (hs : (ks.map (·.subject)).Nodup)
    (hv : ∀ c ∈ ks, exclusions accuracyOnly (c.facts p) = [] →
      ∀ m ∈ accuracyOnly.objectives, ((c.facts p).value? m).isSome)
    (hk : 2 ≤ (bestCandidates p accuracyOnly ks).length) :
    (selectWith p accuracyOnly ks).decision =
      .tie ((bestCandidates p accuracyOnly ks).map (·.name)) :=
  selectWith_tie hn hs rfl hv hk

/-- The two fixtures of the tie: `direct` and `split`, each with the claim about its own
subject. -/
def tied : List Candidate := [directWith [directClaim], splitWith [splitClaim]]

/-- The objective leaves both fixtures: `bestCandidates` puts them in the order of their names
with `List.mergeSort`, which the kernel does not reduce, so the order is given by
`List.mergeSort_of_pairwise` (the fixtures are already in that order), and the rest is
evaluated by the kernel. -/
theorem tied_best : (bestCandidates realizesOver accuracyOnly tied).map (·.name) =
    ["direct", "split"] := by
  unfold bestCandidates sortByName
  rw [ite_eq_left (by decide), List.mergeSort_of_pairwise (by decide)]
  decide

/-- **The hypotheses of `selectWith_tie` hold for the fixtures**, each checked by the kernel:
the names and the subjects are distinct, the rule is `refuse`, each candidate without a
reason has a value of the error, and the objective leaves two of them. So the decision is
their tie. -/
theorem tied_decision :
    (selectWith realizesOver accuracyOnly tied).decision = .tie ["direct", "split"] := by
  rw [← tied_best]
  exact tie_is_the_decision realizesOver (by decide) (by decide) (by decide)
    (by rw [← List.length_map (f := (·.name)), tied_best]; decide)

-- Evaluated as well, by compiled code.
#guard (selectWith realizesOver accuracyOnly tied).decision == .tie ["direct", "split"]

/-! ## 6b. Two candidates with one subject -/

/-- `direct` under the subject of `split`, with the claim of `split`. The subject is the
caller's statement: nothing here computes it from code. -/
def directAsSplit : Candidate := { direct with subject := code "split", claims := [splitClaim] }

/-- Each of the two would be admitted on its own: the one claim about the subject of `split`
counts for both. -/
theorem shared_claim_admits_both :
    ownReasons directAsSplit = [] ∧ ownReasons (splitWith [splitClaim]) = [] := by
  decide

/-- **Two candidates with one subject are refused.** The names are distinct and the subject
of `split` is that of both, so the decision is `duplicateSubjects` and nothing is evaluated,
in either order. -/
theorem shared_subject_refused :
    (selectWith realizesOver accuracyFirst [directAsSplit, splitWith [splitClaim]]).decision =
        .duplicateSubjects (repeated (sortNames [code "split", code "split"])) ∧
      (selectWith realizesOver accuracyFirst [splitWith [splitClaim], directAsSplit]).decision =
        .duplicateSubjects (repeated (sortNames [code "split", code "split"])) :=
  ⟨selectWith_duplicateSubjects_iff.2 ⟨by decide, by decide, rfl⟩,
    selectWith_duplicateSubjects_iff.2 ⟨by decide, by decide, rfl⟩⟩

/-- No candidate is chosen from a list that holds both, whatever else it holds, under every
profile and every requirement. -/
theorem shared_subject_never_chosen {p : Assurance.Profile} {q : Quality.Requirement}
    {ks : List Candidate} (ha : directAsSplit ∈ ks) (hb : splitWith [splitClaim] ∈ ks)
    (n : String) (d : Option Quality.Metric) : (selectWith p q ks).decision ≠ .chosen n d := by
  have hne : directAsSplit ≠ splitWith [splitClaim] := fun h =>
    absurd (congrArg Candidate.name h) (by decide)
  by_cases hn : (ks.map (·.name)).Nodup
  · have hs : ¬ (ks.map (·.subject)).Nodup := fun hs =>
      hne (eq_of_map_nodup hs ha hb (by decide))
    rw [selectWith_duplicateSubjects_iff.2 ⟨hn, hs, rfl⟩]
    exact Decision.noConfusion
  · rw [selectWith_duplicateNames_iff.2 ⟨hn, rfl⟩]
    exact Decision.noConfusion

-- Evaluated: the whole record. Nothing is excluded or compared.
#guard selectWith realizesOver accuracyFirst [directAsSplit, splitWith [splitClaim]] ==
  { profile := some realizesOver, considered := ["direct", "split"], excluded := [],
    comparison := [], decision := .duplicateSubjects [code "split"] }

/-! ## 7. A checked candidate cannot be made up -/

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
#guard (admitted realizesProven accuracyFirst [direct, splitWith []]).map
    (·.candidate.name) == ["direct"]

/-- **No candidate is admitted from the shared-subject pair**, so a strategy over the
admitted candidates cannot choose `direct` on the one claim of `split`. -/
theorem shared_subject_not_admitted :
    admitted realizesOver accuracyFirst [directAsSplit, splitWith [splitClaim]] = [] :=
  admitted_eq_nil_of_duplicateSubjects (by decide)

/-- **The shared-subject pair has no best candidates** either: `bestCandidates` gives none
from it, so neither can be called best on the one claim of `split`. -/
theorem shared_subject_no_best :
    bestCandidates realizesOver accuracyFirst [directAsSplit, splitWith [splitClaim]] = [] :=
  bestCandidates_eq_nil_of_duplicateSubjects (by decide)

/-! ## 8. Allowed assumptions -/

/-- **An assumption that is not allowed is never adopted.** For every allowed list without
`sqrtModel`, `[]` among them, `splitSqrt`, whose proof names `sqrtModel`, is never chosen,
and is not the name that a tie rule chose, whatever the other candidates are. -/
theorem sqrt_not_allowed_never_chosen {ks : List Candidate} (h : splitSqrt ∈ ks)
    {allowed : List String} (ha : "sqrtModel" ∉ allowed) :
    (∀ d, (selectWithAllowing (realizesAllowing allowed) accuracyFirst ks).record.decision ≠
      .chosen "split" d) ∧
    ∀ names, (selectWithAllowing (realizesAllowing allowed) accuracyFirst ks).record.decision ≠
      .tieBroken "split" names :=
  selectRecordAllowing_not_allowed_not_chosen_of_no_domain (c := splitSqrt) h
    (List.mem_singleton_self _) (by decide) (List.mem_singleton_self _) ⟨rfl, rfl⟩
    (a := "sqrtModel") (by decide) ha

/-- `splitSqrt` with a tested claim that names only `sqrtModel`. -/
def splitSqrtTested : Candidate :=
  { splitSqrt with
    claims := [{ provenAbout (code "split") "realizes" with
      status := .tested, assumptions := ["sqrtModel"] }] }

/-- **Allowing does not make up for evidence.** A tested claim is below `proven`, so
`splitSqrtTested` is never chosen, and is not the name that a tie rule chose, for every
allowed list, `sqrtModel` included. -/
theorem sqrt_tested_never_chosen {ks : List Candidate} (h : splitSqrtTested ∈ ks)
    (allowed : List String) :
    (∀ d, (selectWithAllowing (realizesAllowing allowed) accuracyFirst ks).record.decision ≠
      .chosen "split" d) ∧
    ∀ names, (selectWithAllowing (realizesAllowing allowed) accuracyFirst ks).record.decision ≠
      .tieBroken "split" names :=
  (selectRecordAllowing_level_not_chosen (c := splitSqrtTested) h (List.mem_singleton_self _)
    (by
      show ¬ (retarget splitSqrtTested.subject
        { claim := "realizes", required := .proven }).SatisfiedLevel splitSqrtTested.claims
      decide))

/-- With `sqrtModel` allowed, `splitSqrt` has no reason to exclude it. -/
theorem sqrt_allowed_admitted :
    exclusions accuracyFirst (splitSqrt.factsAllowing (realizesAllowing ["sqrtModel"])) = [] := by
  decide

/-- With nothing allowed, it has one. -/
theorem sqrt_not_allowed_excluded :
    exclusions accuracyFirst (splitSqrt.factsAllowing (realizesAllowing [])) ≠ [] := by
  decide

/--
error: Application type mismatch: The argument
  { name := "split", values := split.values, assurance := Assurance.Verdict.met }
has type
  Facts
but is expected to have type
  Candidate
in the application
  List.cons { name := "split", values := split.values, assurance := Assurance.Verdict.met }
-/
#guard_msgs in
example :=
  selectWithAllowing (realizesAllowing []) accuracyFirst
    [({ name := "split", values := split.values, assurance := .met } : Facts)]

end Evidentc.Realization.SelectControls
