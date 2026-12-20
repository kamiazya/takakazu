import OfferTrial.Fixture
import OfferTrial.Twins
import Evidentc.Realization.SelectControls

/-!
# S: the change to `realization-selection/select` (P2 to P9, judged at C1)

Every `#guard` is preceded by `-- guard <id>` and followed by `-- twin: <old> ==> <new>`: the
guard twin (PREREGISTRATION.md, Controls) is the guard with the first `<old>` after its first
`==` replaced by `<new>`, and must fail on its own (`tools/twins.py`). The theorems are
checked by the kernel; `Axioms.lean` prints their axioms.
-/

namespace OfferTrial

open Evident.Computation Evident.Verification Evidentc Evidentc.Realization
open Evident.Computation.Quality (Metric)
open Evidentc.Realization.Selection (Candidate Record Decision Exclusion Step)

/-! ## P2: conservativity for `own = []` -/

/-! ### (a) proofs -/

theorem P2a_profile_cD (p : Assurance.Profile) :
    cD.profile p = p.map (Selection.retarget cD.subject) :=
  Evidentc.Realization.Candidate.profile_of_own_nil rfl
theorem P2a_profile_cS (p : Assurance.Profile) :
    cS.profile p = p.map (Selection.retarget cS.subject) :=
  Evidentc.Realization.Candidate.profile_of_own_nil rfl
theorem P2a_profile_cF (p : Assurance.Profile) :
    cF.profile p = p.map (Selection.retarget cF.subject) :=
  Evidentc.Realization.Candidate.profile_of_own_nil rfl
theorem P2a_profile_hD (p : Assurance.Profile) :
    hD.profile p = p.map (Selection.retarget hD.subject) :=
  Evidentc.Realization.Candidate.profile_of_own_nil rfl
theorem P2a_profile_hS (p : Assurance.Profile) :
    hS.profile p = p.map (Selection.retarget hS.subject) :=
  Evidentc.Realization.Candidate.profile_of_own_nil rfl
theorem P2a_profile_hF (p : Assurance.Profile) :
    hF.profile p = p.map (Selection.retarget hF.subject) :=
  Evidentc.Realization.Candidate.profile_of_own_nil rfl

theorem P2a_facts_cD (p : Assurance.Profile) :
    cD.facts p = ⟨cD.name, cD.values, Assurance.check cD.claims (p.map (Selection.retarget cD.subject))⟩ :=
  Evidentc.Realization.Candidate.facts_of_own_nil rfl
theorem P2a_facts_cS (p : Assurance.Profile) :
    cS.facts p = ⟨cS.name, cS.values, Assurance.check cS.claims (p.map (Selection.retarget cS.subject))⟩ :=
  Evidentc.Realization.Candidate.facts_of_own_nil rfl
theorem P2a_facts_cF (p : Assurance.Profile) :
    cF.facts p = ⟨cF.name, cF.values, Assurance.check cF.claims (p.map (Selection.retarget cF.subject))⟩ :=
  Evidentc.Realization.Candidate.facts_of_own_nil rfl
theorem P2a_facts_hD (p : Assurance.Profile) :
    hD.facts p = ⟨hD.name, hD.values, Assurance.check hD.claims (p.map (Selection.retarget hD.subject))⟩ :=
  Evidentc.Realization.Candidate.facts_of_own_nil rfl
theorem P2a_facts_hS (p : Assurance.Profile) :
    hS.facts p = ⟨hS.name, hS.values, Assurance.check hS.claims (p.map (Selection.retarget hS.subject))⟩ :=
  Evidentc.Realization.Candidate.facts_of_own_nil rfl
theorem P2a_facts_hF (p : Assurance.Profile) :
    hF.facts p = ⟨hF.name, hF.values, Assurance.check hF.claims (p.map (Selection.retarget hF.subject))⟩ :=
  Evidentc.Realization.Candidate.facts_of_own_nil rfl

/-! ### (b) the records of trial 2's P2 to P12, copied from its preregistration and guards -/

def recP2 : Record :=
  { profile := some Pcommon, considered := ["direct", "fixed", "split"], excluded := [],
    comparison := [{ metric := t2maxError, best := 0, kept := ["direct", "split"] },
      { metric := t2divisions, best := 1, kept := ["direct"] }],
    decision := .chosen "direct" (some t2divisions) }

-- guard P2.b.P2
#guard selectWith Pcommon Q1 cands == recP2
-- twin: recP2 ==> { recP2 with decision := .refused }

-- guard P2.b.P3
#guard selectWith Pcommon Q2 cands ==
  { profile := some Pcommon, considered := ["direct", "fixed", "split"], excluded := [],
    comparison := [{ metric := t2divisions, best := 0, kept := ["fixed"] }],
    decision := .chosen "fixed" (some t2divisions) : Record }
-- twin: .chosen "fixed" ==> .chosen "direct"

-- guard P2.b.P4
#guard selectWith Pcommon Q3 cands ==
  { profile := some Pcommon, considered := ["direct", "fixed", "split"],
    excluded := [("fixed", [.violates { metric := t2maxError, limit := 0 } 2])],
    comparison := [{ metric := t2divisions, best := 1, kept := ["direct"] }],
    decision := .chosen "direct" (some t2divisions) : Record }
-- twin: limit := 0 } 2 ==> limit := 0 } 3

-- guard P2.b.P5
#guard selectWith Pcommon Q4 cands ==
  { profile := some Pcommon, considered := ["direct", "fixed", "split"],
    excluded := [("direct", [.violates { metric := t2inputBits, limit := 30 } 29]),
      ("fixed", [.violates { metric := t2inputBits, limit := 30 } 16])],
    comparison := [], decision := .chosen "split" none : Record }
-- twin: .chosen "split" none ==> .refused

/-- `cS` without `inputBits` (trial 2). -/
def cSnoBits : Candidate := { cS with values := [(t2maxError, 0), (t2divisions, 3)] }

-- guard P2.b.P5missing
#guard selectWith Pcommon Q4 [cD, cSnoBits, cF] ==
  { profile := some Pcommon, considered := ["direct", "fixed", "split"],
    excluded := [("direct", [.violates { metric := t2inputBits, limit := 30 } 29]),
      ("fixed", [.violates { metric := t2inputBits, limit := 30 } 16]),
      ("split", [.missing t2inputBits])],
    comparison := [], decision := .refused : Record }
-- twin: [.missing t2inputBits] ==> []

-- guard P2.b.P6
#guard selectWith Pcommon Q5 cands ==
  { profile := some Pcommon, considered := ["direct", "fixed", "split"], excluded := [],
    comparison := [{ metric := t2maxError, best := 0, kept := ["direct", "split"] }],
    decision := .tie ["direct", "split"] : Record }
-- twin: .tie ["direct", "split"] ==> .tie ["split", "direct"]

-- guard P2.b.P7
#guard selectWith Pcommon Q6 cands ==
  { profile := some Pcommon, considered := ["direct", "fixed", "split"], excluded := [],
    comparison := [{ metric := t2maxError, best := 0, kept := ["direct", "split"] }],
    decision := .tieBroken "direct" ["direct", "split"] : Record }
-- twin: .tieBroken "direct" ==> .tieBroken "split"

-- guard P2.b.P7b
#guard selectWith Pcommon { Q1 with tie := .leastName } cands == recP2
-- twin: recP2 ==> { recP2 with considered := [] }

def list8 : List Candidate := [cD, cS, cF, cD2]

-- guard P2.b.P8
#guard allQ.all fun q => selectWith Pcommon q list8 ==
  { profile := some Pcommon, considered := ["direct", "direct", "fixed", "split"],
    excluded := [], comparison := [], decision := .duplicateNames ["direct"] : Record }
-- twin: .duplicateNames ["direct"] ==> .duplicateNames ["split"]

def list9 : List Candidate := [cD, cS, { cD with name := "direct-copy" }]

-- guard P2.b.P9
#guard allQ.all fun q => selectWith Pcommon q list9 ==
  { profile := some Pcommon, considered := ["direct", "direct-copy", "split"],
    excluded := [], comparison := [], decision := .duplicateSubjects [cD.subject] : Record }
-- twin: [cD.subject] ==> [cS.subject]

def names (fs : List Selection.Facts) : List String := fs.map (·.name)

-- guard P2.b.P10a
#guard names (bestCandidates Pcommon Q5 cands) == ["direct", "split"]
-- twin: ["direct", "split"] ==> ["direct"]
-- guard P2.b.P10b
#guard names (bestCandidates Pcommon Q1 cands) == ["direct"]
-- twin: ["direct"] ==> ["split"]
-- guard P2.b.P10c
#guard names (bestCandidates Pcommon Q3 cands) == ["direct"]
-- twin: ["direct"] ==> []
-- guard P2.b.P10d
#guard allQ.all fun q => names (bestCandidates Pcommon q list8) == []
-- twin: [] ==> ["direct"]
-- guard P2.b.P10e
#guard allQ.all fun q => names (bestCandidates Pcommon q list9) == []
-- twin: [] ==> ["direct"]
-- guard P2.b.P10f
#guard (admitted Pcommon Q3 cands).map (·.candidate.name) == ["direct", "split"]
-- twin: ["direct", "split"] ==> ["direct", "fixed", "split"]
-- guard P2.b.P10g
#guard allQ.all fun q => (admitted Pcommon q list8).map (·.candidate.name) == []
-- twin: [] ==> ["direct"]
-- guard P2.b.P10h
#guard allQ.all fun q => (admitted Pcommon q list9).map (·.candidate.name) == []
-- twin: [] ==> ["direct"]

def cDtwice : Candidate := { cD with values := (t2maxError, 0) :: vD }

-- guard P2.b.P11a
#guard selectWith Pcommon Q1 [cDtwice, cS, cF] ==
  { profile := some Pcommon, considered := ["direct", "fixed", "split"],
    excluded := [("direct", [.ambiguousValue t2maxError])],
    comparison := [{ metric := t2maxError, best := 0, kept := ["split"] }],
    decision := .chosen "split" (some t2maxError) : Record }
-- twin: .ambiguousValue t2maxError ==> .ambiguousValue t2divisions

def cFuncounted : Candidate := { cF with values := [(t2maxError, 2), (t2inputBits, 16)] }

-- guard P2.b.P11b
#guard selectWith Pcommon Q2 [cD, cS, cFuncounted] ==
  { profile := some Pcommon, considered := ["direct", "fixed", "split"], excluded := [],
    comparison := [], decision := .undetermined ["direct", "fixed", "split"] t2divisions : Record }
-- twin: t2divisions : Record ==> t2maxError : Record

def askedOf (id : String) (c : Candidate) : Assurance.Requirement :=
  { claim := id, required := .proven, subject := some c.subject, domain := some (upTo 65535) }

-- guard P2.b.P12a
#guard selectWith Pcommon Q1 [cD, { cS with claims := [] }, cF] ==
  { profile := some Pcommon, considered := ["direct", "fixed", "split"],
    excluded := [("split", [.unmetAssurance [askedOf "scale.realizes" cS]])],
    comparison := [{ metric := t2maxError, best := 0, kept := ["direct"] }],
    decision := .chosen "direct" (some t2maxError) : Record }
-- twin: askedOf "scale.realizes" cS ==> askedOf "scale.realizes" cD

-- guard P2.b.P12b
#guard selectWith Pcommon Q1 (cands.map fun c => { c with claims := [] }) ==
  { profile := some Pcommon, considered := ["direct", "fixed", "split"],
    excluded := [("direct", [.unmetAssurance [askedOf "scale.realizes" cD]]),
      ("fixed", [.unmetAssurance [askedOf "scale.realizes" cF]]),
      ("split", [.unmetAssurance [askedOf "scale.realizes" cS]])],
    comparison := [], decision := .refused : Record }
-- twin: decision := .refused ==> decision := .tie []

def candsK : List Candidate :=
  [{ cD with claims := [kD] }, { cS with claims := [kS] }, { cF with claims := [kF] }]

-- guard P2.b.P12c
#guard selectWith (Pown "scale.direct.realizes") Q1 candsK ==
  { profile := some (Pown "scale.direct.realizes"), considered := ["direct", "fixed", "split"],
    excluded := [("fixed", [.unmetAssurance [askedOf "scale.direct.realizes" cF]]),
      ("split", [.unmetAssurance [askedOf "scale.direct.realizes" cS]])],
    comparison := [], decision := .chosen "direct" none : Record }
-- twin: .chosen "direct" none ==> .chosen "split" none

-- guard P2.b.P12d
#guard selectWith P0 Q1 (cands.map fun c => { c with claims := [] }) ==
  { recP2 with profile := some P0 }
-- twin: some P0 ==> some Pcommon

/-! ## P3: an own requirement is asked as written -/

/-- The subject of the hand-written candidate `x`. -/
def sx : String := about "rust" L_direct

/-- A hand-written candidate `x` with the own requirements `own` and the claims `cs`. -/
def x3 (own : Assurance.Profile) (cs : List Assurance.Claim) : Candidate :=
  { name := "x", subject := sx, values := [], claims := cs, own }

/-- `r`: the id `p3.id`, stating the subject `rust: L_split`. -/
def r3 : Assurance.Requirement := ownReq "p3.id" (about "rust" L_split)

def k3split : Assurance.Claim := issued "p3.id" "rust" L_split
def k3own : Assurance.Claim := issued "p3.id" "rust" L_direct

-- guard P3.a
#guard selectWith p0 QA [x3 [r3] [k3split]] ==
  { profile := some [], considered := ["x"], excluded := [], comparison := [],
    decision := .chosen "x" none : Record }
-- twin: .chosen "x" none ==> .refused

-- guard P3.b
#guard selectWith p0 QA [x3 [r3] [k3own]] ==
  { profile := some [], considered := ["x"], excluded := [("x", [.unmetAssurance [r3]])],
    comparison := [], decision := .refused : Record }
-- twin: .refused ==> .chosen "x" none

theorem P3b_excluded : exclusions QA ((x3 [r3] [k3own]).facts p0) ≠ [] :=
  Evidentc.Realization.Candidate.excluded_of_no_own_claim_about (c := x3 [r3] [k3own]) (r := r3)
    (List.mem_singleton.2 rfl) (s := about "rust" L_split) rfl
    (fun k hk _ => by
      simp only [x3, List.mem_singleton] at hk
      subst hk
      simp [k3own, issued, claimAt, about, L_direct, L_split])

/-- `r` stating no subject (and no range). -/
def r3c : Assurance.Requirement := { claim := "p3.id", required := .proven }

/-- A claim of `p3.id` about `x`'s own subject, with no range. -/
def k3cAbout : Assurance.Claim := { K7 with id := "p3.id", subject := some sx }
/-- A claim of `p3.id` that states no subject, with no range. -/
def k3cBare : Assurance.Claim := { K7 with id := "p3.id" }

-- guard P3.c.about
#guard (selectWith p0 QA [x3 [r3c] [k3cAbout]]).decision == .refused
-- twin: .refused ==> .chosen "x" none
-- guard P3.c.bare
#guard (selectWith p0 QA [x3 [r3c] [k3cBare]]).decision == .chosen "x" none
-- twin: .chosen "x" none ==> .refused

/-! ## P4: own requirements beside a profile of two requirements -/

/-- The own requirement `r` of P4: `scale.direct.realizes` about `x`'s subject. -/
def r4 : Assurance.Requirement := ownReq "scale.direct.realizes" sx
/-- `pA` as asked of `x`. -/
def rA' : Assurance.Requirement := { rA with subject := some sx }
def pAB : Assurance.Profile := pA ++ pB

def k4r : Assurance.Claim := issued "scale.direct.realizes" "rust" L_direct
def k4A : Assurance.Claim := claimAt "scale.nowrap" .proven sx 65535
def k4B : Assurance.Claim := { K7 with subject := some "scale" }

/-- The reasons recorded for `x` with the claims that meet `r`, `pA`, `pB` as the flags say. -/
def p4 (mr ma mb : Bool) : List Exclusion :=
  let cs := (if mr then [k4r] else []) ++ (if ma then [k4A] else []) ++ (if mb then [k4B] else [])
  ((selectWith pAB QA [x3 [r4] cs]).excluded.lookup "x").getD []

-- guard P4.ttt
#guard p4 true true true == []
-- twin: [] ==> [.unmetAssurance [r4]]
-- guard P4.ftt
#guard p4 false true true == [.unmetAssurance [r4]]
-- twin: [r4] ==> [rA']
-- guard P4.tft
#guard p4 true false true == [.unmetAssurance [rA']]
-- twin: [rA'] ==> [rA]
-- guard P4.ttf
#guard p4 true true false == [.unmetAssurance [rB]]
-- twin: [rB] ==> [r4]
-- guard P4.fft
#guard p4 false false true == [.unmetAssurance [r4, rA']]
-- twin: [r4, rA'] ==> [rA', r4]
-- guard P4.ftf
#guard p4 false true false == [.unmetAssurance [r4, rB]]
-- twin: [r4, rB] ==> [rB, r4]
-- guard P4.tff
#guard p4 true false false == [.unmetAssurance [rA', rB]]
-- twin: [rA', rB] ==> [rB, rA']
-- guard P4.fff
#guard p4 false false false == [.unmetAssurance [r4, rA', rB]]
-- twin: [r4, rA', rB] ==> [rA', rB, r4]

/-! ## P5: the first excluding step alone is recorded -/

-- guard P5.violates
#guard (selectWith p0 QC0 [{ x3 [r4] [] with values := [(maxError, 2)] }]).excluded ==
  [("x", [.violates { metric := maxError, limit := 0 } 2])]
-- twin: limit := 0 } 2 ==> limit := 0 } 2, .unmetAssurance [r4]

-- guard P5.ambiguous
#guard (selectWith p0 QA [{ x3 [r4] [] with values := [(maxError, 0), (maxError, 0)] }]).excluded ==
  [("x", [.ambiguousValue maxError])]
-- twin: [.ambiguousValue maxError] ==> [.ambiguousValue maxError, .unmetAssurance [r4]]

/-! ## P6: the record states `p`, not the own requirements -/

-- guard P6.record
#guard (fun r : Record => (r.profile, r.excluded)) (selectWith pA QA [x3 [r4] [k4r, k4A]]) ==
  (some pA, [])
-- twin: (some pA, []) ==> (some (r4 :: pA), [])

theorem P6_profile : (selectWith pA QA [x3 [r4] [k4r, k4A]]).profile = some pA :=
  selectWith_profile _ _ _

/-! ## P7: reordering claims needs the own requirements kept -/

def revClaims (c : Candidate) : Candidate := { c with claims := c.claims.reverse }
def revClear (c : Candidate) : Candidate := { c with claims := c.claims.reverse, own := [] }

theorem P7_perm :
    selectWith p0 QA ([x3 [r3] [k3own, k3split]].map revClaims) =
      selectWith p0 QA [x3 [r3] [k3own, k3split]] :=
  selectWith_claims_perm revClaims fun c _ => ⟨rfl, rfl, rfl, rfl, List.reverse_perm _⟩

-- guard P7.necessity
#guard (selectWith p0 QA ([x3 [r3] [k3own]].map revClear) == selectWith p0 QA [x3 [r3] [k3own]]) ==
  false
-- twin: false ==> true

/-! ## P8: "the profile" includes own requirements; `selectWith_chosen_supported` does not -/

/-- The candidate of P8: own requirement `r4`, any claims. -/
def x8 (cs : List Assurance.Claim) : Candidate := x3 [r4] cs

theorem P8_chosen_meets (cs : List Assurance.Claim) {n : String} {d : Option Metric}
    (h : (selectWith pA QA [x8 cs]).decision = .chosen n d) : r4.Satisfied cs := by
  obtain ⟨c, hc, _, _, _, hmet⟩ := selectWith_chosen_meets h
  rw [List.mem_singleton] at hc
  subst hc
  have hr : r4 ∈ (x8 cs).profile pA := by
    unfold Selection.Candidate.profile
    exact List.mem_append_left _ (List.mem_singleton.2 rfl)
  exact Assurance.check_met_iff.1 hmet _ hr

theorem P8_admitted_meets (a : Selection.Admitted pA QA) (h : a.candidate.own = [r4]) :
    r4.Satisfied a.candidate.claims := by
  have hmet := (Selection.Admitted.meets a).2.2
  have hr : r4 ∈ a.candidate.profile pA := by
    unfold Selection.Candidate.profile
    rw [h]
    exact List.mem_append_left _ (List.mem_singleton.2 rfl)
  exact Assurance.check_met_iff.1 hmet _ hr

theorem P8_supported (cs : List Assurance.Claim) {n : String} {d : Option Metric}
    (h : (selectWith pA QA [x8 cs]).decision = .chosen n d) :
    ∃ c ∈ [x8 cs], c.name = n ∧ ∀ r ∈ pA, ∃ k ∈ c.claims,
      (Selection.retarget c.subject r).Supports k ∧ r.required ≤ k.status ∧ k.carried = [] ∧
      ((r.subject = none ∧ k.subject = some c.subject) ∨
        ∃ s, r.subject = some s ∧ k.subject = some s) :=
  selectWith_chosen_supported h

/-! ## P9: `realizesAbout_as_written` needs its hypothesis -/

-- guard P9.own
#guard ((x3 [r3] []).profile SelectControls.realizesAbout == SelectControls.realizesAbout) == false
-- twin: false ==> true

end OfferTrial
