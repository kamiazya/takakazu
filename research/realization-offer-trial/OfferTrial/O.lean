import OfferTrial.Fixture

/-!
# O: the derived candidates (P11 to P15, P18-O), at C1, C2 and C6a

Builds at C1 and later: it uses `Offer.toCandidate` and the theorems of `Offer` that C1 has.
Guards and twins as in `OfferTrial.S`.
-/

namespace OfferTrial

open Evident.Computation Evident.Verification Evidentc Evidentc.Realization
open Evident.Computation.Quality (Metric)
open Evidentc.Realization.Selection (Candidate Record Decision Exclusion Step)

/-! ## P11: every field of a derived candidate is computed -/

/-- The candidate derived from `o` under `R0`, `bT`, the name `scale`, with no claims. -/
def cand (o : TrialOffer) : Option Candidate := o.toCandidate R0 bT [] "scale"

/-- The four values of section D, as the derived candidate lists them. -/
def fourValues (c : Candidate) : List (Option Nat) :=
  [maxError, divisions, selections, loops].map (valueOf c.values)

/-- `divisions + selections + loops ≤ operations` on the derived values. -/
def operationsBound (c : Candidate) : Bool :=
  match valueOf c.values divisions, valueOf c.values selections, valueOf c.values loops,
      valueOf c.values operations with
  | some d, some s, some l, some o => decide (d + s + l ≤ o)
  | _, _, _, _ => false

-- guard P11.oD.name
#guard (cand oD).map (·.name) == some "direct"
-- twin: some "direct" ==> some "split"
-- guard P11.oD.subject
#guard (cand oD).map (·.subject) == some (about "rust" L_direct)
-- twin: L_direct ==> L_split
-- guard P11.oD.own
#guard (cand oD).map (·.own) == some [ownReq "scale.direct.realizes" (about "rust" L_direct)]
-- twin: L_direct ==> L_split
-- guard P11.oD.values
#guard (cand oD).map fourValues == some [some 0, some 1, some 0, some 0]
-- twin: some 1, ==> some 3,
-- guard P11.oD.operations
#guard (cand oD).map operationsBound == some true
-- twin: true ==> false

-- guard P11.oS.name
#guard (cand oS).map (·.name) == some "split"
-- twin: some "split" ==> some "direct"
-- guard P11.oS.subject
#guard (cand oS).map (·.subject) == some (about "rust" L_split)
-- twin: L_split ==> L_direct
-- guard P11.oS.own
#guard (cand oS).map (·.own) == some [ownReq "scale.split.realizes" (about "rust" L_split)]
-- twin: L_split ==> L_direct
-- guard P11.oS.values
#guard (cand oS).map fourValues == some [some 0, some 3, some 0, some 0]
-- twin: some 3, ==> some 1,
-- guard P11.oS.operations
#guard (cand oS).map operationsBound == some true
-- twin: true ==> false

-- guard P11.oF.name
#guard (cand oF).map (·.name) == some "fixed"
-- twin: some "fixed" ==> some "direct"
-- guard P11.oF.subject
#guard (cand oF).map (·.subject) == some (about "wgsl" L_fixed)
-- twin: "wgsl" ==> "rust"
-- guard P11.oF.own
#guard (cand oF).map (·.own) == some [ownReq "scale.fixed.realizes" (about "wgsl" L_fixed)]
-- twin: "wgsl" ==> "rust"
-- guard P11.oF.values
#guard (cand oF).map fourValues == some [some 2, some 0, some 0, some 0]
-- twin: some 2, ==> some 0,
-- guard P11.oF.operations
#guard (cand oF).map operationsBound == some true
-- twin: true ==> false

-- guard P11.oI.name
#guard (cand oI).map (·.name) == some "impostor"
-- twin: some "impostor" ==> some "split"
-- guard P11.oI.subject
#guard (cand oI).map (·.subject) == some (about "rust" L_direct)
-- twin: L_direct ==> L_split
-- guard P11.oI.own
#guard (cand oI).map (·.own) == some [ownReq "scale.split.realizes" (about "rust" L_direct)]
-- twin: L_direct ==> L_split
-- guard P11.oI.values
#guard (cand oI).map fourValues == some [some 0, some 1, some 0, some 0]
-- twin: some 1, ==> some 3,
-- guard P11.oI.operations
#guard (cand oI).map operationsBound == some true
-- twin: true ==> false

/-! ### P11, proofs: `toCandidate_spec` and `toCandidate_values` instantiated -/

theorem P11_spec_oD {cs : List Assurance.Claim} {c : Candidate}
    (hc : oD.toCandidate R0 bT cs "scale" = some c) :
    ∃ (h : Fit needTrial oD.chosen) (code : Code),
      oD.fit = .fits h ∧ oD.plan? = some ⟨oD.chosen, h⟩ ∧
      Plan.code? ⟨oD.chosen, h⟩ oD.lowering "scale" = .ok code ∧
      c.name = oD.chosen.name ∧ c.subject = subject oD.chosen.site code.print ∧
      c.values = oD.values ∧ c.claims = cs ∧
      c.own = [Plan.claimRequirement R0 ⟨oD.chosen, h⟩ oD.lowering bT code] :=
  Offer.toCandidate_spec hc

theorem P11_spec_oS {cs : List Assurance.Claim} {c : Candidate}
    (hc : oS.toCandidate R0 bT cs "scale" = some c) :
    ∃ (h : Fit needTrial oS.chosen) (code : Code),
      oS.fit = .fits h ∧ oS.plan? = some ⟨oS.chosen, h⟩ ∧
      Plan.code? ⟨oS.chosen, h⟩ oS.lowering "scale" = .ok code ∧
      c.name = oS.chosen.name ∧ c.subject = subject oS.chosen.site code.print ∧
      c.values = oS.values ∧ c.claims = cs ∧
      c.own = [Plan.claimRequirement R0 ⟨oS.chosen, h⟩ oS.lowering bT code] :=
  Offer.toCandidate_spec hc

theorem P11_spec_oF {cs : List Assurance.Claim} {c : Candidate}
    (hc : oF.toCandidate R0 bT cs "scale" = some c) :
    ∃ (h : Fit needTrial oF.chosen) (code : Code),
      oF.fit = .fits h ∧ oF.plan? = some ⟨oF.chosen, h⟩ ∧
      Plan.code? ⟨oF.chosen, h⟩ oF.lowering "scale" = .ok code ∧
      c.name = oF.chosen.name ∧ c.subject = subject oF.chosen.site code.print ∧
      c.values = oF.values ∧ c.claims = cs ∧
      c.own = [Plan.claimRequirement R0 ⟨oF.chosen, h⟩ oF.lowering bT code] :=
  Offer.toCandidate_spec hc

theorem P11_spec_oI {cs : List Assurance.Claim} {c : Candidate}
    (hc : oI.toCandidate R0 bT cs "scale" = some c) :
    ∃ (h : Fit needTrial oI.chosen) (code : Code),
      oI.fit = .fits h ∧ oI.plan? = some ⟨oI.chosen, h⟩ ∧
      Plan.code? ⟨oI.chosen, h⟩ oI.lowering "scale" = .ok code ∧
      c.name = oI.chosen.name ∧ c.subject = subject oI.chosen.site code.print ∧
      c.values = oI.values ∧ c.claims = cs ∧
      c.own = [Plan.claimRequirement R0 ⟨oI.chosen, h⟩ oI.lowering bT code] :=
  Offer.toCandidate_spec hc

theorem P11_values_oD {cs : List Assurance.Claim} {c : Candidate}
    (hc : oD.toCandidate R0 bT cs "scale" = some c) :
    ∃ (program : Ir.Program) (code : Code),
      oD.program? = .ok program ∧
      c.values = (Metrics.maxError, errorBound oD.chosen.accuracy) ::
        costValues (Backend.Program.staticCost program) ∧
      c.subject = subject oD.chosen.site code.print ∧
      match code with
      | .rust f => program.toRust? "scale" = .ok f
      | .wgsl f => program.toWgsl? "scale" = .ok f :=
  Offer.toCandidate_values hc

theorem P11_values_oS {cs : List Assurance.Claim} {c : Candidate}
    (hc : oS.toCandidate R0 bT cs "scale" = some c) :
    ∃ (program : Ir.Program) (code : Code),
      oS.program? = .ok program ∧
      c.values = (Metrics.maxError, errorBound oS.chosen.accuracy) ::
        costValues (Backend.Program.staticCost program) ∧
      c.subject = subject oS.chosen.site code.print ∧
      match code with
      | .rust f => program.toRust? "scale" = .ok f
      | .wgsl f => program.toWgsl? "scale" = .ok f :=
  Offer.toCandidate_values hc

theorem P11_values_oF {cs : List Assurance.Claim} {c : Candidate}
    (hc : oF.toCandidate R0 bT cs "scale" = some c) :
    ∃ (program : Ir.Program) (code : Code),
      oF.program? = .ok program ∧
      c.values = (Metrics.maxError, errorBound oF.chosen.accuracy) ::
        costValues (Backend.Program.staticCost program) ∧
      c.subject = subject oF.chosen.site code.print ∧
      match code with
      | .rust f => program.toRust? "scale" = .ok f
      | .wgsl f => program.toWgsl? "scale" = .ok f :=
  Offer.toCandidate_values hc

theorem P11_values_oI {cs : List Assurance.Claim} {c : Candidate}
    (hc : oI.toCandidate R0 bT cs "scale" = some c) :
    ∃ (program : Ir.Program) (code : Code),
      oI.program? = .ok program ∧
      c.values = (Metrics.maxError, errorBound oI.chosen.accuracy) ::
        costValues (Backend.Program.staticCost program) ∧
      c.subject = subject oI.chosen.site code.print ∧
      match code with
      | .rust f => program.toRust? "scale" = .ok f
      | .wgsl f => program.toWgsl? "scale" = .ok f :=
  Offer.toCandidate_values hc

/-! ## P12: an unfit offer gives no candidate -/

theorem P12_oDfull (cs : List Assurance.Claim) :
    oDfull.toCandidate R0 boundsFull cs "scale" = none := rfl
theorem P12_oFexact (cs : List Assurance.Claim) :
    oFexact.toCandidate R0 bExact cs "scale" = none := rfl
theorem P12_oFrust (cs : List Assurance.Claim) :
    oFrust.toCandidate R0 bRust cs "scale" = none := rfl

/-! ## P13: another realization's claim is never counted -/

/-- What `oI` asks of its own evidence, written from the literal. -/
def ownI : Assurance.Requirement := ownReq "scale.split.realizes" (about "rust" L_direct)
def ownD : Assurance.Requirement := ownReq "scale.direct.realizes" (about "rust" L_direct)
def ownS : Assurance.Requirement := ownReq "scale.split.realizes" (about "rust" L_split)

-- guard P13.a.alone
#guard selectWith p0 QA (derive R0 [K2] [oI]) ==
  { profile := some [], considered := ["impostor"],
    excluded := [("impostor", [.unmetAssurance [ownI]])], comparison := [],
    decision := .refused : Record }
-- twin: decision := .refused ==> decision := .chosen "impostor" none

-- guard P13.a.beside
#guard selectWith p0 QA (derive R0 [K2] [oI, oS]) ==
  { profile := some [], considered := ["impostor", "split"],
    excluded := [("impostor", [.unmetAssurance [ownI]])], comparison := [],
    decision := .chosen "split" none : Record }
-- twin: .chosen "split" none ==> .chosen "impostor" none

-- guard P13.b
#guard selectWith p0 QA (derive R0 [K6] [oD, oS]) ==
  { profile := some [], considered := ["direct", "split"],
    excluded := [("direct", [.unmetAssurance [ownD]]), ("split", [.unmetAssurance [ownS]])],
    comparison := [], decision := .refused : Record }
-- twin: decision := .refused ==> decision := .chosen "direct" none

-- guard P13.c.Kh
#guard (selectWith p0 QA (derive R0 [Kh] [oI])).decision == .refused
-- twin: .refused ==> .chosen "impostor" none

/-- P13(c): `Offer.foreign_claim_unused` with `o' = oH`, another model under the claim id of
`split`, for every code `code'` of it and every list of claims about it. -/
theorem P13c_foreign {cs : List Assurance.Claim} {code' : Code} {c : Candidate}
    {ks : List Candidate} (hc : oI.toCandidate R0 bT cs "scale" = some c) (hk : c ∈ ks)
    (hs : subject oH.chosen.site code'.print ≠ c.subject)
    (h : ∀ k ∈ cs, k.id = oH.chosen.claim → k.subject = some (subject oH.chosen.site code'.print)) :
    (∀ d, (selectWith p0 QA ks).decision ≠ .chosen c.name d) ∧
      ∀ names, (selectWith p0 QA ks).decision ≠ .tieBroken c.name names :=
  Offer.foreign_claim_unused (o' := oH) hc hk rfl hs h

/-! ## P14: control of P13, the id is a convention -/

-- guard P14
#guard selectWith p0 QA (derive R0 [K5] [oI]) ==
  { profile := some [], considered := ["impostor"], excluded := [], comparison := [],
    decision := .chosen "impostor" none : Record }
-- twin: .chosen "impostor" none ==> .refused

/-! ## P15: ablation, a subject written by hand -/

/-- A hand-written twin of `oI` with the subject of `split` written by hand and no `own`. -/
def twinI : Candidate :=
  { name := "impostor", subject := about "rust" L_split, values := valuesD, claims := [K2] }

-- guard P15
#guard (selectWith (Pown "scale.split.realizes") QA [twinI]).decision == .chosen "impostor" none
-- twin: .chosen "impostor" none ==> .refused

/-! ## P18-O: a chosen impostor has its own evidence (proof) -/

theorem P18_chosen_supported {cs : List Assurance.Claim} {p : Assurance.Profile}
    {q : Quality.Requirement} {n : String} {d : Option Metric}
    (hd : (selectWith p q ([oI, oS].filterMap (Offer.toCandidate R0 bT cs "scale"))).decision =
      .chosen n d) :
    ∃ o ∈ [oI, oS], ∃ (h : Fit needTrial o.chosen) (code : Code),
      o.chosen.name = n ∧ Plan.code? ⟨o.chosen, h⟩ o.lowering "scale" = .ok code ∧
      ∃ k ∈ cs, (Plan.claimRequirement R0 ⟨o.chosen, h⟩ o.lowering bT code).Supports k ∧
        R0.evidence.toStatus ≤ k.status ∧ k.carried = [] :=
  Offer.chosen_supported hd

end OfferTrial
