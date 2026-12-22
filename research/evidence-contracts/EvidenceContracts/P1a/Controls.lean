import EvidenceContracts.P1a.Fixtures

/-!
# P1-a: the properties on their fixtures, for S and for N, and the counterexamples

Each result is a theorem: an admission is built by `admitM_of` / `admitN_of`, a refusal by
`not_admitM_of` / `not_admitN_of`, both from a Boolean the kernel computes. The general theorems
are in `S.lean` and `N.lean`; the mutants are in `Mutants.lean`.
-/

namespace EvidenceContracts.P1

open Evident.Computation Evident.Verification Evidentc Evidentc.Realization RealizationEvidence
open Evidentc.Realization.Examples

variable {α : Type} {m : α → Nat} {I : Interface α}

theorem admitM_of {es : List (MEvid m I)} {r : EContract m I} {lv : Level} {a : MethodAsk}
    {e : MEvid m I} (he : e ∈ es) (hh : e.contract.handle = r.handle)
    (hc : e.contract.conv = r.conv)
    (hb : (userEnvOk r && admitRB .real (es.map MEvid.toRec) r lv a e.toRec) = true) :
    AdmitM es r lv a :=
  admitR_of (List.mem_map.2 ⟨e, he, rfl⟩) hh hc hb

theorem not_admitM_of {es : List (MEvid m I)} {r : EContract m I} {lv : Level} {a : MethodAsk}
    (h : (!userEnvOk r || (es.map MEvid.toRec).all fun e =>
      !admitRB .real (es.map MEvid.toRec) r lv a e) = true) : ¬ AdmitM es r lv a :=
  not_admitR_of h

/-! ## Q2: the method is required (P0's KSAMP as the fixture) -/

/-- Exhaustive runs only, with the uniform distribution accepted, so that only the tag refuses. -/
def aQ2 : MethodAsk := { aExhOnly with params := { dists := ["uniform"] } }

theorem Q2_S : ¬ AdmitM [smE 0 65535] (rq 0 65535) .tested aQ2 :=
  not_admitM_of (by decide +kernel)

theorem Q2_N : ¬ AdmitN [smN] (rq 0 65535) .tested aQ2 := not_admitN_of (by decide +kernel)

/-! ## Q3: upward closure (P0's R1 data) -/

theorem Q3_S : AdmitM [r1E] r1Req .tested aExh :=
  admitM_of (List.mem_singleton.2 rfl) rfl rfl (by decide +kernel)

def r1N : NEvid scale W :=
  nE (ct hSplit (.within 2) 0 maxW) (.proof "split.realizes") .proven wfW
    (hs := fun _ => split_holds _ rfl _ _)

theorem Q3_N : AdmitN [r1N] r1Req .tested aExh :=
  admitN_of (List.mem_singleton.2 rfl) rfl rfl (by decide +kernel)

/-! ## Q4: a sampled range is not narrowed; Q5: an exhaustive one is -/

theorem Q4_S : ¬ AdmitM [smE 0 maxW] (rq 0 9) .tested aSmp := not_admitM_of (by decide +kernel)

/-- The control of Q4: over the range as written, the same record is admitted. -/
theorem Q4_S_ctrl : AdmitM [smE 0 maxW] (rq 0 maxW) .tested aSmp :=
  admitM_of (List.mem_singleton.2 rfl) rfl rfl (by decide +kernel)

def smNmax : NEvid scale W := nE (ct hFixed (.within 2) 0 maxW (envS 0 maxW)) smp .tested wfW

theorem Q4_N : ¬ AdmitN [smNmax] (rq 0 9) .tested aSmp := not_admitN_of (by decide +kernel)

theorem Q4_N_ctrl : AdmitN [smNmax] (rq 0 maxW) .tested aSmp :=
  admitN_of (List.mem_singleton.2 rfl) rfl rfl (by decide +kernel)

/-- The route of review S3 is closed: a user who lists the record's own range token is refused
before any check (`userEnvOk`). -/
theorem KRES_S :
    ¬ AdmitM [smE 0 maxW] (rq 0 9 (env := uEnv ++ [rangeToken ["x"] [⟨0, maxW⟩]])) .tested aSmp :=
  not_admitM_of (by decide +kernel)

theorem Q5_S : AdmitM [exE 0 65535] (rq 0 9) .tested aExh :=
  admitM_of (List.mem_singleton.2 rfl) rfl rfl (by decide +kernel)

theorem Q5_N : AdmitN [exN 0 65535] (rq 0 9) .tested aExh :=
  admitN_of (List.mem_singleton.2 rfl) rfl rfl (by decide +kernel)

/-! ## Q6: a counterexample crosses methods (P0's KREF data) -/

/-- **Q6 on KREF's data**, at every level and for every method ask, from the general `Q6_S`. -/
theorem Q6_S_kref (lv : Level) (a : MethodAsk) :
    ¬ AdmitM [exE 65536 100000, cxE 93624] (rq 65536 100000) lv a :=
  Q6_S (c := cxE 93624) (w := [93624]) (by simp) rfl rfl rfl rfl (by decide +kernel)
    (by cases lv <;> decide +kernel)

/-- The control of Q6: the witness alone is admitted. -/
theorem Q6_S_ctrl : AdmitM [exE 65536 100000] (rq 65536 100000) .tested aExh :=
  admitM_of (List.mem_singleton.2 rfl) rfl rfl (by decide +kernel)

/-- N's counterexample record: the issuer writes `refuted`. -/
def cxN : NEvid scale W :=
  nE (ct hFixed (.within 2) 93624 93624 (envS 93624 93624)) smp .refuted wfW
    (o := .counterexample [93624])

theorem Q6_N_kref : ¬ AdmitN [exN 65536 100000, cxN] (rq 65536 100000) .tested aExh :=
  not_admitN_of (by decide +kernel)

/-- KREF2 under S: the same refusal at `exact` (accuracy is not in `cidR`). -/
theorem KREF2_S (lv : Level) (a : MethodAsk) :
    ¬ AdmitM [exE 65536 100000 (acc := .exact), cxE 93624] (rq 65536 100000 .exact) lv a :=
  Q6_S (c := cxE 93624) (w := [93624]) (by simp) rfl rfl rfl rfl (by decide +kernel)
    (by cases lv <;> decide +kernel)

/-- **CX10 (cost).** A `within 2` counterexample at 93624 refuses a `within 65536` ask over a range
containing it, although that contract is true (P0's `kref3_holds`): over-refusal. -/
theorem CX10_S : ¬ AdmitM [exE 65536 93624 (acc := .within 65536), cxE 93624]
      (rq 65536 93624 (.within 65536)) .tested aExh ∧
    (rq 65536 93624 (.within 65536)).Holds :=
  ⟨not_admitM_of (by decide +kernel), kref3_holds⟩

/-! ## Q7: evidence of another method is harmless in S, not in N (CX2) -/

theorem Q7_S : AdmitM [exE 0 65535] (rq 0 65535) .tested aExhOnly ∧
    AdmitM [smE 0 65535, exE 0 65535] (rq 0 65535) .tested aExhOnly :=
  ⟨admitM_of (List.mem_singleton.2 rfl) rfl rfl (by decide +kernel),
    admitM_of (e := exE 0 65535) (by simp) rfl rfl (by decide +kernel)⟩

/-- **Q7 fails for N** at `tested`: the sampled record shares the witness's id and range, and
carries a method token the compiled ask does not allow, so it defeats the witness (F1). -/
theorem Q7_N_fails : AdmitN [exN 0 65535] (rq 0 65535) .tested aExhOnly ∧
    ¬ AdmitN [smN, exN 0 65535] (rq 0 65535) .tested aExhOnly :=
  ⟨admitN_of (List.mem_singleton.2 rfl) rfl rfl (by decide +kernel),
    not_admitN_of (by decide +kernel)⟩

/-- **CX2 (N).** A proof record and a sampled record of one contract over one range: the `proven`
ask is refused in either order. In S the same records are admitted. -/
theorem CX2_N : ¬ AdmitN [pfN, smN] (rq 0 65535 (env := [])) .proven aProof ∧
    ¬ AdmitN [smN, pfN] (rq 0 65535 (env := [])) .proven aProof :=
  ⟨not_admitN_of (by decide +kernel), not_admitN_of (by decide +kernel)⟩

theorem CX2_N_ctrl : AdmitN [pfN] (rq 0 65535 (env := [])) .proven aProof :=
  admitN_of (List.mem_singleton.2 rfl) rfl rfl (by decide +kernel)

theorem CX2_S : AdmitM [pfE, smE 0 65535] (rq 0 65535 (env := [])) .proven aProof ∧
    AdmitM [smE 0 65535, pfE] (rq 0 65535 (env := [])) .proven aProof :=
  ⟨admitM_of (e := pfE) (by simp) rfl rfl (by decide +kernel),
    admitM_of (e := pfE) (by simp) rfl rfl (by decide +kernel)⟩

/-! ## Q7′ (E7′): the same method in another environment defeats the witness (CX9) -/

theorem CX9_S : AdmitM [exE 65536 93623] (rq 65536 93623) .tested aExh ∧
    ¬ AdmitM [exE 65536 93623 envEb, exE 65536 93623] (rq 65536 93623) .tested aExh :=
  ⟨admitM_of (List.mem_singleton.2 rfl) rfl rfl (by decide +kernel),
    not_admitM_of (by decide +kernel)⟩

theorem CX9_N : AdmitN [exN 65536 93623] (rq 65536 93623) .tested aExh ∧
    ¬ AdmitN [exN 65536 93623 envEb, exN 65536 93623] (rq 65536 93623) .tested aExh :=
  ⟨admitN_of (List.mem_singleton.2 rfl) rfl rfl (by decide +kernel),
    not_admitN_of (by decide +kernel)⟩

/-! ## Q11b on RE's kernel enumeration -/

theorem Q11b_e2a : AdmitM [e2aE] cE2a .proven aProof :=
  admitM_of (List.mem_singleton.2 rfl) rfl rfl (by decide +kernel)

/-- The same admission is P0's `Admit`, by the general `Q11b`. -/
theorem Q11b_e2a_admit : Admit [e2aE.toEvid] cE2a .proven :=
  (Q11b (es := [e2aE]) (fun e he => by rw [List.mem_singleton.1 he]; rfl) (by decide +kernel)).1
    Q11b_e2a

/-! ## Q13 fails for N (CX11) -/

/-- **CX11.** An N record whose run found a counterexample at 93624, written `tested` by the
issuer, is admitted at `tested` over that point. -/
theorem CX11_N : AdmitN [exN 93624 93624 (o := .counterexample [93624])] (rq 93624 93624)
    .tested aExh :=
  admitN_of (List.mem_singleton.2 rfl) rfl rfl (by decide +kernel)

/-! ## CX12: a proof record under a sampled-only ask in N -/

/-- **CX12, as built.** The registered `AdmitN` reads `closed`, so N refuses the proof record for
a sampled-only ask; the product calls alone would admit it. -/
theorem CX12_N : ¬ AdmitN [pfN] (rq 0 65535 (env := [])) .tested aSmpOnly ∧
    Admit [pfN.toEvid] (compileN (rq 0 65535 (env := [])) .tested aSmpOnly pfN.toRec) .tested :=
  ⟨not_admitN_of (by decide +kernel), admit_one rfl rfl (by decide +kernel)⟩

/-! ## P0's controls and reuse cases under the exhaustive method -/

theorem K1_S : ¬ AdmitM [exE 0 65535] (rq 0 65535 .exact) .tested aExh :=
  not_admitM_of (by decide +kernel)
theorem K3_S : ¬ AdmitM [exE 0 65535 (ed := edDirect)] (rq 0 65535) .tested aExh :=
  not_admitM_of (by decide +kernel)
theorem K4_S : ¬ AdmitM [exE 0 65535] (rq 0 93623) .tested aExh :=
  not_admitM_of (by decide +kernel)
theorem K7_S : ¬ AdmitM [exE 0 65535 envEb] (rq 0 65535) .tested aExh :=
  not_admitM_of (by decide +kernel)

theorem K1_N : ¬ AdmitN [exN 0 65535] (rq 0 65535 .exact) .tested aExh :=
  not_admitN_of (by decide +kernel)
theorem K4_N : ¬ AdmitN [exN 0 65535] (rq 0 93623) .tested aExh :=
  not_admitN_of (by decide +kernel)
theorem K7_N : ¬ AdmitN [exN 0 65535 envEb] (rq 0 65535) .tested aExh :=
  not_admitN_of (by decide +kernel)

/-- R3 under the exhaustive tag: sound narrowing. -/
theorem R3_S_exh : AdmitM [exE 0 93623] (rq 65536 93623) .tested aExh :=
  admitM_of (List.mem_singleton.2 rfl) rfl rfl (by decide +kernel)

def r3pfE : MEvid scale W :=
  mE (ct hFixed (.within 2) 0 93623) (.proof "fixedWide.realizes") wfW
    (hs := fun _ => fixedWide_holds (Int.le_refl _))

/-- R3 under the proof tag, at `proven`. -/
theorem R3_S_proof : AdmitM [r3pfE] (rq 65536 93623 (env := [])) .proven aProof :=
  admitM_of (List.mem_singleton.2 rfl) rfl rfl (by decide +kernel)

/-- R3 under the sampled tag is refused (Q4): intended. -/
theorem R3_S_smp : ¬ AdmitM [smE 0 93623] (rq 65536 93623) .tested aSmp :=
  not_admitM_of (by decide +kernel)

end EvidenceContracts.P1
