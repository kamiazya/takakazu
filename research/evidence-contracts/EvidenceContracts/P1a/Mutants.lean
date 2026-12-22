import EvidenceContracts.P1a.Controls

/-!
# P1-a: the mutants, one per property

The vacuity rules are those of `PREREG-P1-AMEND.md` §7.

- **Safety property:** the mutant admits a fixture that the real definition refuses.
- **Admission property:** the real definition admits the fixture and the mutant refuses it.
- **Not-constructible property:** under the mutant a term of the fixture's type exists, written
  explicitly; under the real definition `¬ ∃` is proved.

A mutant of a definition is a `Variant`. A mutant of an invariant is an `MRec` that no `MEvid` has.
-/

namespace EvidenceContracts.P1

open Evident.Computation Evident.Verification Evidentc Evidentc.Realization RealizationEvidence
open Evidentc.Realization.Examples

theorem admitR_one {v : Variant} {e : MRec scale W} {r : EContract scale W} {lv : Level}
    {a : MethodAsk} (hh : e.contract.handle = r.handle) (hc : e.contract.conv = r.conv)
    (hb : (userEnvOk r && admitRB v [e] r lv a e) = true) : AdmitR v [e] r lv a :=
  admitR_of (List.mem_singleton.2 rfl) hh hc hb

/-! ## MQ1a / MQ1b: Q1 -/

def c1a : EContract scale W := ct hFixed (.within 2) 0 65535 envE

/-- MQ1a's record: `toKind (exhaustiveRun _) ↦ .proof`, so an exhaustive run is `proven`. -/
def mq1a : MRec scale W := rawR c1a .proof (idOf c1a .exhaustiveRun) .proven exh

/-- Under the mutant the record is a valid P0 `Evid`: its contract is true. -/
def mq1aEvid : Evid scale W :=
  ⟨c1a, .proof, mq1a.claim, wfW, rfl, rfl, rfl, fun _ => rfl, (fun h => nomatch h),
    fun _ => fixed_holds (lo := 0) (hi := 65535) (by decide)⟩

/-- **MQ1a (structural falsifier).** Admitted at `proven`, and the witness's tag is not `proof`. -/
theorem MQ1a : AdmitR .real [mq1a] (rq 0 65535) .proven aExh ∧ mq1a.method.tag ≠ .proof :=
  ⟨admitR_one rfl rfl (by decide +kernel), by decide⟩

theorem MQ1a_unbuildable : ¬ ∃ e : MEvid scale W, e.toRec = mq1a := by
  rintro ⟨e, he⟩
  have hk : e.kind = .proof := congrArg MRec.kind he
  have hm : e.method = exh := congrArg MRec.method he
  have := e.kind_eq
  rw [hk, hm] at this
  cases this

def c1b : EContract scale W := ct hDirect .exact 0 maxW envE

/-- MQ1b's record: no `proven_kind`, no `kind_eq`; `direct` written `proven` on every word. -/
def mq1b : MRec scale W := rawR c1b .exhaustiveRun (idOf c1b .exhaustiveRun) .proven exh

theorem c1b_not_holds : ¬ c1b.Holds :=
  not_holds_at (4294967295 : BitVec 32) (within_word _ ⟨by decide +kernel, by decide +kernel⟩)
    (by show ¬ (_ = _); decide +kernel)

/-- **MQ1b (semantic falsifier, the one that counts).** Admitted at `proven`; Q1 fails on both
conjuncts. -/
theorem MQ1b : AdmitR .real [mq1b] (ct hDirect .exact 0 maxW uEnv) .proven aExh ∧
    mq1b.method.tag ≠ .proof ∧ ¬ mq1b.contract.Holds :=
  ⟨admitR_one rfl rfl (by decide +kernel), by decide, c1b_not_holds⟩

theorem MQ1b_unbuildable : ¬ ∃ e : MEvid scale W, e.toRec = mq1b := by
  rintro ⟨e, he⟩
  have hs : e.claim.status = .proven := congrArg (fun r => r.claim.status) he
  have hm : e.method = exh := congrArg MRec.method he
  have := e.kind_eq.symm.trans (e.proven_kind hs)
  rw [hm] at this
  cases this

/-! ## MQ2 / MQ3 / MQ4 / MQ5 -/

/-- **MQ2.** `accept := fun _ => true` admits the sampled record that Q2 refuses. -/
theorem MQ2 : AdmitM [smE 0 65535] (rq 0 65535) .tested { aQ2 with accept := fun _ => true } :=
  admitM_of (List.mem_singleton.2 rfl) rfl rfl (by decide +kernel)

theorem MQ2_N : AdmitN [smN] (rq 0 65535) .tested { aQ2 with accept := fun _ => true } :=
  admitN_of (List.mem_singleton.2 rfl) rfl rfl (by decide +kernel)

/-- **MQ3** (admission property). Exact tag equality refuses what Q3 admits. -/
theorem MQ3 : ¬ AdmitR { closure := false } [r1E.toRec] r1Req .tested aExh :=
  not_admitR_of (by decide +kernel)

/-- The sampled record without its range token (MQ4 drops `range_tok`). -/
def mq4 : MRec scale W :=
  rawR (ct hFixed (.within 2) 0 maxW ["env:a", toolCompiled, "method:sampled", "param:uniform/1000"])
    .sampledRun (idOf (ct hFixed (.within 2) 0 maxW) .sampled) .tested smp

/-- **MQ4 = CX4.** Without range tokens, a sampled record over every word is admitted for a
sampled ask over `[0, 9]`. -/
theorem MQ4 : AdmitR { rangeTok := false } [mq4] (rq 0 9) .tested aSmp :=
  admitR_one rfl rfl (by decide +kernel)

/-- MQ4 at the `Serves` level: the real compiled requirement's environment row refuses `smE`. -/
theorem MQ4_serves : servesKey (smE 0 maxW).contract.key
    (reqR .real (smE 0 maxW).toRec (rq 0 9) aSmp).key = false := by decide +kernel

/-- The exhaustive record carrying its range token (MQ5 gives `exhaustiveRun` an exact range). -/
def mq5 : MRec scale W :=
  rawR (ct hFixed (.within 2) 0 65535 (envE ++ [rangeToken ["x"] [⟨0, 65535⟩]])) .exhaustiveRun
    (idOf (ct hFixed (.within 2) 0 65535) .exhaustiveRun) .tested exh

/-- **MQ5** (admission property). The mutant refuses the narrowing that Q5 admits. -/
theorem MQ5 : ¬ AdmitR { exactR := fun _ => true } [mq5] (rq 0 9) .tested aExh :=
  not_admitR_of (by decide +kernel)

/-! ## MQ6 / MQ7 -/

/-- **MQ6 = CX3.** With the counterexample under its own tag only, KREF's exhaustive ask is
admitted. -/
theorem MQ6 : AdmitR { fan := false } [(exE 65536 100000).toRec, (cxE 93624).toRec]
    (rq 65536 100000) .tested aExh :=
  admitR_of (e := (exE 65536 100000).toRec) (by simp) rfl rfl (by decide +kernel)

/-- MQ7's records: `idOf` ignores the tag, as in N. -/
def mq7s : MRec scale W :=
  rawR (smE 0 65535).contract .sampledRun (cidR (smE 0 65535).contract.key) .tested smp
def mq7e : MRec scale W :=
  rawR (exE 0 65535).contract .exhaustiveRun (cidR (exE 0 65535).contract.key) .tested exh

/-- **MQ7.** Q7's fixture is refused under the mutant. -/
theorem MQ7 : ¬ AdmitR .real [mq7s, mq7e] (rq 0 65535) .tested aExhOnly :=
  not_admitR_of (by decide +kernel)

/-- MQ7's premises: under the mutant the witness alone is admitted, and the added sampled record
is not refuted and not accepted, so `MQ7` falsifies Q7's implication, not only its conclusion. -/
theorem MQ7_premise : AdmitR .real [mq7e] (rq 0 65535) .tested aExhOnly ∧
    mq7s.claim.status ≠ .refuted ∧ aExhOnly.closed mq7s.method = false :=
  ⟨admitR_of (List.mem_singleton.2 rfl) rfl rfl (by decide +kernel), by decide, by decide +kernel⟩

/-! ## MQ9 = CX6 -/

def c9 : EContract scale W := ct hFixed (.within 2) 0 65535 [toolCompiled, "method:exhaustiveRun"]

/-- A run that names no environment (MQ9 drops `run_env`). -/
def mq9 : MRec scale W := rawR c9 .exhaustiveRun (idOf c9 .exhaustiveRun) .tested exh

/-- **MQ9 = CX6** (not-constructible): the mutant's term exists and is admitted. -/
theorem MQ9 : AdmitR .real [mq9] (rq 0 65535 (env := [toolCompiled])) .tested aExh :=
  admitR_one rfl rfl (by decide +kernel)

theorem MQ9_unbuildable : ¬ ∃ e : MEvid scale W, e.toRec = mq9 := by
  rintro ⟨e, he⟩
  have hm : e.method = exh := congrArg MRec.method he
  have henv : e.contract.env = [toolCompiled, "method:exhaustiveRun"] :=
    congrArg (fun r => r.contract.env) he
  have := e.run_env (by rw [hm]; rfl)
  rw [henv] at this
  revert this
  decide +kernel

/-! ## MQ10 / CX7 -/

def es10 : List (MEvid scale W) := [exE 65536 100000, cxE 93624]
def es10del : List (MEvid scale W) := [exE 65536 100000]

/-- **MQ10.** After the counterexample is deleted, the issuer's inventory refuses the ask and an
inventory the consumer computes from the received list admits it. -/
theorem MQ10 :
    completeB (issueInventory es10) es10del (rq 65536 100000) .tested aExh (exE 65536 100000) =
      false ∧
    completeB (issueInventory es10del) es10del (rq 65536 100000) .tested aExh
      (exE 65536 100000) = true := by
  decide +kernel

/-- An inventory over the witness's tag id only (CX7). -/
def tagOnlyInv (es : List (MEvid scale W)) : Assurance.ClaimInventory :=
  fun id subj => if id = (exE 65536 100000).claim.id then (issueInventory es) id subj else 0

/-- **CX7.** For an ask of the sampled tag, the inventory that counts only the exhaustive witness's
id does not see that the counterexample was deleted: it reports the sampled id as complete at 0. -/
theorem CX7 : tagOnlyInv es10 (cxE 93624).claim.id (some fixedSubject) = 0 ∧
    issueInventory es10 (cxE 93624).claim.id (some fixedSubject) ≠ 0 := by
  decide +kernel

/-! ## MQ11b -/

def tagMQ11b : Method → Tag
  | .kernelEnumeration _ => .exhaustiveRun
  | μ => μ.tag

/-- **MQ11b** (admission property). The kernel enumeration that Q11b admits at `proven` is
refused once it is tagged as an exhaustive run. -/
theorem MQ11b : ¬ AdmitR { tag := tagMQ11b } [e2aE.toRec] cE2a .proven aProof :=
  not_admitR_of (by decide +kernel)

/-! ## MQ12: a judgement that reads the status directly -/

/-- The mutant of Q12: the level decided by comparing the claim's status. -/
def AdmitBad (es : List (MEvid scale W)) (r : EContract scale W) (lv : Level) (a : MethodAsk) :
    Prop :=
  ∃ e ∈ es, a.closed e.method = true ∧ Serves e.contract (reqR .real e.toRec r a) ∧
    lv.toStatus ≤ e.claim.status

/-- **MQ12.** The mutant admits KREF, which `AdmitM` refuses (`Q6_S_kref`). -/
theorem MQ12 : AdmitBad es10 (rq 65536 100000) .tested aExh ∧
    ¬ AdmitM es10 (rq 65536 100000) .tested aExh :=
  ⟨⟨exE 65536 100000, by simp [es10], by decide +kernel, ⟨rfl, rfl, by decide +kernel⟩,
    by decide +kernel⟩, Q6_S_kref .tested aExh⟩

/-! ## MQ13 -/

def c13 : EContract scale W := ct hFixed (.within 2) 93624 93624 envE

/-- A run with a counterexample, written `tested` (MQ13 drops `status_eq`). -/
def mq13 : MRec scale W :=
  rawR c13 .exhaustiveRun (idOf c13 .exhaustiveRun) .tested exh (o := .counterexample [93624])

/-- **MQ13.** Under the mutant the record is admitted at `tested` over its point. -/
theorem MQ13 : AdmitR .real [mq13] (rq 93624 93624) .tested aExh :=
  admitR_one rfl rfl (by decide +kernel)

theorem MQ13_unbuildable : ¬ ∃ e : MEvid scale W, e.toRec = mq13 := by
  rintro ⟨e, he⟩
  have ho : e.outcome = .counterexample [93624] := congrArg MRec.outcome he
  have hs : e.claim.status = .tested := congrArg (fun r => r.claim.status) he
  rw [Q13a e ho] at hs
  cases hs

end EvidenceContracts.P1
