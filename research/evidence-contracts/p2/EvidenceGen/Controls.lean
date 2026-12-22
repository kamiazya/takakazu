import EvidenceGen.Fixtures

/-!
# The properties of P2, their fixtures and one mutant each

Labels: a `theorem` is [proof]; a `#guard` is [eval] (run by Lean's evaluator at elaboration:
the printer `Code.print` is evaluated there and not by the kernel). Every positive is split as
registered (amendment §5): a kernel-checked generation `genCode … = .ok c₀`, a theorem conditional
on the one printer equation, and a `#guard` that discharges that equation.
-/

namespace EvidenceGen

open Evident.Computation Evident.Verification Evidentc Evidentc.Realization
open RealizationEvidence EvidenceContracts Evidentc.Realization.Examples

/-! ## Generation, kernel-checked (the half of every positive that needs no printer) -/

theorem gen_fixed_wgsl : ∃ f, genCode .wgsl fixedModel "scale" = .ok (.wgsl f) := ⟨_, rfl⟩
theorem gen_fixed_wgsl2 : ∃ f, genCode .wgsl fixedModel "scale2" = .ok (.wgsl f) := ⟨_, rfl⟩
theorem gen_direct_rust : ∃ f, genCode .rust directModel "scale" = .ok (.rust f) := ⟨_, rfl⟩
theorem gen_split_wgsl : ∃ f, genCode .wgsl splitModel "scale" = .ok (.wgsl f) := ⟨_, rfl⟩

theorem lv_tp : (Level.tested == Level.proven) = false := rfl
theorem lv_pp : (Level.proven == Level.proven) = true := rfl

theorem fixedModel_params : fixedModel.params = ["x"] := rfl
theorem directModel_params : directModel.params = ["x"] := rfl

-- The printer equations [eval].
#guard (match genCode .wgsl fixedModel "scale" with
  | .ok c => c.print == fixedWgsl
  | .error _ => false)
#guard (match genCode .rust directModel "scale" with
  | .ok c => c.print == directRust
  | .error _ => false)
#guard (match genCode .wgsl fixedModel "scale2" with
  | .ok c => c.print != fixedWgsl
  | .error _ => false)
#guard (match genCode .wgsl splitModel "scale" with
  | .ok c => c.print != fixedWgsl
  | .error _ => false)

/-- A C′ check passes when the gate passes and `emit`'s four conditions hold. -/
theorem TPlan.check_of {α : Type} {m : α → Nat} {need : Need Site α}
    {conv : Convention need.interface} {impl : Impl' need.interface}
    {evs : List (Evid m need.interface)} {p : TPlan need conv impl evs} {want : Level}
    {available : List Site} {name : String} {code : Code} (hg : p.gate want = true)
    (hc : genCode impl.site p.lowering.model name = .ok code) (hs : impl.site ∈ available)
    (hp : impl.subject = subject impl.site code.print) (hw : p.link.params = p.lowering.model.params) :
    p.check want available name = .ok code := by
  unfold TPlan.check
  rw [if_pos hg]
  exact emit_of hc hs hp hw

/-! ## P2-1. G2 and G3 are the same on every route -/

/-- The four routes' G2∘G3, each by `genCode_computes`/`emit_computes` (Core, Routes). Stated
together: from a returned code, the code computes the implementation, whatever the level. -/
theorem P2_1_routes :
    (∀ {f}, pT2.toWgsl? .tested [.wgsl] "scale" = .ok f → Computes wordConvention fixedImpl (.wgsl f)) ∧
    (∀ {code}, sT1.check .tested [.wgsl] (bound maxErrorObserved 1) "scale" = .ok code →
      Computes wordConvention fixedImpl code) ∧
    (∀ {code}, planApprox.code? fixedLowering "scale" = .ok code →
      Computes wordConvention fixedImpl code) :=
  ⟨fun h => TPlan.toWgsl?_computes h, fun h => SPlan.check_computes h,
    fun h => product_code?_computes h⟩

/-- **P2-1, real type.** No lowering of `fixedImpl` has `directModel` or `splitModel` as its model:
they differ from `fixedImpl` at 93624. -/
theorem P2_1_no_lowering :
    (¬ ∃ l : ImplLowering wordConvention fixedImpl, l.model = directModel) ∧
    (¬ ∃ l : ImplLowering wordConvention fixedImpl, l.model = splitModel) :=
  ⟨no_lowering_of (ImplLowering.ofProduct directLowering).agrees (93624 : BitVec 32)
      (show @Ne (BitVec 32) (directImpl 93624) (fixedImpl 93624) by decide +kernel),
   no_lowering_of (ImplLowering.ofProduct splitLowering).agrees (93624 : BitVec 32)
      (show @Ne (BitVec 32) (splitImpl 93624) (fixedImpl 93624) by decide +kernel)⟩

/-- Mutant M1: a lowering without `agrees`. -/
structure ImplLoweringM {α : Type} {I : Interface α} (conv : Convention I) where
  model : Frontend.Model
  arity : ∀ x, (conv.args x).length = model.params.length

structure TPlanM {α : Type} {m : α → Nat} (need : Need Site α) (conv : Convention need.interface)
    (impl : Impl' need.interface) (evs : List (Evid m need.interface)) where
  link : LinkE need conv impl evs
  site : need.sites impl.site = true
  lowering : ImplLoweringM conv

def TPlanM.check {α : Type} {m : α → Nat} {need : Need Site α} {conv : Convention need.interface}
    {impl : Impl' need.interface} {evs : List (Evid m need.interface)} (want : Level)
    (available : List Site) (p : TPlanM need conv impl evs) (name : String) :
    Except (List TRefusal) Code :=
  if want.satisfiedBy p.link.level.toStatus then
    emit available impl.site p.lowering.model impl.subject p.link.params name
  else .error [.levelUnmet want]

/-- M1's plan: `implDF` (fixed's function, direct's text), admitted at tested on `kDF`, with
`directModel` attached. -/
def mDF : TPlanM needSmall wordConvention implDF [kDF] := ⟨dfLink, rfl, ⟨directModel, fun _ => rfl⟩⟩

/-- Under M1, code generated from `directModel` does not compute `fixedImpl`, the function the
admitted record is about. -/
theorem M1_not_computes {name : String} {code : Code}
    (h : genCode .rust directModel name = .ok code) : ¬ Computes wordConvention fixedImpl code := by
  intro hf
  have hc := genCode_computes (ImplLowering.ofProduct directLowering) (site := .rust) (name := name) h
  obtain ⟨w1, e1, r1⟩ := hc (93624 : BitVec 32)
  obtain ⟨w2, e2, r2⟩ := hf (93624 : BitVec 32)
  rw [e1] at e2
  cases e2
  exact (show @Ne (BitVec 32) (directImpl 93624) (fixedImpl 93624) by decide +kernel)
    (r1.symm.trans r2)

/-- Under M1 the plan emits (given the printer equation). -/
theorem M1_emits {code : Code} (hc : genCode .rust directModel "scale" = .ok code)
    (hp : code.print = directRust) : mDF.check .tested [.rust] "scale" = .ok code := by
  show emit [.rust] implDF.site directModel implDF.subject ["x"] "scale" = .ok code
  exact emit_of hc (by decide) (by rw [hp]; rfl) rfl

#guard (match mDF.check .tested [.rust] "scale" with
  | .ok c => c.print == directRust
  | .error _ => false)

/-! ## P2-1b. The check does not read the level -/

/-- `pT1` (proven) and `pT2` (tested) give `emit` the same arguments: at `tested`, the same
result (N5: plain `rfl`). -/
theorem P2_1b_same (available : List Site) (name : String) :
    pT1.check .tested available name = pT2.check .tested available name := rfl

/-- Mutant M1b: the bindings skipped at a tested link. -/
def emitNoBind (available : List Site) (site : Site) (model : Frontend.Model) (name : String) :
    Except (List TRefusal) Code :=
  let siteR := if available.contains site then [] else [TRefusal.product (.siteUnavailable site)]
  match genCode site model name with
  | .error r => .error (siteR ++ [.product r])
  | .ok code => match siteR with
    | [] => .ok code
    | rs => .error rs

def TPlan.checkM1b {α : Type} {m : α → Nat} {need : Need Site α}
    {conv : Convention need.interface} {impl : Impl' need.interface}
    {evs : List (Evid m need.interface)} (want : Level) (available : List Site)
    (p : TPlan need conv impl evs) (name : String) : Except (List TRefusal) Code :=
  if want.satisfiedBy p.link.level.toStatus then
    if p.link.level == .tested then emitNoBind available impl.site p.lowering.model name
    else emit available impl.site p.lowering.model impl.subject p.link.params name
  else .error [.levelUnmet want]

-- Real: `pT2` under "scale2" is refused (the text is not the record's); M1b emits it, and still
-- refuses the proven `pT1`: the mutant's result depends on the level.
#guard pT2.check .tested [.wgsl] "scale2" matches .error [.subjectMismatch]
#guard pT1.check .tested [.wgsl] "scale2" matches .error [.subjectMismatch]
#guard pT2.checkM1b .tested [.wgsl] "scale2" matches .ok _
#guard pT1.checkM1b .tested [.wgsl] "scale2" matches .error [.subjectMismatch]

/-! ## P2-2. A tested plan never yields G1, a `Realization` or a product `Plan` -/

theorem pT3_emits {f : Wgsl.U32FnDef} (hc : genCode .wgsl fixedModel "scale" = .ok (.wgsl f))
    (hp : (Code.wgsl f).print = fixedWgsl) : pT3.toWgsl? .tested [.wgsl] "scale" = .ok f := by
  have h := TPlan.check_of (p := pT3) (want := .tested) (available := [.wgsl]) rfl hc (by decide)
    (by rw [hp]; rfl) rfl
  exact (congrArg (fun r => r.bind codeWgsl?) h).trans rfl

#guard (match pT3.toWgsl? .tested [.wgsl] "scale" with
  | .ok f => f.print == fixedWgsl
  | .error _ => false)

theorem input93624 : needT3.space (BitVec.toNat (93624 : BitVec 32)) := by
  show 65536 ≤ (93624 : BitVec 32).toNat ∧ (93624 : BitVec 32).toNat ≤ 93624
  decide

/-- `fixedImpl` does not realize the need T3 that `pT3` was admitted for at tested. -/
theorem P2_2_not_realizes :
    ¬ Realizes scale BitVec.toNat BitVec.toNat needT3.space (.within 2) fixedImpl :=
  fun h => refuted_93624 (h.2 (93624 : BitVec 32) input93624)

/-- No product plan for T3 has `pT3`'s implementation. -/
theorem P2_2_no_plan : ¬ ∃ q : Plan scale needT3, q.chosen.impl = fixedImpl := by
  rintro ⟨q, hq⟩
  have hm := q.meets (93624 : BitVec 32) input93624
  rw [hq] at hm
  exact refuted_93624 hm

/-- Mutant M2: admission with the product's status conjuncts off admits the false T3 record at
proven; the real admission refuses it. -/
theorem P2_2_M2 :
    AdmitG Serves false false [kT3] rT3 .proven ∧ ¬ rT3.Holds ∧ ¬ Admit [kT3] rT3 .proven :=
  ⟨⟨kT3, List.mem_singleton.2 rfl, ⟨rfl, rfl, by decide +kernel⟩, fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩,
    not_holds_at (93624 : BitVec 32) (within_word _ ⟨by decide, by decide⟩) refuted_93624,
    not_admit_of (by decide +kernel)⟩

/-! The S2 twin -/

theorem sT3_selected : selectFor askT3 (bound maxErrorObserved 2) sT3.c = [] := by decide +kernel
theorem sT3_not_provenOk : sT3.provenOk = false := by decide +kernel

theorem sT3_emits {code : Code} (hc : genCode .wgsl fixedModel "scale" = .ok code)
    (hp : code.print = fixedWgsl) :
    sT3.check .tested [.wgsl] (bound maxErrorObserved 2) "scale" = .ok code := by
  unfold SPlan.check
  rw [sT3_selected]
  simp only [List.isEmpty_nil, ↓reduceIte, sT3_not_provenOk, lv_tp, Bool.false_and,
    Bool.false_eq_true]
  exact emit_of hc (by decide) (by rw [hp]; rfl) rfl

#guard (sT3.check .tested [.wgsl] (bound maxErrorObserved 2) "scale") matches .ok _

/-- And the S2 T3 plan is refused to a requester who asks proven. -/
theorem sT3_refused_proven (available : List Site) (name : String) :
    sT3.check .proven available (bound maxErrorObserved 2) name = .error [.levelUnmet .proven] := by
  unfold SPlan.check
  rw [sT3_selected]
  simp only [List.isEmpty_nil, ↓reduceIte, sT3_not_provenOk, lv_pp, Bool.not_false,
    Bool.and_true]

/-! ## P2-3. Replacing the implementation after the evidence breaks admission -/

/-- **`no_admit_mixed`.** For every level, convention name, parameters, bounds and allowed names,
`r5Evs` (all about `hFixed`) does not admit `implMixedC` (fixed's subject, split's function). -/
theorem no_admit_mixed (lv : Level) (cn : String) (ps : List String)
    (b : Bounds needT2 wordConvention) (al : List String) :
    ¬ Admit r5Evs (reqOfLink (m := scale) needT2 wordConvention implMixedC cn ps b al) lv :=
  not_admit_of_handle (by
    intro e he
    simp only [r5Evs, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> exact fixed_ne_mixed)

theorem no_tplan_mixed : TPlan needT2 wordConvention implMixedC r5Evs → False :=
  fun p => no_admit_mixed _ _ _ _ _ p.link.admit

/-- The old lowering is not one of the new function. -/
theorem P2_3_no_lowering : ¬ ∃ l : ImplLowering wordConvention splitImpl, l.model = fixedModel :=
  no_lowering_of (ImplLowering.ofProduct fixedLowering).agrees (93624 : BitVec 32)
    (show @Ne (BitVec 32) (fixedImpl 93624) (splitImpl 93624) by decide +kernel)

/-- A valued candidate of `hMixed` lists no evidence of `hFixed` (so none of `r5Evs`). -/
theorem P2_3_valued (v : Valued2 scale W) (hv : v.handle = hMixed) :
    ∀ e ∈ v.evidence, e.contract.handle ≠ hFixed := by
  intro e hm h
  have h' := (v.tied e hm).1
  rw [hv] at h'
  exact mixed_ne_fixed (h'.symm.trans h)

/-- Mutant M3: admission on the subject only admits `implMixedC` on `r5Evs`. -/
theorem P2_3_M3 :
    AdmitG (ServesM .handle) true true r5Evs
      (reqOfLink (m := scale) needT2 wordConvention implMixedC "word" ["x"] boundsT2 []) .tested :=
  ⟨r5T2, by simp [r5Evs], ⟨.inl rfl, .inr rfl, by decide +kernel⟩, fun _ => by decide +kernel,
    fun _ => by decide +kernel⟩

-- End to end under M3, for the fixture lowering (`splitModel` at WGSL): `emit` still refuses,
-- by the subject binding (split's WGSL text is not `fixedWgsl`).
#guard emit [.wgsl] .wgsl splitModel implMixedC.subject ["x"] "scale" matches .error [.subjectMismatch]

/-! ## P2-4. A mismatched IR or text is refused even when the accuracy is tested -/

-- (b) another name, another text: refused at tested and at proven alike (above, P2-1b).
-- (c) the link over `y`: never emits, at any level, under any name [proof]; the refusal [eval].
theorem P2_4_y (want : Level) (available : List Site) (name : String) (code : Code) :
    pY.check want available name ≠ .ok code := fun h =>
  absurd (emit_ok_params (TPlan.check_emit h)) (show ¬ (["y"] : List String) = ["x"] by decide)

#guard pY.check .tested [.wgsl] "scale" matches .error [.paramsMismatch]

/-- Mutant M4: `emit` without the subject binding. -/
def emitM4 (available : List Site) (site : Site) (model : Frontend.Model) (wantParams : List String)
    (name : String) : Except (List TRefusal) Code :=
  let siteR := if available.contains site then [] else [TRefusal.product (.siteUnavailable site)]
  match genCode site model name with
  | .error r => .error (siteR ++ [.product r])
  | .ok code =>
    match siteR ++ (if wantParams == model.params then [] else [TRefusal.paramsMismatch]) with
    | [] => .ok code
    | rs => .error rs

#guard emitM4 [.wgsl] .wgsl fixedModel ["x"] "scale2" matches .ok _

/-! ## P2-5. The proven path is preserved and embeds -/

/-- The embedded plan's generation is the product's, by `genCode_eq_product`. -/
theorem P2_5_same_generation (name : String) :
    genCode implFixedC.site pEmb.lowering.model name = planApprox.code? fixedLowering name :=
  (genCode_eq_product planApprox fixedLowering name).symm

/-- The embedded proven plan returns the product's code to a requester who asks proven. -/
theorem P2_5_embedding {code : Code} (hc : planApprox.code? fixedLowering "scale" = .ok code)
    (hp : code.print = fixedWgsl) : pEmb.check .proven [.wgsl] "scale" = .ok code :=
  TPlan.check_of rfl hc (by decide) (by rw [hp]; rfl) rfl

-- The same text as the product's `Plan.toWgsl?` [eval].
#guard (match pEmb.toWgsl? .proven [.wgsl] "scale",
    Plan.toWgsl? askProven claims [.wgsl] planApprox fixedLowering boundsApprox "scale" with
  | .ok f, .ok g => f.print == g.print && f.print == fixedWgsl
  | _, _ => false)

/-- G1 of the embedded plan: the product's conclusion. -/
theorem P2_5_meets {f : Wgsl.U32FnDef} (h : pEmb.toWgsl? .proven [.wgsl] "scale" = .ok f)
    (x : BitVec 32) (hx : needApprox.space x.toNat) :
    ∃ w, f.eval (wordConvention.args x) = some w ∧
      needApprox.accuracy.Holds (scale x.toNat) (wordConvention.read w).toNat :=
  TPlan.toWgsl?_meets_of_want_proven h x hx

/-- Mutant M5: generation that ignores the site. -/
def genCodeM (_site : Site) (model : Frontend.Model) (name : String) : Except Refusal Code :=
  genCode .rust model name

theorem P2_5_M5 : planApprox.code? fixedLowering "scale" ≠
    genCodeM planApprox.chosen.site fixedLowering.model "scale" := by
  obtain ⟨f, hf⟩ : ∃ f, planApprox.code? fixedLowering "scale" = .ok (.wgsl f) := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, genCodeM planApprox.chosen.site fixedLowering.model "scale" =
      .ok (.rust g) := ⟨_, rfl⟩
  rw [hf, hg]
  intro h
  cases h

/-! ## P2-6. G4 is about the emitted code, its convention, bounds and parameters -/

/-- The evidence behind `pT2`'s code (an instance of `TPlan.check_evidence`). -/
theorem P2_6_pT2 {code : Code} (h : pT2.check .tested [.wgsl] "scale" = .ok code) :
    ∃ e ∈ r5Evs, e.claim.subject = some (subject .wgsl code.print) ∧
      e.contract.conv = wordConvention ∧ e.contract.params = fixedModel.params ∧
      intervalsSub [⟨65536, 93623⟩] e.contract.range = true ∧
      Assurance.Status.tested ≤ e.claim.status ∧ e.contract.handle.run = fixedImpl := by
  obtain ⟨e, hm, -, hs, hc, hp, hr, hl, hrun⟩ := TPlan.check_evidence h
  exact ⟨e, hm, hs, hc, hp, hr, hl, hrun⟩

/-- Mutant M6: `emit` without the parameter binding. -/
def emitM6 (available : List Site) (site : Site) (model : Frontend.Model) (wantSubject : String)
    (name : String) : Except (List TRefusal) Code :=
  let siteR := if available.contains site then [] else [TRefusal.product (.siteUnavailable site)]
  match genCode site model name with
  | .error r => .error (siteR ++ [.product r])
  | .ok code =>
    match siteR ++ (if wantSubject == subject site code.print then [] else [TRefusal.subjectMismatch]) with
    | [] => .ok code
    | rs => .error rs

-- The `y` link emits under M6: its record's range names `y`, the function's parameter is `x`.
#guard emitM6 [.wgsl] implFixedC.site pY.lowering.model implFixedC.subject "scale" matches .ok _

/-! ## P2-7. The S2 route reaches code, and the regression stays refused -/

theorem sT1_selected : selectFor askT1 (bound maxErrorObserved 1) sT1.c = [] := by decide +kernel
theorem sT1_provenOk : sT1.provenOk = true := by decide +kernel

theorem sT1_emits {code : Code} (hc : genCode .wgsl fixedModel "scale" = .ok code)
    (hp : code.print = fixedWgsl) :
    sT1.check .proven [.wgsl] (bound maxErrorObserved 1) "scale" = .ok code := by
  unfold SPlan.check
  rw [sT1_selected]
  simp only [List.isEmpty_nil, ↓reduceIte, sT1_provenOk, lv_pp, Bool.not_true, Bool.and_false,
    Bool.false_eq_true]
  exact emit_of hc (by decide) (by rw [hp]; rfl) rfl

#guard (match sT1.toWgsl? .proven [.wgsl] (bound maxErrorObserved 1) "scale" with
  | .ok f => f.print == fixedWgsl
  | .error _ => false)

/-- **The K8 regression through S2.** `direct` for the full-word ask under a proven bound 0 is
refused by the selection, for every level, site list and name. -/
theorem P2_7_K8 (want : Level) (available : List Site) (name : String) :
    sK8.check want available (bound maxErrorProven' 0) name = .error [.excluded] := by
  have h : (selectFor askFull (bound maxErrorProven' 0) sK8.c).isEmpty = false := by
    show (selectFor askFull (bound maxErrorProven' 0) (m := scale) ⟨directV2, rfl⟩).isEmpty = false
    rw [K8_ask.1]
    rfl
  unfold SPlan.check
  rw [h]
  rfl

/-- Mutant M7: the S2 check over P0's `selectForM` (no range row in `usable`). -/
def SPlan.checkM7 {α : Type} {m : α → Nat} {a : SelAsk α} (want : Level) (available : List Site)
    (q : Quality.Requirement) (p : SPlan m a) (name : String) : Except (List TRefusal) Code :=
  if (selectForM a q p.c).isEmpty then
    if want == .proven && !p.provenOk then .error [.levelUnmet want]
    else emit available p.site p.lowering.model p.c.v.handle.subject a.params name
  else .error [.excluded]

-- Under M7, `direct` reaches code under "proven bound 0" for every word (at a tested request;
-- the level gate still refuses a proven request, since the real values have no proven bound).
#guard (sK8.checkM7 .tested [.rust] (bound maxErrorProven' 0) "scale") matches .ok _
#guard (sK8.checkM7 .proven [.rust] (bound maxErrorProven' 0) "scale") matches .error [.levelUnmet _]

/-! ## P2-8. One implementation, several pieces of evidence, one code -/

/-- T3 beside its refutation: refused at every level. -/
theorem P2_8_refused (lv : Level) :
    ¬ Admit evsT3R (reqOfLink (m := scale) needT3 wordConvention implFixedC "word" ["x"] boundsT3 [])
      lv := by
  cases lv <;> exact not_admit_of (by decide +kernel)

/-- Mutant M8: without the product's check over every claim, `kT3` admits T3 beside `krefR`. -/
theorem P2_8_M8 : AdmitG Serves true false evsT3R rT3 .tested :=
  ⟨kT3, by simp [evsT3R], ⟨rfl, rfl, by decide +kernel⟩, fun _ => by decide +kernel,
    fun h => absurd h (by decide)⟩

/-- `rT3` is the contract that `t3Link` requires (it is the term M2 and M8 are stated on). -/
theorem rT3_eq :
    rT3 = reqOfLink (m := scale) needT3 wordConvention implFixedC "word" ["x"] boundsT3 [] := rfl

/-- T3 beside its refutation at proven, for every convention name, parameters, bounds and allowed
names: neither record is proof-kind. -/
theorem P2_8_no_proven (cn : String) (ps : List String) (b : Bounds needT3 wordConvention)
    (al : List String) :
    ¬ Admit evsT3R (reqOfLink (m := scale) needT3 wordConvention implFixedC cn ps b al) .proven := by
  rintro ⟨e, he, -, hE, -⟩
  have h := hE rfl
  unfold eServesB Assurance.Requirement.serves at h
  -- The `good` conjunct: the ask's required status (`proven`) is below the claim's status.
  have hg := (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 h).2).1
  unfold goodFor at hg
  have hr := (Bool.and_eq_true_iff.1 hg).1
  simp only [evsT3R, List.mem_cons, List.not_mem_nil, or_false] at he
  -- `kT3` is `tested` and `krefR` is `refuted`; `proven.ble` of either reduces to `false`.
  rcases he with rfl | rfl
  · exact Bool.false_ne_true hr
  · exact Bool.false_ne_true hr

/-- **The amended P2-8 plan statement.** No `TPlan` for T3 on `evsT3R` exists at proven (any
fields), nor at any level with the registered fields. The tested level with other parameters,
bounds or allowed names is not covered (see the results, review response F3). -/
theorem no_tplan_T3R (p : TPlan needT3 wordConvention implFixedC evsT3R)
    (h : p.link.level = .proven ∨
      (p.link.convName = "word" ∧ p.link.params = ["x"] ∧ p.link.bounds = boundsT3 ∧
        p.link.allowed = [])) : False := by
  have ha := p.link.admit
  rcases h with hl | ⟨h1, h2, h3, h4⟩
  · rw [hl] at ha
    exact P2_8_no_proven _ _ _ _ ha
  · rw [h1, h2, h3, h4] at ha
    exact P2_8_refused _ ha

/-! ## Fidelity pins by type (review response F5) -/

/-- `product_code?_checked` has exactly the type of the product's `Plan.code?_checked`: this
fails to elaborate if the product's statement changes. -/
theorem product_code?_checked_pin : @product_code?_checked = @Plan.code?_checked := rfl

/-- The conclusion that the product's `Plan.toWgsl?_meets` gives, as one proposition. -/
def MeetsConcl {α : Type} (m : α → Nat) (need : Need Site α) (conv : Convention need.interface)
    (f : Wgsl.U32FnDef) : Prop :=
  ∀ x : need.interface.ρ, need.space (need.interface.readIn x) →
    ∃ w, f.eval (conv.args x) = some w ∧
      need.accuracy.Holds (m (need.interface.readIn x)) (need.interface.readOut (conv.read w))

-- The two pins below are `example`s, not theorems: they only have to elaborate, and as theorems
-- they would hide `.Holds` behind `MeetsConcl` from the accuracy audit
-- (`scripts/accuracy-hypotheses.sh`), which reads theorem statements as printed.

/-- The product's theorem has that conclusion (fails to elaborate if it changes). -/
example {α : Type} {m : α → Nat} {need : Need Site α}
    {conv : Convention need.interface} {req : Request} {claims : List Assurance.Claim}
    {available : List Site} {p : Plan m need} {l : Lowering conv p.chosen} {b : Bounds need conv}
    {name : String} {f : Wgsl.U32FnDef}
    (h : Plan.toWgsl? req claims available p l b name = .ok f) : MeetsConcl m need conv f :=
  fun x hx => Plan.toWgsl?_meets h x hx

/-- The C′ route's proven-link theorem has the same conclusion. -/
example {α : Type} {m : α → Nat} {need : Need Site α}
    {conv : Convention need.interface} {impl : Impl' need.interface}
    {evs : List (Evid m need.interface)} {p : TPlan need conv impl evs} {want : Level}
    {available : List Site} {name : String} {f : Wgsl.U32FnDef}
    (h : p.toWgsl? want available name = .ok f) (hl : p.link.level = .proven) :
    MeetsConcl m need conv f :=
  fun x hx => TPlan.toWgsl?_meets_of_proven h hl x hx

/-! ## P2-9. The requested-level gate -/

theorem P2_9_pT2 (available : List Site) (name : String) :
    pT2.check .proven available name = .error [.levelUnmet .proven] := rfl

/-- Mutant M9: the check without the gate. -/
def TPlan.checkM9 {α : Type} {m : α → Nat} {need : Need Site α}
    {conv : Convention need.interface} {impl : Impl' need.interface}
    {evs : List (Evid m need.interface)} (available : List Site) (p : TPlan need conv impl evs)
    (name : String) : Except (List TRefusal) Code :=
  emit available impl.site p.lowering.model impl.subject p.link.params name

theorem P2_9_M9 {code : Code} (hc : genCode .wgsl fixedModel "scale" = .ok code)
    (hp : code.print = fixedWgsl) : pT2.checkM9 [.wgsl] "scale" = .ok code :=
  emit_of hc (by decide) (by rw [hp]; rfl) rfl

#guard pT2.checkM9 [.wgsl] "scale" matches .ok _
#guard pT2.check .tested [.wgsl] "scale" matches .ok _

end EvidenceGen
