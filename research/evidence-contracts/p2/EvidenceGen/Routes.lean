import EvidenceGen.Core

/-!
# Two tested routes to generated code

* **C′ route, `TPlan need conv impl evs`.** P0's C′ link (`LinkE`: admission of the required
  contract on the evidence `evs`, at the link's level), the site row that `LinkE` lacks (C′'s
  `Link'` has it), and a lowering of the implementation's function. The admission is a proof
  field (it compares functions); everything else is computed.
* **S2 route, `SPlan a`.** P0's valued candidate for an ask (`ForAsk`), a site, and a lowering of
  the candidate's function. The selection (`selectFor`) is computed by the check.

Each check is: a requested-level gate and (S2) the selection, both before generation and
short-circuiting; then `emit`, which takes no level. G2∘G3 for both routes is `emit_computes`, the
lemma the product route uses too (`product_code?_computes`). G1 is concluded only under
`link.level = .proven` (C′) or from a `maxErrorProven'` value (S2).
-/

namespace EvidenceGen

open Evident.Computation Evident.Verification Evidentc Evidentc.Realization
open RealizationEvidence EvidenceContracts

variable {α : Type} {m : α → Nat}

/-! ## The C′ route -/

/-- A plan for a C′ link: admitted evidence (at any level), the site row, a lowering of the
implementation. -/
structure TPlan (need : Need Site α) (conv : Convention need.interface)
    (impl : Impl' need.interface) (evs : List (Evid m need.interface)) where
  link : LinkE need conv impl evs
  site : need.sites impl.site = true
  lowering : ImplLowering conv impl.run

variable {need : Need Site α} {conv : Convention need.interface} {impl : Impl' need.interface}
  {evs : List (Evid m need.interface)}

/-- The requested-level gate: the product's `Level.satisfiedBy`, on the link's level. -/
def TPlan.gate (want : Level) (p : TPlan need conv impl evs) : Bool :=
  want.satisfiedBy p.link.level.toStatus

/-- **The check of a C′ plan.** The gate, then `emit` of the implementation's site and subject,
the lowering's model and the link's parameter names. -/
def TPlan.check (want : Level) (available : List Site) (p : TPlan need conv impl evs)
    (name : String) : Except (List TRefusal) Code :=
  if p.gate want then emit available impl.site p.lowering.model impl.subject p.link.params name
  else .error [.levelUnmet want]

def TPlan.toRust? (want : Level) (available : List Site) (p : TPlan need conv impl evs)
    (name : String) : Except (List TRefusal) Rust.U32FnDef :=
  (p.check want available name).bind codeRust?

def TPlan.toWgsl? (want : Level) (available : List Site) (p : TPlan need conv impl evs)
    (name : String) : Except (List TRefusal) Wgsl.U32FnDef :=
  (p.check want available name).bind codeWgsl?

section TPlanTheorems

variable {want : Level} {available : List Site} {p : TPlan need conv impl evs} {name : String}
  {code : Code}

/-- **P2-1b.** The check is the gate and then `emit`; `emit` reads no level, no evidence and no
accuracy. -/
theorem TPlan.check_def (want : Level) (available : List Site) (p : TPlan need conv impl evs)
    (name : String) : p.check want available name =
      if want.satisfiedBy p.link.level.toStatus then
        emit available impl.site p.lowering.model impl.subject p.link.params name
      else .error [.levelUnmet want] := rfl

theorem TPlan.check_emit (h : p.check want available name = .ok code) :
    emit available impl.site p.lowering.model impl.subject p.link.params name = .ok code := by
  unfold TPlan.check at h
  split at h
  · exact h
  · cases h

theorem TPlan.check_gate (h : p.check want available name = .ok code) :
    want.satisfiedBy p.link.level.toStatus = true := by
  unfold TPlan.check TPlan.gate at h
  split at h
  · assumption
  · cases h

/-- **P2-9.** A requester who asks `proven` gets code only from a proven link. -/
theorem TPlan.check_proven (h : p.check .proven available name = .ok code) :
    p.link.level = .proven := by
  have hg := TPlan.check_gate h
  cases hl : p.link.level with
  | proven => rfl
  | tested => rw [hl] at hg; exact absurd hg (by decide)

theorem TPlan.toWgsl?_check {f : Wgsl.U32FnDef} (h : p.toWgsl? want available name = .ok f) :
    p.check want available name = .ok (.wgsl f) := by
  obtain ⟨c, hc, hf⟩ := bind_ok h
  rw [codeWgsl?_ok_iff] at hf
  subst hf
  exact hc

theorem TPlan.toRust?_check {f : Rust.U32FnDef} (h : p.toRust? want available name = .ok f) :
    p.check want available name = .ok (.rust f) := by
  obtain ⟨c, hc, hf⟩ := bind_ok h
  rw [codeRust?_ok_iff] at hf
  subst hf
  exact hc

/-- **P2-1 (C′).** Returned code computes the implementation: `emit_computes`, at every level. -/
theorem TPlan.check_computes (h : p.check want available name = .ok code) :
    Computes conv impl.run code :=
  emit_computes p.lowering (TPlan.check_emit h)

theorem TPlan.toWgsl?_computes {f : Wgsl.U32FnDef} (h : p.toWgsl? want available name = .ok f) :
    Computes conv impl.run (.wgsl f) :=
  TPlan.check_computes (TPlan.toWgsl?_check h)

theorem TPlan.toRust?_computes {f : Rust.U32FnDef} (h : p.toRust? want available name = .ok f) :
    Computes conv impl.run (.rust f) :=
  TPlan.check_computes (TPlan.toRust?_check h)

/-- **P2-5 / G1 on the proven link.** The conclusion of the product's `Plan.toWgsl?_meets`. -/
theorem TPlan.toWgsl?_meets_of_proven {f : Wgsl.U32FnDef}
    (h : p.toWgsl? want available name = .ok f) (hl : p.link.level = .proven)
    (x : need.interface.ρ) (hx : need.space (need.interface.readIn x)) :
    ∃ w, f.eval (conv.args x) = some w ∧
      need.accuracy.Holds (m (need.interface.readIn x))
        (need.interface.readOut (conv.read w)) := by
  obtain ⟨w, hw, hr⟩ := TPlan.toWgsl?_computes h x
  refine ⟨w, hw, ?_⟩
  rw [hr]
  exact p.link.meets_of_proven hl x hx

theorem TPlan.toRust?_meets_of_proven {f : Rust.U32FnDef}
    (h : p.toRust? want available name = .ok f) (hl : p.link.level = .proven)
    (x : need.interface.ρ) (hx : need.space (need.interface.readIn x)) :
    ∃ w, f.eval (conv.args x) = some w ∧
      need.accuracy.Holds (m (need.interface.readIn x))
        (need.interface.readOut (conv.read w)) := by
  obtain ⟨w, hw, hr⟩ := TPlan.toRust?_computes h x
  refine ⟨w, hw, ?_⟩
  rw [hr]
  exact p.link.meets_of_proven hl x hx

/-- **P2-9 with G1.** Code returned to a requester who asks `proven` meets the need. -/
theorem TPlan.toWgsl?_meets_of_want_proven {f : Wgsl.U32FnDef}
    (h : p.toWgsl? .proven available name = .ok f)
    (x : need.interface.ρ) (hx : need.space (need.interface.readIn x)) :
    ∃ w, f.eval (conv.args x) = some w ∧
      need.accuracy.Holds (m (need.interface.readIn x))
        (need.interface.readOut (conv.read w)) :=
  TPlan.toWgsl?_meets_of_proven h (TPlan.check_proven (TPlan.toWgsl?_check h)) x hx

/-- **P2-6.** The evidence behind returned code: it serves the required contract, its claim is
about the very text returned at the site, under the use's convention, on the lowered model's
parameter names, over a range covering the bounds, at the link's level, about the implementation's
function. -/
theorem TPlan.check_evidence (h : p.check want available name = .ok code) :
    ∃ e ∈ evs,
      Serves e.contract (reqOfLink need conv impl p.link.convName p.link.params p.link.bounds
        p.link.allowed) ∧
      e.claim.subject = some (subject impl.site code.print) ∧
      e.contract.conv = conv ∧ e.contract.params = p.lowering.model.params ∧
      intervalsSub p.link.bounds.intervals e.contract.range = true ∧
      p.link.level.toStatus ≤ e.claim.status ∧
      e.contract.handle.run = impl.run := by
  have he := TPlan.check_emit h
  have hs := emit_ok_subject he
  have hp := emit_ok_params he
  obtain ⟨e, hmem, hsv, hE, -⟩ := p.link.admit
  have hE' := hE rfl
  obtain ⟨-, -, ⟨hpar, hr⟩, hh, hc, -⟩ := hsv.rows
  unfold eServesB at hE'
  simp only [Assurance.Requirement.serves, Bool.and_eq_true] at hE'
  refine ⟨e, hmem, hsv, ?_, hc, ?_, hr, ((goodFor_iff _ _ _).1 hE'.2.1).1, ?_⟩
  · rw [e.subject_eq, hh]
    exact congrArg some hs
  · rw [hpar]
    exact hp
  · rw [hh]
    rfl

/-- **P2-6, the transfer.** The function the admitted record is about is the one the returned
code computes, on every input (syntax-tree evaluation; the printed text's meaning is not stated). -/
theorem TPlan.check_transfer (h : p.check want available name = .ok code) :
    ∃ e ∈ evs, e.claim.subject = some (subject impl.site code.print) ∧
      ∀ x, ∃ w, codeEval code (conv.args x) = some w ∧ conv.read w = e.contract.handle.run x := by
  obtain ⟨e, hmem, -, hs, -, -, -, -, hrun⟩ := TPlan.check_evidence h
  exact ⟨e, hmem, hs, fun x => by rw [hrun]; exact TPlan.check_computes h x⟩

end TPlanTheorems

/-! ## The S2 route -/

/-- A plan for a valued candidate of an ask: the candidate, a site the need allows, a lowering of
the candidate's function. -/
structure SPlan (m : α → Nat) (a : SelAsk α) where
  c : ForAsk m a
  site : Site
  site_ok : a.need.sites site = true
  lowering : ImplLowering a.conv c.v.handle.run

variable {a : SelAsk α}

/-- A proven value that gives the need's accuracy. -/
def SPlan.provenOk (p : SPlan m a) : Bool :=
  p.c.candidate.values.any fun v =>
    decide (v.1 = maxErrorProven') && (Accuracy.within v.2).implies a.need.accuracy

/-- **The check of an S2 plan.** The selection, then the requested-level gate (both before
generation, short-circuiting), then `emit` of the candidate's subject and the ask's parameters. -/
def SPlan.check (want : Level) (available : List Site) (q : Quality.Requirement) (p : SPlan m a)
    (name : String) : Except (List TRefusal) Code :=
  if (selectFor a q p.c).isEmpty then
    if want == .proven && !p.provenOk then .error [.levelUnmet want]
    else emit available p.site p.lowering.model p.c.v.handle.subject a.params name
  else .error [.excluded]

def SPlan.toWgsl? (want : Level) (available : List Site) (q : Quality.Requirement) (p : SPlan m a)
    (name : String) : Except (List TRefusal) Wgsl.U32FnDef :=
  (p.check want available q name).bind codeWgsl?

section SPlanTheorems

variable {want : Level} {available : List Site} {q : Quality.Requirement} {p : SPlan m a}
  {name : String} {code : Code}

theorem SPlan.check_selected (h : p.check want available q name = .ok code) :
    selectFor a q p.c = [] := by
  unfold SPlan.check at h
  split at h
  · next hs => exact List.isEmpty_iff.1 hs
  · cases h

theorem SPlan.check_emit (h : p.check want available q name = .ok code) :
    emit available p.site p.lowering.model p.c.v.handle.subject a.params name = .ok code := by
  unfold SPlan.check at h
  split at h
  · split at h
    · cases h
    · exact h
  · cases h

theorem SPlan.check_proven (h : p.check .proven available q name = .ok code) :
    p.provenOk = true := by
  unfold SPlan.check at h
  split at h
  · split at h
    · cases h
    · next hn =>
      simp at hn
      exact hn rfl
  · cases h

/-- **P2-1 (S2).** Returned code computes the candidate's implementation. -/
theorem SPlan.check_computes (h : p.check want available q name = .ok code) :
    Computes a.conv p.c.v.handle.run code :=
  emit_computes p.lowering (SPlan.check_emit h)

/-- **P2-7 / G1 on the S2 route.** Only from a `maxErrorProven'` value: code returned to a
requester who asks `proven` meets the need. -/
theorem SPlan.check_meets_of_proven (h : p.check .proven available q name = .ok code)
    (x : a.need.interface.ρ) (hx : a.need.space (a.need.interface.readIn x)) :
    ∃ w, codeEval code (a.conv.args x) = some w ∧
      a.need.accuracy.Holds (m (a.need.interface.readIn x))
        (a.need.interface.readOut (a.conv.read w)) := by
  have hp := SPlan.check_proven h
  unfold SPlan.provenOk at hp
  obtain ⟨⟨μ, n⟩, hv, hb⟩ := List.any_eq_true.1 hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
  obtain ⟨rfl, himp⟩ := hb
  obtain ⟨w, hw, hr⟩ := SPlan.check_computes h x
  refine ⟨w, hw, ?_⟩
  rw [hr]
  exact Accuracy.implies_sound himp (ForAsk.proven_sound p.c hv x hx)

/-- **P2-6 (S2).** Every value of the selected candidate comes from evidence of the candidate's
function and convention, over the ask's parameters and bounds; the candidate's subject is the
returned text at the plan's site, and the ask's parameters are the lowered model's. -/
theorem SPlan.check_evidence (h : p.check want available q name = .ok code) :
    p.c.v.handle.subject = subject p.site code.print ∧ a.params = p.lowering.model.params ∧
      ∀ v ∈ p.c.candidate.values,
        ∃ e ∈ p.c.v.evidence, e.contract.handle = p.c.v.handle ∧ e.contract.conv = a.conv ∧
          e.contract.errorDef = .model ∧ e.contract.params = p.lowering.model.params ∧
          intervalsSub a.bounds.intervals e.contract.range = true ∧
          envSub e.contract.env a.allowed = true ∧ metricOf e.kind = v.1 ∧ v.2 = tolerance e := by
  have he := SPlan.check_emit h
  have hpar := emit_ok_params he
  refine ⟨emit_ok_subject he, hpar, fun v hv => ?_⟩
  obtain ⟨e, hm, h1, h2, h3, h4, h5, h6, h7, h8⟩ := ForAsk.tie p.c hv
  exact ⟨e, hm, h1, h2, h3, h4.trans hpar, h5, h6, h7, h8⟩

end SPlanTheorems

end EvidenceGen
