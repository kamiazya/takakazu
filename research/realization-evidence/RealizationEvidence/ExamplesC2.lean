import RealizationEvidence.Examples
import RealizationEvidence.DesignC2

/-!
# Design C as built is not bound to the need; design C′ on the examples (post-hoc)

`C_unbound` is the counterexample that removes design C as built from step 1 of the
recommendation rule (R3: asking `proven` is satisfiable without a `Realizes` proof). The rest of
the file builds design C′ (`DesignC2.lean`) on E1–E5 and states, for C′, the properties C was
removed for (P5n, P7, P9, P10).
-/

namespace RealizationEvidence

open Evident.Computation Evident.Verification Evidentc Evidentc.Realization
open Evidentc.Realization.Examples

/-! ## C as built: a proven link whose property is `True` -/

/-- A proven link of `fixedImpl`, under the id of the product claim `scale.fixed.realizes`, whose
property states nothing. Its bounds are those of an exact use of `[0, 65535]`. -/
def unboundLink : Link fixedImplC wordConvention where
  property := ⟨fixed.claim, fun a => a < 65536, fun _ => True⟩
  space := fun a => a < 65536
  covers := fun _ h => h
  params := ["x"]
  bounds := ⟨[⟨0, 65535⟩], fun x (h : x.toNat < 65536) => within_word x ⟨by omega, by omega⟩⟩
  level := .proven
  proof := fun _ => trivial

def unboundAssured : Assured claims fixedImplC wordConvention :=
  ⟨[unboundLink], by decide +kernel⟩

/-- **C as built fails R3.** The product's claims adopt a proven link of `fixedImpl` for an exact
use of `[0, 65535]`, while `fixedImpl` is not exact there (`fixedImpl 10 = 6`, `scale 10 = 7`).
B and C′ have no such record: their proof field is the realization relation at an accuracy the
need's accuracy follows from (`Adopted.meets_of_proven`, `Link'.meets_of_proven`). -/
theorem C_unbound : ∃ x : Assured claims fixedImplC wordConvention, ∃ l ∈ x.links,
    l.level = .proven ∧
      ¬ Realizes scale wordInterface.readIn wordInterface.readOut l.space .exact fixedImplC.run :=
  ⟨unboundAssured, unboundLink, List.mem_singleton_self _, rfl, fun h => by
    have := h.2 (10 : BitVec 32) (show (10 : BitVec 32).toNat < 65536 by decide)
    change (fixedImpl (10 : BitVec 32)).toNat = scale (BitVec.toNat (10 : BitVec 32)) at this
    revert this
    decide⟩

/-! ## C′ on E1–E5 -/

def splitC' : Impl' wordInterface := implOf' split splitSubject
def directC' : Impl' wordInterface := implOf' direct directSubject
def fixedC' : Impl' wordInterface := implOf' fixed fixedSubject

/-- E1. -/
def e1L' : Link' (m := scale) needFull wordConvention splitC' where
  contract := contractOf split
  covers := fun _ h => h
  accuracy := rfl
  site := rfl
  params := ["x"]
  bounds := boundsFull
  level := .proven
  proof := fun _ => contractOf_holds split splitSubject

def e1C' : Assured' (m := scale) claims needFull wordConvention splitC' :=
  ⟨[e1L'], by decide +kernel⟩

/-- E2a. -/
def mulThirdC' : Impl' f32Interface := ⟨"mulThird", e2aB.subject, .rust, mulThird⟩
def hostMulThirdC' : Impl' f32Interface := ⟨"hostMulThird", e2bB.subject, .rust, hostMulThird⟩

def thirdContract : Contract' thirdModel f32Interface :=
  ⟨e2Claim, fun x => binadeLo ≤ x.toNat ∧ x.toNat ≤ binadeHi, .within 1⟩

def e2aL' : Link' (m := thirdModel) needBinade f32Convention mulThirdC' where
  contract := thirdContract
  covers := fun _ h => h
  accuracy := rfl
  site := rfl
  params := ["x"]
  bounds := boundsBinade
  level := .tested
  allowed := [toolCompiled]
  proof := fun h => nomatch h

def e2aC' : Assured' (m := thirdModel) e2aClaims needBinade f32Convention mulThirdC' :=
  ⟨[e2aL'], by decide +kernel⟩

/-- E4. -/
def e4L' : Link' (m := thirdModel) needBinade f32Convention hostMulThirdC' where
  contract := thirdContract
  covers := fun _ h => h
  accuracy := rfl
  site := rfl
  params := ["x"]
  bounds := boundsBinade
  level := .tested
  allowed := [toolCompiled, envFloat32]
  proof := fun h => nomatch h

def e4C' : Assured' (m := thirdModel) e2bClaims needBinade f32Convention hostMulThirdC' :=
  ⟨[e4L'], by decide +kernel⟩

theorem e4C'_refused_without_env :
    adopts e2bClaims [{ e4L' with allowed := [toolCompiled] }.ask] = false := by decide +kernel

/-- E3: one implementation, one record per tier need. -/
def t1' : Link' (m := scale) needApprox wordConvention fixedC' where
  contract := contractOf fixed
  covers := fun _ h => h
  accuracy := rfl
  site := rfl
  params := ["x"]
  bounds := boundsApprox
  level := .proven
  proof := fun _ => contractOf_holds fixed fixedSubject

def wideContract : Contract' scale wordInterface := ⟨fixed.claim, fun a => a ≤ 93623, .within 2⟩

def t2' : Link' (m := scale) needT2 wordConvention fixedC' where
  contract := wideContract
  covers := fun _ h => h.2
  accuracy := rfl
  site := rfl
  params := ["x"]
  bounds := boundsT2
  level := .tested
  proof := fun h => nomatch h

def e3C2 : Assured' (m := scale) e3Claims needApprox wordConvention fixedC' ×
    Assured' (m := scale) e3Claims needT2 wordConvention fixedC' :=
  (⟨[t1'], by decide +kernel⟩, ⟨[t2'], by decide +kernel⟩)

/-- E5: the three implementations for their needs, and the tested-only `fixed`. -/
def e5Small' : Link' (m := scale) needSmall wordConvention directC' where
  contract := contractOf direct
  covers := fun a (h : a < 65536) => show 7 * a < 2 ^ 32 by omega
  accuracy := rfl
  site := rfl
  params := ["x"]
  bounds := boundsSmall
  level := .proven
  proof := fun _ => contractOf_holds direct directSubject

def e5C' : Assured' (m := scale) claims needSmall wordConvention directC' ×
    Assured' (m := scale) claims needApprox wordConvention fixedC' ×
    Assured' (m := scale) claims needFull wordConvention splitC' :=
  (⟨[e5Small'], by decide +kernel⟩, ⟨[t1'], by decide +kernel⟩, e1C')

def e5TestedC' : Assured' (m := scale) fixedTestedClaims needApprox wordConvention fixedC' :=
  ⟨[{ t1' with level := .tested, proof := fun h => nomatch h }], by decide +kernel⟩

theorem e5_tested_only_C' :
    adopts fixedTestedClaims [t1'.ask] = false := by decide +kernel

/-! ## Properties of C′ -/

/-- The record `C_unbound` builds in C has no C′ counterpart: no proven link of `fixedImpl` exists
for an exact need on `[0, 65535]`, whatever its contract, bounds or claims. -/
def needSmallWgsl : Need Site Nat := { needSmall with sites := fun s => s == .wgsl }

theorem C'_bound (l : Link' (m := scale) needSmallWgsl wordConvention fixedC') :
    l.level ≠ .proven := fun h => by
  have := l.meets_of_proven h (10 : BitVec 32) (show (10 : BitVec 32).toNat < 65536 by decide)
  change (fixedImpl (10 : BitVec 32)).toNat = scale (BitVec.toNat (10 : BitVec 32)) at this
  revert this
  decide

/-- **P9 (C′).** A tested adoption of the false exact contract of `fixedImpl`. -/
def fixedImplC' : Impl' wordInterface := ⟨"fixed", fixedSubject, .wgsl, fixedImpl⟩

def falseLink' : Link' (m := scale) needFullApprox wordConvention fixedImplC' where
  contract := ⟨falseB.claim, fun a => a < 2 ^ 32, .exact⟩
  covers := fun _ h => h
  accuracy := rfl
  site := rfl
  params := ["x"]
  bounds := boundsFullApprox
  level := .tested
  proof := fun h => nomatch h

def falseAssured' : Assured' (m := scale) falseClaims needFullApprox wordConvention fixedImplC' :=
  ⟨[falseLink'], by decide⟩

theorem P9C' : ¬ ∀ (cs : List Assurance.Claim)
    (x : Assured' (m := scale) cs needFullApprox wordConvention fixedImplC'),
      ∀ l ∈ x.links, l.level = .tested → l.contract.Holds fixedImplC'.run :=
  fun h => falseB_not (h _ falseAssured' falseLink' (List.mem_singleton_self _) rfl)

/-- **P5n (C′).** No link of any implementation is adopted by the E3 claims for every word. -/
theorem no_full_from_tiers' {impl : Impl' wordInterface}
    (l : Link' (m := scale) needFullApprox wordConvention impl)
    (h : adopts e3Claims [l.ask] = true) : False := by
  obtain ⟨d, hd, ⟨_, hcov⟩, hlev, _⟩ := l.evidence h
  have hmax := l.bounds.inside (4294967295 : BitVec 32)
    (show (4294967295 : BitVec 32).toNat < 2 ^ 32 by decide)
  simp only [e3Claims, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl
  · have hc : (rangeOf l.params l.bounds.intervals).sub (inputs 0 65535) = true := hcov
    have := (sub_inputs_of_within hc hmax).2
    simp at this
  · have hc : (rangeOf l.params l.bounds.intervals).sub (inputs 65536 93623) = true := hcov
    have := (sub_inputs_of_within hc hmax).2
    simp at this
  · cases hl : l.level <;> rw [hl] at hlev <;> exact absurd hlev (by decide)

/-- **P7 (C′).** A realization goes through C′ and back unchanged, and its contract is its
realization relation by definition. -/
theorem P7C' (r : Realization Site scale wordInterface) (s : String) :
    realizationOf (implOf' r s) (contractOf r) (contractOf_holds r s) = r ∧
      ((contractOf r).Holds r.impl ↔
        Realizes scale BitVec.toNat BitVec.toNat r.domain r.accuracy r.impl) :=
  ⟨realizationOf_implOf' r s, Iff.rfl⟩

/-- **P10 (C′).** The limit as in B: one tested claim under one id adopts the weak and the
strong contract of one implementation; the strong one is false. -/
def p10Link' (g : Accuracy) (hg : g.implies (.within 2) = true) :
    Link' (m := scale) needFullApprox wordConvention fixedImplC' where
  contract := ⟨fixedB.claim, fun a => a < 2 ^ 32, g⟩
  covers := fun _ h => h
  accuracy := hg
  site := rfl
  params := ["x"]
  bounds := boundsFullApprox
  level := .tested
  proof := fun h => nomatch h

def weakL' : Link' (m := scale) needFullApprox wordConvention fixedImplC' := p10Link' (.within 2) rfl

def strongL' : Link' (m := scale) needFullApprox wordConvention fixedImplC' := p10Link' .exact rfl

theorem P10_limit_C' : adopts p10Claims [weakL'.ask] = true ∧
    adopts p10Claims [strongL'.ask] = true ∧ ¬ strongL'.contract.Holds fixedImplC'.run :=
  ⟨by decide, by decide, fun h => falseB_not h⟩

end RealizationEvidence
