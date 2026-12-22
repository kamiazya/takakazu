import EvidenceContracts.Schemes

/-!
# Fixtures: the product's `scale` with its three implementations, as contracts and evidence

Product code reused: `scale`, `directImpl`, `splitImpl`, `fixedImpl`, the realizations `direct`,
`split`, `fixed` and their proofs, `wordInterface`, `wordConvention`. From the copied files:
`fixedSubject`, `splitSubject`, `directSubject`, `fixedWide_realizes`, `envFloat32`.

The claims are written as an issuer would, and some are false on purpose (an issuer can write
a false record): each such fixture says so.
-/

namespace EvidenceContracts

open Evident.Computation Evident.Verification Evidentc Evidentc.Realization RealizationEvidence
open Evidentc.Realization.Examples

abbrev W : Interface Nat := wordInterface

/-- A second convention for the same interface: the word passed complemented. -/
def flipConvention : Convention wordInterface :=
  ⟨fun (x : BitVec 32) => [~~~x], fun (w : BitVec 32) => w⟩

/-- The name of a tool assumption, as in the examples of `research/realization-evidence/`
(restated: that file is not copied). -/
def toolCompiled : String := "tool:lean-compiled-evaluation"

def hFixed : Handle W := ⟨fixedSubject, fixedImpl⟩
def hSplit : Handle W := ⟨splitSubject, splitImpl⟩
def hDirect : Handle W := ⟨directSubject, directImpl⟩
/-- `fixed`'s subject string with `split`'s function. -/
def hMixed : Handle W := ⟨fixedSubject, splitImpl⟩
/-- `split`'s subject string with `fixed`'s function. -/
def hSplitFixed : Handle W := ⟨splitSubject, fixedImpl⟩

/-- A contract over `lo..hi` of the one argument `x`. -/
def ct (h : Handle W) (acc : Accuracy) (lo hi : Int) (env : List String := [])
    (conv : Convention W := wordConvention) (cn : String := "word")
    (ed : ErrorDef := .model) : EContract scale W :=
  ⟨h, conv, cn, ed, acc, ["x"], [⟨lo, hi⟩], env⟩

theorem ct_wf (h : Handle W) (acc : Accuracy) (lo hi : Int) (env : List String)
    (conv : Convention W) (cn : String) (ed : ErrorDef) (ha : ∀ x, (conv.args x).length = 1) :
    (ct h acc lo hi env conv cn ed).WF :=
  ⟨rfl, by simp [ct], ha⟩

theorem wfW {h : Handle W} {acc : Accuracy} {lo hi : Int} {env : List String} {cn : String}
    {ed : ErrorDef} : (ct h acc lo hi env wordConvention cn ed).WF :=
  ct_wf h acc lo hi env wordConvention cn ed fun _ => rfl

theorem wfF {h : Handle W} {acc : Accuracy} {lo hi : Int} {env : List String} {cn : String}
    {ed : ErrorDef} : (ct h acc lo hi env flipConvention cn ed).WF :=
  ct_wf h acc lo hi env flipConvention cn ed fun _ => rfl

/-- The claim that records a contract: subject, range and assumptions from the contract. -/
def claimOf (c : EContract scale W) (id : String) (st : Assurance.Status) (ev : String := "") :
    Assurance.Claim :=
  { id, status := st, evidence := ev, scope := "", premises := [], assumptions := c.env,
    subject := some c.handle.subject, domain := some (rangeOf c.params c.range) }

/-- A run record (any status but `proven`). -/
def runE (c : EContract scale W) (id : String) (hwf : c.WF) (st : Assurance.Status := .tested)
    (k : Kind := .exhaustiveRun) (ev : String := "") (hst : st ≠ .proven := by decide)
    (hk : k ≠ .proof ∧ k ≠ .estimate := by decide) : Evid scale W :=
  ⟨c, k, claimOf c id st ev, hwf, rfl, rfl, rfl, fun h => absurd h hst, fun h => absurd h hk.2,
    fun h => absurd h hk.1⟩

/-- A proof record. -/
def proofE (c : EContract scale W) (id : String) (hwf : c.WF) (hs : c.Holds) : Evid scale W :=
  ⟨c, .proof, claimOf c id .proven, hwf, rfl, rfl, rfl, fun _ => rfl, (fun h => nomatch h),
    fun _ => hs⟩

/-- An estimate (status `unknown`). -/
def estimateE (c : EContract scale W) (id : String) (hwf : c.WF) : Evid scale W :=
  ⟨c, .estimate, claimOf c id .unknown, hwf, rfl, rfl, rfl, (fun h => nomatch h),
    fun _ => rfl, (fun h => nomatch h)⟩

/-! ## What the contracts of the fixtures state -/

theorem split_holds (acc : Accuracy) (hacc : Accuracy.implies .exact acc = true) (lo hi : Int) :
    (ct hSplit acc lo hi).Holds :=
  ⟨rfl, fun x _ => Accuracy.implies_sound hacc (split.realizes.2 x x.isLt)⟩

theorem mixed_holds (lo hi : Int) : (ct hMixed .exact lo hi).Holds :=
  ⟨rfl, fun x _ => split.realizes.2 x x.isLt⟩

theorem within_hi {lo hi : Int} {x : BitVec 32} (hx : Within [⟨lo, hi⟩] [x]) :
    (x.toNat : Int) ≤ hi := hx.1.2

theorem fixed_holds {lo hi : Int} (h : hi ≤ 65535) : (ct hFixed (.within 2) lo hi).Holds :=
  ⟨rfl, fun x hx => fixed.realizes.2 x
    (show x.toNat < 65536 by have := within_hi (x := x) hx; omega)⟩

theorem fixedWide_holds {lo hi : Int} (h : hi ≤ 93623) : (ct hFixed (.within 2) lo hi).Holds :=
  ⟨rfl, fun x hx => fixedWide_realizes.2 x
    (show x.toNat ≤ 93623 by have := within_hi (x := x) hx; omega)⟩

theorem direct_holds {lo hi : Int} (h : hi ≤ 613566756) : (ct hDirect .exact lo hi).Holds :=
  ⟨rfl, fun x hx => direct.realizes.2 x
    (show 7 * x.toNat < 2 ^ 32 by have := within_hi (x := x) hx; omega)⟩

/-- `fixed` under the complemented convention, on the words whose complement is below 65536. -/
theorem fixedFlip_holds :
    (ct hFixed (.within 2) 4294901760 4294967295 [] flipConvention "flip").Holds := by
  refine ⟨rfl, fun (x : BitVec 32) hx => fixed.realizes.2 x ?_⟩
  have h1 : (4294901760 : Int) ≤ ((~~~x).toNat : Int) := hx.1.1
  have hx' := x.isLt
  rw [BitVec.toNat_not] at h1
  show x.toNat < 65536
  omega

theorem not_holds_at {c : EContract scale W} (x : BitVec 32) (hx : Within c.range (c.conv.args x))
    (hn : ¬ c.accuracy.Holds (scale x.toNat) (c.handle.run x).toNat) : ¬ c.Holds :=
  fun h => hn (h.2 x hx)

/-- Two handles whose functions differ at an input are different. -/
theorem handle_ne {h h' : Handle W} (x : BitVec 32) (hx : h.run x ≠ h'.run x) : h ≠ h' :=
  fun e => hx (by rw [e])

theorem mixed_ne_fixed : hMixed ≠ hFixed :=
  handle_ne 10 (show splitImpl 10 ≠ fixedImpl 10 by decide +kernel)
theorem fixed_ne_mixed : hFixed ≠ hMixed := fun h => mixed_ne_fixed h.symm
theorem split_ne_splitFixed : hSplit ≠ hSplitFixed :=
  handle_ne 10 (show splitImpl 10 ≠ fixedImpl 10 by decide +kernel)
theorem split_ne_fixed : hSplit ≠ hFixed :=
  handle_ne 10 (show splitImpl 10 ≠ fixedImpl 10 by decide +kernel)

theorem flip_ne_word : flipConvention ≠ wordConvention := fun h => by
  have := congrArg (fun c : Convention wordInterface => c.args (0 : BitVec 32)) h
  change [~~~(0 : BitVec 32)] = [(0 : BitVec 32)] at this
  revert this
  decide +kernel

/-! ## Refusals from a mix of reasons -/

/-- Every piece of evidence fails a decidable part, its handle or its convention. -/
theorem not_admit_of_each {evs : List (Evid scale W)} {r : EContract scale W} {lv : Level}
    (h : ∀ e ∈ evs, (servesKey e.contract.key r.key && eServesB evs r lv e &&
      productB evs r lv e) = false ∨ e.contract.handle ≠ r.handle ∨ e.contract.conv ≠ r.conv) :
    ¬ Admit evs r lv := by
  rintro ⟨e, he, hs, hE, hP⟩
  rcases h e he with hb | hh | hc
  · rw [hs.key, hE rfl, hP rfl] at hb; cases hb
  · exact hh hs.handle
  · exact hc hs.conv

/-- Shared free ids of the three realizations (schemes A and C). -/
def idF : String := "scale.fixed"
def idS : String := "scale.split"
def idD : String := "scale.direct"

def maxW : Int := 4294967295

end EvidenceContracts
