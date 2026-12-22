import Evidentc.Realization.Examples
import Evidentc.Realization.Range

/-!
# Examples of the range forms and the decided fit

On the fixtures of `Evidentc.Realization.Examples`, the three outcomes of `Range` occur:

* `small_fits`: the range of `needSmall`, `[0, 65535]`, is inside the domain form of `direct`,
  `[0, 613566756]`, so `coverCheck` gives `covered` and `decideFit` gives `fits` in Rust;
* `full_unknown`: the range of `needFull`, `[0, 4294967295]`, is not inside that domain form, so
  `coverCheck` gives `unknown` and `decideFit` gives `unknown .domain`, not `unfit`;
* `full_refuted`: a refutation from the witness `613566757`, an input of `needFull` outside the
  domain of `direct`, gives `unfit .domain`.
-/

namespace Evidentc.Realization.RangeExamples

open Evidentc Evident.Computation Evident.Verification Evidentc.Realization.Examples

/-- The range of `needSmall`: the words below `65536`. -/
def smallRange : RangeForm needSmall wordConvention where
  intervals := [⟨0, 65535⟩]
  sound := fun x (h : x.toNat < 65536) => within_word x ⟨by omega, by omega⟩
  represented := fun a (h : a < 65536) => representable a (by omega)
  complete := none

/-- The range of `needFull`: every word. -/
def fullRange : RangeForm needFull wordConvention where
  intervals := [⟨0, 4294967295⟩]
  sound := fun x _ => within_word x ⟨by omega, by have := x.isLt; omega⟩
  represented := fun a (h : a < 2 ^ 32) => representable a h
  complete := none

/-- The domain of `direct` as an interval: the words whose product by `7` does not wrap. -/
def directDomain : DomainForm wordConvention direct.contract where
  intervals := [⟨0, 613566756⟩]
  sound := fun x h => by
    have h1 := h.1
    simp only [Assurance.Interval.Mem] at h1
    show 7 * x.toNat < 2 ^ 32
    omega

/-- `covered`, and the fit in Rust. -/
theorem small_fits :
    (∃ h, coverCheck smallRange directDomain = .covered h) ∧
      ∃ h, decideFit (coverCheck smallRange directDomain) .rust = .fits h :=
  ⟨coverCheck_covered (by decide),
    decideFit_fits_iff.2 ⟨coverCheck_covered (by decide), rfl, rfl⟩⟩

/-- `unknown`, and an unknown fit: not a refutation. -/
theorem full_unknown :
    coverCheck fullRange directDomain = .unknown ∧
      decideFit (coverCheck fullRange directDomain) .rust = .unknown .domain :=
  ⟨coverCheck_unknown (by decide), rfl⟩

/-- A refutation from a witness gives `unfit .domain`. -/
theorem full_refuted :
    ∃ h, decideFit (Cover.refute (need := needFull) (c := direct.contract) (a := 613566757)
      (show 613566757 < 2 ^ 32 by decide) (show ¬ 7 * 613566757 < 2 ^ 32 by decide)) .rust =
      .unfit .domain h :=
  ⟨fun f => absurd (f.covers 613566757 (show 613566757 < 2 ^ 32 by decide))
    (show ¬ 7 * 613566757 < 2 ^ 32 by decide), rfl⟩

end Evidentc.Realization.RangeExamples
