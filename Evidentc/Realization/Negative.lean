import Evidentc.Realization.Examples

/-!
# Negative controls

Six ways to pair a model, a need and a realization that must not be accepted, on the fixtures
of `Evidentc.Realization.Examples`. Each is pinned by `#guard_msgs`. A pinned message shows
what the elaborator answers and is not a kernel-checked fact, so where the refusal is a fact
about the definitions, it is also a theorem (`¬ Fit …`, or the value of the check).

1. **A theorem about another model.** `half_realizes` proves `Realizes half …`. It is accepted
   in a realization of `half` (`halfRealization`) and rejected in a realization of `scale`:
   the statement names the model.
2. **An input range that is not covered.** `direct` is exact only where `7 * x` does not wrap.
   It does not fit the full range (`direct_not_fit_full`, at `613566757`), and the plan that
   passes the need's inputs as the domain's does not elaborate.
3. **A missing guarantee.** (a) `fixed` is within `2`, and does not fit a need for the exact
   value (`fixed_not_fit_exact`). (b) `Plan.check` reads the claim of the chosen realization
   and refuses with `unmetAssurance`, of kind `evidence`, when that claim is absent
   (`planSmall_unclaimed_refused`), when it is below the status the need requires
   (`planSmall_tested_refused`), and when only the claim of another realization has that
   status (`planSmall_other_claim_refused`: `split` proven does not stand for `direct`).
4. **A target that does not match.** On the need's side, `direct` runs in Rust and does not fit
   a need that admits WGSL only (`direct_not_fit_wgsl`). On the environment's side,
   `Plan.check` refuses a plan whose site is not available with `siteUnavailable`, of kind
   `capability` (`planSmall_site_refused`), and reports it together with an unmet requirement
   (`planSmall_both_refused`). `Plan.toRust?` refuses a plan sited in WGSL
   (`planApprox_rust_refused`).
5. **Another realization than the one named.** A plan generates code from a lowering of its
   chosen realization only: the lowering of `direct` is rejected for `planFull`, which chose
   `split`. The lowering of `split` is accepted for both plans that chose it.
6. **The same name with another meaning.** `impostor` is `direct` under the name and the claim
   id of `split`. A name does not identify a realization: `impostor` does not fit the full
   range (`impostor_not_fit_full`), the fit proved for `split` is rejected for it, and a
   plan that chose it (`planImpostor`, for the small range) does not take the lowering of
   `split`.

`Plan.check` reads the claim under the id that the chosen realization states. `impostor`
states the id of `split`, so the claim of `split` passes the check for a plan that chose
`impostor` (`planImpostor_check`): the check does not establish that a claim id belongs to a
realization. The fit and the generated code do not depend on that id.

The types do not see how a `realizes` theorem was proved. That its proof rests on the kernel
alone is checked by the axiom inventory of the library, not here.
-/

namespace Evidentc.Realization.Negative

open Evidentc Evident.Computation Evident.Verification Evidentc.Realization.Examples

/-! ## 1. A theorem about another model -/

/-- Another model. -/
def half (x : Nat) : Nat := x / 2

def halfImpl (x : BitVec 32) : BitVec 32 := x / 2

theorem half_realizes :
    Realizes half BitVec.toNat BitVec.toNat (fun a => a < 2 ^ 32) .exact halfImpl := by
  refine ⟨representable, fun x _ => ?_⟩
  simp only [Guarantee.Holds, half, halfImpl, BitVec.toNat_udiv, BitVec.reduceToNat]

/-- The theorem is accepted where the model is `half`. -/
def halfRealization : Realization Site half where
  name := "half"
  site := .rust
  claim := "half.realizes"
  ρ := BitVec 32
  σ := BitVec 32
  readIn := BitVec.toNat
  readOut := BitVec.toNat
  domain := fun a => a < 2 ^ 32
  guarantee := .exact
  impl := halfImpl
  realizes := half_realizes

/--
error: Type mismatch
  half_realizes
has type
  Realizes half BitVec.toNat BitVec.toNat (fun a => a < 2 ^ 32) Guarantee.exact halfImpl
but is expected to have type
  Realizes scale BitVec.toNat BitVec.toNat (fun a => a < 2 ^ 32) Guarantee.exact halfImpl
-/
#guard_msgs in
example : Realization Site scale where
  name := "half"
  site := .rust
  claim := "half.realizes"
  ρ := BitVec 32
  σ := BitVec 32
  readIn := BitVec.toNat
  readOut := BitVec.toNat
  domain := fun a => a < 2 ^ 32
  guarantee := .exact
  impl := halfImpl
  realizes := half_realizes

/-! ## 2. An input range that is not covered -/

/-- `7 * 613566757` is `2 ^ 32 + 3`: the input is in the need's space and outside the domain
of `direct`. -/
theorem direct_not_fit_full : ¬ Fit needFull direct := fun h =>
  have : 7 * 613566757 < 2 ^ 32 := h.covers 613566757 (show 613566757 < 2 ^ 32 by decide)
  absurd this (by decide)

/--
error: Type mismatch
  h
has type
  needFull.space a
but is expected to have type
  direct.domain a
-/
#guard_msgs in
example : Plan scale needFull where
  chosen := direct
  fit := { covers := fun a (h : needFull.space a) => h, guarantee := rfl, site := rfl }

/-! ## 3. A missing guarantee -/

/-- Inputs below `65536`, exactly, in WGSL. -/
def needExactWgsl : Need Site Nat where
  space := fun a => a < 65536
  guarantee := .exact
  sites := fun s => s == .wgsl
  evidence := .proven
  profile := []

/-- (a) Within `2` does not give the exact value. -/
theorem fixed_not_fit_exact : ¬ Fit needExactWgsl fixed := fun h =>
  absurd h.guarantee (by decide)

/--
error: Tactic `decide` proved that the proposition
  fixed.guarantee.implies needExactWgsl.guarantee = true
is false
-/
#guard_msgs in
example : Plan scale needExactWgsl where
  chosen := fixed
  fit := { covers := fun _ h => h, guarantee := by decide, site := rfl }

def tested (id : String) : Assurance.Claim := { proven id with status := .tested }

/-- (b, i) The claim of the chosen realization is absent. -/
theorem planSmall_unclaimed_refused :
    Plan.check [] [.rust] planSmall =
      .error [.unmetAssurance { claim := "scale.direct.realizes", required := .proven }] := rfl

/-- (b, ii) The claim of the chosen realization is tested, and the need requires it proven. -/
theorem planSmall_tested_refused :
    Plan.check [tested "scale.direct.realizes"] [.rust] planSmall =
      .error [.unmetAssurance { claim := "scale.direct.realizes", required := .proven }] := rfl

/-- (b, iii) The claim of another realization is proven: it does not stand for the claim of
the one the plan chose. -/
theorem planSmall_other_claim_refused :
    Plan.check [proven "scale.split.realizes"] [.rust] planSmall =
      .error [.unmetAssurance { claim := "scale.direct.realizes", required := .proven }] := rfl

/-- The same claims are accepted for the plan that chose `split` for the same need: the need
does not say whose claim is read, the plan does. -/
theorem planSmallSplit_check :
    Plan.check [proven "scale.split.realizes"] [.rust] planSmallSplit = .ok () := rfl

theorem unmetAssurance_kind (r : Assurance.Requirement) :
    (Refusal.unmetAssurance r).kind = .evidence := rfl

/--
info: Except.error [Evidentc.Realization.Refusal.unmetAssurance
   { claim := "scale.direct.realizes", required := Evident.Verification.Assurance.Status.proven }]
-/
#guard_msgs in
#eval Plan.check [tested "scale.direct.realizes"] [.rust] planSmall

/--
info: Except.error [Evidentc.Realization.Refusal.unmetAssurance
   { claim := "scale.direct.realizes", required := Evident.Verification.Assurance.Status.proven }]
-/
#guard_msgs in
#eval Plan.check [proven "scale.split.realizes"] [.rust] planSmall

/-! ## 4. A target that does not match -/

/-- The need's side: `direct` covers the inputs and is exact, and its site is not admitted. -/
theorem direct_not_fit_wgsl : ¬ Fit needExactWgsl direct := fun h =>
  absurd h.site (by decide)

/--
error: Tactic `decide` proved that the proposition
  needExactWgsl.sites direct.site = true
is false
-/
#guard_msgs in
example : Plan scale needExactWgsl where
  chosen := direct
  fit := { covers := fun a (h : a < 65536) => show 7 * a < 2 ^ 32 by omega,
           guarantee := rfl, site := by decide }

/-- The environment's side: Rust is not available. -/
theorem planSmall_site_refused :
    Plan.check claims [.wgsl] planSmall = .error [.siteUnavailable .rust] := rfl

theorem siteUnavailable_kind (s : Site) : (Refusal.siteUnavailable s).kind = .capability := rfl

/-- Every refusal is reported, the site first. -/
theorem planSmall_both_refused :
    Plan.check [] [] planSmall =
      .error [.siteUnavailable .rust,
        .unmetAssurance { claim := "scale.direct.realizes", required := .proven }] := rfl

/--
info: Except.error [Evidentc.Realization.Refusal.siteUnavailable (Evidentc.Backend.Target.rust)]
-/
#guard_msgs in
#eval Plan.check claims [.wgsl] planSmall

/-- Rust code is not generated from a plan sited in WGSL. -/
theorem planApprox_rust_refused :
    Plan.toRust? planApprox fixedLowering "scale" = .error [.siteMismatch .wgsl .rust] :=
  Plan.toRust?_wgsl planApprox fixedLowering "scale" rfl

theorem siteMismatch_kind (a b : Site) : (Refusal.siteMismatch a b).kind = .capability := rfl

/--
info: Except.error [Evidentc.Realization.Refusal.siteMismatch (Evidentc.Backend.Target.wgsl) (Evidentc.Backend.Target.rust)]
-/
#guard_msgs in
#eval (Plan.toRust? planApprox fixedLowering "scale").map (·.print)

/-! ## 5. Another realization than the one named -/

-- The lowering of the chosen realization is accepted, for each plan that chose `split`.
example := Plan.toRust? planFull splitLowering "scale"
example := Plan.toRust? planSmallSplit splitLowering "scale"

/--
error: Application type mismatch: The argument
  directLowering
has type
  Lowering direct
but is expected to have type
  Lowering planFull.chosen
in the application
  Plan.toRust? planFull directLowering
-/
#guard_msgs in
example := Plan.toRust? planFull directLowering "scale"

/-! ## 6. The same name with another meaning -/

/-- `direct`, under the name and the claim id of `split`. -/
def impostor : Realization Site scale :=
  { direct with name := "split", claim := "scale.split.realizes" }

theorem impostor_named_split : impostor.name = split.name ∧ impostor.claim = split.claim :=
  ⟨rfl, rfl⟩

/-- The name does not give `impostor` the domain of `split`. -/
theorem impostor_not_fit_full : ¬ Fit needFull impostor := fun h =>
  have : 7 * 613566757 < 2 ^ 32 := h.covers 613566757 (show 613566757 < 2 ^ 32 by decide)
  absurd this (by decide)

/--
error: Type mismatch
  planFull.fit
has type
  Fit needFull planFull.chosen
but is expected to have type
  Fit needFull impostor
-/
#guard_msgs in
example : Plan scale needFull where
  chosen := impostor
  fit := planFull.fit

/-- `impostor` serves the small range, as `direct` does. -/
def planImpostor : Plan scale needSmall where
  chosen := impostor
  fit := { covers := fun a (h : a < 65536) => show 7 * a < 2 ^ 32 by omega,
           guarantee := rfl, site := rfl }

/--
error: Application type mismatch: The argument
  splitLowering
has type
  Lowering split
but is expected to have type
  Lowering planImpostor.chosen
in the application
  Plan.toRust? planImpostor splitLowering
-/
#guard_msgs in
example := Plan.toRust? planImpostor splitLowering "scale"

/-- A limit of the check, stated and not hidden: the claim of `split` passes for a plan that
chose `impostor`, because `impostor` states that claim id. -/
theorem planImpostor_check :
    Plan.check [proven "scale.split.realizes"] [.rust] planImpostor = .ok () := rfl

end Evidentc.Realization.Negative
