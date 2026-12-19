import Evidentc.Realization.Examples

/-!
# Negative controls

Ways to pair a model, a need, a realization and a lowering that must not be accepted, on the
fixtures
of `Evidentc.Realization.Examples`. Each is pinned by `#guard_msgs`. A pinned message shows
what the elaborator answers and is not a kernel-checked fact, so where the refusal is a fact
about the definitions, it is also a theorem (`¬ Fit …`, or the value of the check).

1. **A theorem about another model.** `half_realizes` proves `Realizes half …`. It is accepted
   in a realization of `half` (`halfRealization`) and rejected in a realization of `scale`:
   the statement names the model.
2. **An input range that is not covered.** `direct` is exact only where `7 * x` does not wrap.
   It does not fit the full range (`direct_not_fit_full`, at `613566757`), and the plan that
   passes the need's inputs as the domain's does not elaborate.
3. **An accuracy or evidence that is missing.** (a) `fixed` is within `2`, and does not fit a need for the exact
   value (`fixed_not_fit_exact`). (b) `Plan.check` reads the claim of the chosen realization
   and refuses with `unmetAssurance`, of kind `evidence`, when that claim is absent
   (`planSmall_unclaimed_refused`), when it is below the status the need requires
   (`planSmall_tested_refused`), and when only the claim of another realization has that
   status (`planSmall_other_claim_refused`: `split` proven does not stand for `direct`).
   (c) What a claim is about, and over which inputs, is decided by the assurance model. The
   requirement on the chosen realization's claim states no subject and no range, and a proven
   claim with the right id about some subject (`planSmall_subject_refused`) or over some
   range (`planSmall_ranged_refused`) does not stand for it. A further requirement of the
   need's profile states its subject and its range (`needSmallBitExact`): the plan passes
   with a claim about that subject over a range that covers (`planSmallBitExact_check`), and
   is refused with the same claim about another subject
   (`planSmallBitExact_other_subject_refused`), over a range that does not cover
   (`planSmallBitExact_narrow_refused`), or over two ranges that cover only together
   (`planSmallBitExact_two_ranges_refused`).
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

7. **A reading chosen by the implementer.** The readings are the use's: the interface is part
   of the need, and the convention is supplied by whoever asks for code. (a) A lowering has no
   reading of its own, so it cannot leave the computation out of the generated function and
   do it when the result is read: for the plain convention, the identity function is not a
   lowering of `split` (`identity_not_lowering_of_split`), and the attempt does not elaborate.
   (b) `answerInReading` is the identity implementation, which "realizes" `scale` exactly for
   an interface whose `readOut` computes `scale`. It is a realization for that interface
   only, and is rejected as the choice of a plan for a need with the plain interface. A need
   that stated such an interface would say so itself.
8. **Code from a plan that does not pass the check.** `Plan.toRust?` runs `Plan.check` first:
   with the claim of the chosen realization absent, it returns the refusal and no function
   (`planSmall_unchecked_no_code`).

A need that supplies no input is served by every realization with an admissible accuracy and
site, and the theorems say nothing about its function: that is what such a need asks, and no
control here rejects it.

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
  simp only [Accuracy.Holds, half, halfImpl, BitVec.toNat_udiv, BitVec.reduceToNat]

/-- The theorem is accepted where the model is `half`. -/
def halfRealization : Realization Site half wordInterface where
  name := "half"
  site := .rust
  claim := "half.realizes"
  domain := fun a => a < 2 ^ 32
  accuracy := .exact
  impl := halfImpl
  realizes := half_realizes

/--
error: Type mismatch
  half_realizes
has type
  Realizes half BitVec.toNat BitVec.toNat (fun a => a < 2 ^ 32) Accuracy.exact halfImpl
but is expected to have type
  Realizes scale wordInterface.readIn wordInterface.readOut (fun a => a < 2 ^ 32) Accuracy.exact halfImpl
-/
#guard_msgs in
example : Realization Site scale wordInterface where
  name := "half"
  site := .rust
  claim := "half.realizes"
  domain := fun a => a < 2 ^ 32
  accuracy := .exact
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
  fit := { covers := fun a (h : needFull.space a) => h, accuracy := rfl, site := rfl }

/-! ## 3. An accuracy or evidence that is missing -/

/-- Inputs below `65536`, exactly, in WGSL. -/
def needExactWgsl : Need Site Nat where
  interface := wordInterface
  space := fun a => a < 65536
  accuracy := .exact
  sites := fun s => s == .wgsl
  evidence := .proven
  profile := []

/-- (a) Within `2` does not give the exact value. -/
theorem fixed_not_fit_exact : ¬ Fit needExactWgsl fixed := fun h =>
  absurd h.accuracy (by decide)

/--
error: Tactic `decide` proved that the proposition
  fixed.accuracy.implies needExactWgsl.accuracy = true
is false
-/
#guard_msgs in
example : Plan scale needExactWgsl where
  chosen := fixed
  fit := { covers := fun _ h => h, accuracy := by decide, site := rfl }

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

/-- A range of the input, as the claims and the requirements below state it. -/
def inputs (lo hi : Int) : Assurance.Domain := ⟨[("x", ⟨lo, hi⟩)]⟩

/-- (c, i) The claim has the id of the chosen realization's claim, is proven, and is about a
subject. The plan's requirement names no subject, and reads the claims that name none. -/
theorem planSmall_subject_refused :
    Plan.check [{ proven "scale.direct.realizes" with subject := some "half" }] [.rust]
        planSmall =
      .error [.unmetAssurance { claim := "scale.direct.realizes", required := .proven }] := rfl

/-- (c, ii) The claim has the id, is proven, and is over a range. The plan's requirement asks
for no range, and a claim over a range does not cover it. -/
theorem planSmall_ranged_refused :
    Plan.check [{ proven "scale.direct.realizes" with domain := some (inputs 0 65535) }] [.rust]
        planSmall =
      .error [.unmetAssurance { claim := "scale.direct.realizes", required := .proven }] := rfl

/-- What `needSmallBitExact` requires beside the chosen realization's claim: `bit_exact`
proven, about `scale`, on the inputs from `0` to `65535`. -/
def bitExact : Assurance.Requirement :=
  { claim := "bit_exact", required := .proven, subject := some "scale",
    domain := some (inputs 0 65535) }

/-- `needSmall`, with a further requirement that states its subject and its range. -/
def needSmallBitExact : Need Site Nat := { needSmall with profile := [bitExact] }

def planSmallBitExact : Plan scale needSmallBitExact where
  chosen := direct
  fit := { covers := fun a (h : a < 65536) => show 7 * a < 2 ^ 32 by omega,
           accuracy := rfl, site := rfl }

/-- The claim `bit_exact`, proven, about `subject`, on the inputs from `lo` to `hi`. -/
def bitExactClaim (subject : String) (lo hi : Int) : Assurance.Claim :=
  { proven "bit_exact" with subject := some subject, domain := some (inputs lo hi) }

/-- The positive case: a claim about `scale` over a range that covers the asked one. -/
theorem planSmallBitExact_check :
    Plan.check [proven "scale.direct.realizes", bitExactClaim "scale" 0 4294967295] [.rust]
      planSmallBitExact = .ok () := rfl

/-- (c, iii) The same claim about another subject is not read. -/
theorem planSmallBitExact_other_subject_refused :
    Plan.check [proven "scale.direct.realizes", bitExactClaim "half" 0 4294967295] [.rust]
      planSmallBitExact = .error [.unmetAssurance bitExact] := rfl

/-- (c, iv) A claim about `scale` over a range that does not cover the asked one does not
support the requirement. -/
theorem planSmallBitExact_narrow_refused :
    Plan.check [proven "scale.direct.realizes", bitExactClaim "scale" 0 100] [.rust]
      planSmallBitExact = .error [.unmetAssurance bitExact] := rfl

/-- (c, v) Two claims whose ranges cover the asked one only together do not support it: the
assurance model has no union of ranges. -/
theorem planSmallBitExact_two_ranges_refused :
    Plan.check [proven "scale.direct.realizes", bitExactClaim "scale" 0 40000,
        bitExactClaim "scale" 40001 65535] [.rust]
      planSmallBitExact = .error [.unmetAssurance bitExact] := rfl

/--
info: Except.error [Evidentc.Realization.Refusal.unmetAssurance
   { claim := "scale.direct.realizes",
     required := Evident.Verification.Assurance.Status.proven,
     subject := none,
     domain := none }]
-/
#guard_msgs in
#eval Plan.check [tested "scale.direct.realizes"] [.rust] planSmall

/--
info: Except.error [Evidentc.Realization.Refusal.unmetAssurance
   { claim := "scale.direct.realizes",
     required := Evident.Verification.Assurance.Status.proven,
     subject := none,
     domain := none }]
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
           accuracy := rfl, site := by decide }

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
    Plan.toRust? claims [.wgsl] planApprox fixedLowering "scale" =
      .error [.siteMismatch .wgsl .rust] :=
  Plan.toRust?_wgsl planApprox fixedLowering "scale" rfl rfl

theorem siteMismatch_kind (a b : Site) : (Refusal.siteMismatch a b).kind = .capability := rfl

/--
info: Except.error [Evidentc.Realization.Refusal.siteMismatch (Evidentc.Backend.Target.wgsl) (Evidentc.Backend.Target.rust)]
-/
#guard_msgs in
#eval (Plan.toRust? claims [.wgsl] planApprox fixedLowering "scale").map (·.print)

/-! ## 5. Another realization than the one named -/

-- The lowering of the chosen realization is accepted, for each plan that chose `split`.
example := Plan.toRust? claims [.rust] planFull splitLowering "scale"
example := Plan.toRust? claims [.rust] planSmallSplit splitLowering "scale"

/--
error: Application type mismatch: The argument
  directLowering
has type
  Lowering wordConvention direct
but is expected to have type
  Lowering wordConvention planFull.chosen
in the application
  Plan.toRust? claims [Backend.Target.rust] planFull directLowering
-/
#guard_msgs in
example := Plan.toRust? (conv := wordConvention) claims [.rust] planFull directLowering "scale"

/-! ## 6. The same name with another meaning -/

/-- `direct`, under the name and the claim id of `split`. -/
def impostor : Realization Site scale wordInterface :=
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
           accuracy := rfl, site := rfl }

/--
error: Application type mismatch: The argument
  splitLowering
has type
  Lowering wordConvention split
but is expected to have type
  Lowering wordConvention planImpostor.chosen
in the application
  Plan.toRust? claims [Backend.Target.rust] planImpostor splitLowering
-/
#guard_msgs in
example :=
  Plan.toRust? (conv := wordConvention) claims [.rust] planImpostor splitLowering "scale"

/-- A limit of the check, stated and not hidden: the claim of `split` passes for a plan that
chose `impostor`, because `impostor` states that claim id. -/
theorem planImpostor_check :
    Plan.check [proven "scale.split.realizes"] [.rust] planImpostor = .ok () := rfl

/-! ## 7. A reading chosen by the implementer -/

def idImpl (x : BitVec 32) : BitVec 32 := x

model_frontend idModel from idImpl

/-- (a) For the plain convention, no lowering of `split` has the identity as its frontend
model: at `10` the identity returns `10`, and `split` returns `7`. -/
theorem identity_not_lowering_of_split :
    ¬ ∃ l : Lowering wordConvention split, l.model = idModel := fun ⟨l, h⟩ => by
  have := l.agrees (10 : BitVec 32)
  rw [h] at this
  have h10 : idModel.denote [(10 : BitVec 32)] = splitImpl 10 := this
  have hne : idModel.denote [(10 : BitVec 32)] ≠ splitImpl 10 := by decide
  exact hne h10

/--
error: Type mismatch
  idModel.denote_eq
has type
  ∀ (x : BitVec 32), idModel.denote [x] = idImpl x
but is expected to have type
  ∀ (x : wordInterface.ρ), wordConvention.read (idModel.denote (wordConvention.args x)) = split.impl x
-/
#guard_msgs in
example : Lowering wordConvention split where
  model := idModel
  arity := fun _ => rfl
  agrees := idModel.denote_eq

/-- An interface whose reading of the result computes the model. -/
def answerInterface : Interface Nat where
  ρ := BitVec 32
  σ := BitVec 32
  readIn := BitVec.toNat
  readOut := fun w => scale w.toNat

/-- (b) The identity implementation, exact for `answerInterface`: the reading does the work.
It is accepted as a realization for that interface. -/
def answerInReading : Realization Site scale answerInterface where
  name := "identity"
  site := .rust
  claim := "scale.identity.realizes"
  domain := fun a => a < 2 ^ 32
  accuracy := .exact
  impl := fun x => x
  realizes := ⟨representable, fun _ _ => rfl⟩

/--
error: Type mismatch
  answerInReading
has type
  Realization Site scale answerInterface
but is expected to have type
  Realization Site scale needFull.interface
-/
#guard_msgs in
example : Realization Site scale needFull.interface := answerInReading

/--
error: Type mismatch
  answerInReading
has type
  Realization Site scale answerInterface
but is expected to have type
  Realization Site scale needFull.interface
-/
#guard_msgs in
example : Plan scale needFull where
  chosen := answerInReading
  fit := { covers := fun _ h => h, accuracy := rfl, site := rfl }

/-! ## 8. Code from a plan that does not pass the check -/

/-- The claim of `direct` is absent: no function, and the refusal of the check. -/
theorem planSmall_unchecked_no_code :
    Plan.toRust? [] [.rust] planSmall directLowering "scale" =
      .error [.unmetAssurance { claim := "scale.direct.realizes", required := .proven }] := rfl

/--
info: Except.error [Evidentc.Realization.Refusal.unmetAssurance
   { claim := "scale.direct.realizes",
     required := Evident.Verification.Assurance.Status.proven,
     subject := none,
     domain := none }]
-/
#guard_msgs in
#eval (Plan.toRust? [] [.rust] planSmall directLowering "scale").map (·.print)

end Evidentc.Realization.Negative
