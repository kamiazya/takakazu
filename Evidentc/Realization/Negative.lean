import Evidentc.Realization.Examples

/-!
# Negative controls

Ways to pair a model, a need, a realization, a lowering and claims that must not be accepted,
on the fixtures of `Evidentc.Realization.Examples`. There are three kinds of control here:

* a theorem, checked by the kernel: `¬ Fit …`, a statement for every list of claims, or the
  refusal of a name;
* a pinned message (`#guard_msgs`), which shows what the elaborator answers to something that
  cannot be written, and is not a kernel-checked fact;
* an evaluated outcome of `Plan.check` (`#guard`, with `refuses` and `passes`). The check
  compares the subject of a claim with the text that the printer gives, and the kernel does
  not evaluate the printer, so the outcome of the check on particular claims is evaluated by
  compiled code and is not a theorem. What holds for every list of claims is a theorem of
  `Evidentc.Realization.Plan` (`Plan.check_evidence`, `Plan.check_invalidName`,
  `Plan.toRust?_checked`), and its instances here are named.

1. **A theorem about another model.** `half_realizes` proves `Realizes half …`. It is accepted
   in a realization of `half` (`halfRealization`) and rejected in a realization of `scale`:
   the statement names the model.
2. **An input range that is not covered.** `direct` is exact only where `7 * x` does not wrap.
   It does not fit the full range (`direct_not_fit_full`, at `613566757`), and the plan that
   passes the need's inputs as the domain's does not elaborate.
3. **An accuracy or evidence that is missing.** (a) `fixed` is within `2`, and does not fit a
   need for the exact value (`fixed_not_fit_exact`). (b) `Plan.check` refuses with
   `unmetAssurance`, of kind `evidence`, when no claim is at hand, when the claim about the
   generated code is tested and the need requires it proven, and when the claim carries an
   assumption. (c) **What the claim is about.** The requirement states the subject and the
   range that the check computed. The claim that states them is the positive case. The same
   claim is refused when it states no subject, when it states no range, when it is about the
   same text at the other site, about the text of another function, over a range that does
   not cover the arguments of the use, or when two claims cover that range only together.
   `planSmall_evidence` is the statement for every list of claims. (d) A further requirement
   of the need, with the subject and the range that the need states (`needSmallBitExact`).
4. **A target that does not match.** On the need's side, `direct` runs in Rust and does not fit
   a need that admits WGSL only (`direct_not_fit_wgsl`). On the environment's side,
   `Plan.check` refuses a plan whose site is not available with `siteUnavailable`, of kind
   `capability`, and reports it together with an unmet requirement. `Plan.toRust?` refuses a
   plan sited in WGSL.
5. **Another realization than the one named.** A plan generates code from a lowering of its
   chosen realization only: the lowering of `direct` is rejected for `planFull`, which chose
   `split`. The lowering of `split` is accepted for both plans that chose it.
6. **The same name and claim id with another meaning.** `impostor` is `direct` under the name
   and the claim id of `split`. A name does not identify a realization: `impostor` does not
   fit the full range (`impostor_not_fit_full`), the fit proved for `split` is rejected for
   it, and a plan that chose it (`planImpostor`, for the small range) does not take the
   lowering of `split`. **The claim of `split` does not let the impostor pass**: that claim
   is about the text of `split`, and the check requires a claim about the text generated for
   the impostor (`planImpostor_evidence`, for every list of claims; the refusal with the
   claims of `Examples` is evaluated).
7. **A reading chosen by the implementer.** The readings are the use's: the interface is part
   of the need, and the convention is supplied by whoever asks for code. (a) A lowering has no
   reading of its own, so it cannot leave the computation out of the generated function and
   do it when the result is read: for the plain convention, the identity function is not a
   lowering of `split` (`identity_not_lowering_of_split`), and the attempt does not elaborate.
   (b) `answerInReading` is the identity implementation, which "realizes" `scale` exactly for
   an interface whose `readOut` computes `scale`. It is a realization for that interface
   only, and is rejected as the choice of a plan for a need with the plain interface. A need
   that stated such an interface would say so itself.
8. **Code from a plan that does not pass the check.** `Plan.toRust?` returns only the function
   with which the plan passed the check (`Plan.toRust?_checked`): with no claim at hand, it
   returns the refusal and no function.
9. **A function name that injects code.** The printers put the name into the text as it is
   written. A name that is not one the printers may emit gives no code in either target,
   whatever the claims (`injecting_name_refused_rust`, `injecting_name_refused_wgsl`,
   `no_rust_code_under_injecting_name`, `no_wgsl_code_under_injecting_name`), also when a
   claim is about the very text that such a name would print.
10. **A level that is not a guarantee.** A need cannot ask for `refuted` or `unknown`: the
    level of a need and of a further requirement is a `Level`, which has neither, and the
    attempts do not elaborate. A refuted or unknown claim about the generated code does not
    let a plan pass at any level that can be asked (`weak_claim_refused`, evaluated;
    `Plan.check_evidence` and `Further.satisfied_witness` are the statements for every
    input).

A need that supplies no input is served by every realization with an admissible accuracy and
site, and the theorems say nothing about its function: that is what such a need asks, and no
control here rejects it.

**What remains, stated and not hidden.** The subject fixes the code, and the claim id stays a
convention. A claim with the id that `impostor` states, issued about the text generated for
`impostor`, lets `planImpostor` pass (`#guard` in section 6): the check cannot tell who
issued a claim or what the issuer meant by the id. Two realizations with one id and one
generated text are not told apart by the evidence.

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

/-- A proven claim with the id `id`, which states neither a subject nor a range. -/
def proven (id : String) : Assurance.Claim :=
  { id, status := .proven, evidence := "", scope := "", premises := [], assumptions := [] }

/-- The check refuses, with exactly these refusals. -/
def refuses (r : Except (List Refusal) Code) (refusals : List Refusal) : Bool :=
  match r with
  | .error e => e == refusals
  | .ok _ => false

/-- The check passes. -/
def passes (r : Except (List Refusal) Code) : Bool :=
  match r with
  | .ok _ => true
  | .error _ => false

/-- The refusal for the requirement that a claim with the id `id` is proven about the text
`code` at `site`, for the parameter `x` from `lo` to `hi`. -/
def unmet (id : String) (site : Site) (code : String) (lo hi : Int) : Refusal :=
  .unmetAssurance { claim := id, required := .proven, subject := some (subject site code),
                    domain := some (inputs lo hi) }

/-- What `planSmall` requires: the claim of `direct`, proven, about the text printed for
`direct` in Rust, for `x` from `0` to `65535`. The check computes it; it is written out here
to compare with. -/
def directUnmet : Refusal := unmet "scale.direct.realizes" .rust directRust 0 65535

/-- The check of `planSmall` with the claims `cs`, where Rust is available. -/
def checkSmall (cs : List Assurance.Claim) : Except (List Refusal) Code :=
  Plan.check cs [.rust] planSmall directLowering boundsSmall "scale"

-- (b, i) No claim is at hand.
#guard refuses (checkSmall []) [directUnmet]

-- (b, ii) The claim about the generated code is tested, and the need requires it proven.
#guard refuses
  (checkSmall [{ provenAbout "scale.direct.realizes" .rust directRust 0 65535 with
    status := .tested }]) [directUnmet]

-- (b, iii) The claim is proven and names an assumption: the check allows none.
#guard refuses
  (checkSmall [{ provenAbout "scale.direct.realizes" .rust directRust 0 65535 with
    assumptions := ["no-overflow"] }]) [directUnmet]

theorem unmetAssurance_kind (r : Assurance.Requirement) :
    (Refusal.unmetAssurance r).kind = .evidence := rfl

/-! ### (c) What the claim is about -/

-- The positive case: the claim states the id, the text that is printed at the plan's site,
-- and a range that covers the arguments of the use.
#guard passes (checkSmall [provenAbout "scale.direct.realizes" .rust directRust 0 65535])
#guard passes (checkSmall [provenAbout "scale.direct.realizes" .rust directRust 0 613566756])

-- The claim has the id and states neither a subject nor a range.
#guard refuses (checkSmall [proven "scale.direct.realizes"]) [directUnmet]

-- The claim is about the right text and states no range: no range is not every input.
#guard refuses
  (checkSmall [{ provenAbout "scale.direct.realizes" .rust directRust 0 65535 with
    domain := none }]) [directUnmet]

-- The claim is over the right range and states no subject.
#guard refuses
  (checkSmall [{ provenAbout "scale.direct.realizes" .rust directRust 0 65535 with
    subject := none }]) [directUnmet]

-- The claim is about the same text at the other site.
#guard refuses (checkSmall [provenAbout "scale.direct.realizes" .wgsl directRust 0 65535])
  [directUnmet]

-- The claim is about the text of another function.
#guard refuses (checkSmall [provenAbout "scale.direct.realizes" .rust splitRust 0 65535])
  [directUnmet]

-- The claim is about the text under another name: the subject is the whole text.
#guard refuses
  (Plan.check [provenAbout "scale.direct.realizes" .rust directRust 0 65535] [.rust] planSmall
    directLowering boundsSmall "scale_seven")
  [unmet "scale.direct.realizes" .rust
    "pub fn scale_seven(x: u32) -> u32 {\n    x.wrapping_mul(7u32) / 10u32\n}" 0 65535]

-- The claim is over a range that does not cover the arguments of the use.
#guard refuses (checkSmall [provenAbout "scale.direct.realizes" .rust directRust 0 100])
  [directUnmet]

-- The claim names another variable than the parameter of the generated function.
#guard refuses
  (checkSmall [{ provenAbout "scale.direct.realizes" .rust directRust 0 65535 with
    domain := some ⟨[("y", ⟨0, 65535⟩)]⟩ }]) [directUnmet]

-- Two claims whose ranges cover the arguments only together: the assurance model has no
-- union of ranges.
#guard refuses
  (checkSmall [provenAbout "scale.direct.realizes" .rust directRust 0 40000,
    provenAbout "scale.direct.realizes" .rust directRust 40001 65535]) [directUnmet]

-- The claim of another realization: `split` proven, about the text of `split`, does not
-- stand for `direct`.
#guard refuses (checkSmall [provenAbout "scale.split.realizes" .rust splitRust 0 4294967295])
  [directUnmet]

-- The same claim is accepted for the plan that chose `split` for the same need: the need does
-- not say whose claim is read, the plan does.
#guard passes
  (Plan.check [provenAbout "scale.split.realizes" .rust splitRust 0 4294967295] [.rust]
    planSmallSplit splitLowering boundsSmall "scale")

/-- For every list of claims and of sites: when `planSmall` passes the check with the function
`code`, a claim at hand has the id of `direct`, is about `code` in Rust, and states a range
that contains every argument below `65536` as the value of `x`. -/
theorem planSmall_evidence {cs : List Assurance.Claim} {available : List Site} {name : String}
    {code : Code}
    (h : Plan.check cs available planSmall directLowering boundsSmall name = .ok code) :
    ∃ claim ∈ cs, claim.id = "scale.direct.realizes" ∧
      claim.subject = some (subject .rust code.print) ∧
      ∃ E, claim.domain = some E ∧
        ∀ x : BitVec 32, x.toNat < 65536 → E.Holds (assignment ["x"] [x]) := by
  obtain ⟨claim, hc, hid, hsub, _, _, _, _, E, hE, hin⟩ := Plan.check_evidence h
  exact ⟨claim, hc, hid, hsub, E, hE, hin⟩

/-! ### (d) A further requirement of the need -/

/-- What `needSmallBitExact` requires beside the chosen realization's claim: `bit_exact`
proven, about `scale`, on the inputs from `0` to `65535`. The subject and the range are the
need's own statement. -/
def bitExact : Further :=
  { claim := "bit_exact", required := .proven, subject := some "scale",
    domain := some (inputs 0 65535) }

/-- `needSmall`, with a further requirement that states its subject and its range. -/
def needSmallBitExact : Need Site Nat := { needSmall with profile := [bitExact] }

def planSmallBitExact : Plan scale needSmallBitExact where
  chosen := direct
  fit := { covers := fun a (h : a < 65536) => show 7 * a < 2 ^ 32 by omega,
           accuracy := rfl, site := rfl }

def directLoweringBitExact : Lowering wordConvention planSmallBitExact.chosen := directLowering

def boundsSmallBitExact : Bounds needSmallBitExact wordConvention where
  intervals := [⟨0, 65535⟩]
  inside := fun x (h : x.toNat < 65536) => within_word x ⟨by omega, by omega⟩

/-- The claim `bit_exact`, proven, about `subject`, on the inputs from `lo` to `hi`. -/
def bitExactClaim (subject : String) (lo hi : Int) : Assurance.Claim :=
  { proven "bit_exact" with subject := some subject, domain := some (inputs lo hi) }

/-- The check of `planSmallBitExact` with the claim of `direct` and the claims `cs`. -/
def checkBitExact (cs : List Assurance.Claim) : Except (List Refusal) Code :=
  Plan.check (provenAbout "scale.direct.realizes" .rust directRust 0 65535 :: cs) [.rust]
    planSmallBitExact directLoweringBitExact boundsSmallBitExact "scale"

-- The positive case: a claim about `scale` over a range that covers the asked one.
#guard passes (checkBitExact [bitExactClaim "scale" 0 4294967295])

-- The same claim about another subject is not read.
#guard refuses (checkBitExact [bitExactClaim "half" 0 4294967295])
  [.unmetAssurance bitExact.toRequirement]

-- A claim about `scale` over a range that does not cover the asked one.
#guard refuses (checkBitExact [bitExactClaim "scale" 0 100])
  [.unmetAssurance bitExact.toRequirement]

-- Two claims whose ranges cover the asked one only together.
#guard refuses (checkBitExact [bitExactClaim "scale" 0 40000, bitExactClaim "scale" 40001 65535])
  [.unmetAssurance bitExact.toRequirement]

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

-- The environment's side: Rust is not available.
#guard refuses (Plan.check claims [.wgsl] planSmall directLowering boundsSmall "scale")
  [.siteUnavailable .rust]

theorem siteUnavailable_kind (s : Site) : (Refusal.siteUnavailable s).kind = .capability := rfl

-- Every refusal is reported, the site first.
#guard refuses (Plan.check [] [] planSmall directLowering boundsSmall "scale")
  [.siteUnavailable .rust, directUnmet]

-- Rust code is not returned from a plan sited in WGSL (`Plan.toRust?_wgsl` is the theorem).
#guard (match Plan.toRust? claims [.wgsl] planApprox fixedLowering boundsApprox "scale" with
  | .error e => e == [.siteMismatch .wgsl .rust]
  | .ok _ => false)

theorem siteMismatch_kind (a b : Site) : (Refusal.siteMismatch a b).kind = .capability := rfl

/-! ## 5. Another realization than the one named -/

-- The lowering of the chosen realization is accepted, for each plan that chose `split`.
example := Plan.toRust? claims [.rust] planFull splitLowering boundsFull "scale"
example := Plan.toRust? claims [.rust] planSmallSplit splitLowering boundsSmall "scale"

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
example := Plan.toRust? (conv := wordConvention) claims [.rust] planFull directLowering
  boundsFull "scale"

/-! ## 6. The same name and claim id with another meaning -/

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
  Plan.toRust? (conv := wordConvention) claims [.rust] planImpostor splitLowering boundsSmall
    "scale"

/-- The lowering of `impostor`: the frontend model of `direct`, whose implementation it has. -/
def impostorLowering : Lowering wordConvention planImpostor.chosen where
  model := directModel
  arity := fun _ => rfl
  agrees := directModel.denote_eq

-- The claim of `split` does not let the impostor pass, although the impostor states the
-- claim id of `split`: the claim is about the text of `split`, and the check requires a
-- claim about the text generated for the impostor, which is that of `direct`.
#guard refuses
  (Plan.check [provenAbout "scale.split.realizes" .rust splitRust 0 4294967295] [.rust]
    planImpostor impostorLowering boundsSmall "scale")
  [unmet "scale.split.realizes" .rust directRust 0 65535]

-- Nor with every claim of `Examples` at hand.
#guard refuses (Plan.check claims [.rust] planImpostor impostorLowering boundsSmall "scale")
  [unmet "scale.split.realizes" .rust directRust 0 65535]

/-- For every list of claims and of sites: when the plan that chose `impostor` passes the
check with the function `code`, a claim at hand is about `code`, the function generated from
the implementation of `impostor`. A claim about another text does not serve, whatever its
id. -/
theorem planImpostor_evidence {cs : List Assurance.Claim} {available : List Site}
    {name : String} {code : Code}
    (h : Plan.check cs available planImpostor impostorLowering boundsSmall name = .ok code) :
    ∃ claim ∈ cs, claim.id = "scale.split.realizes" ∧
      claim.subject = some (subject .rust code.print) := by
  obtain ⟨claim, hc, hid, hsub, _⟩ := Plan.check_evidence h
  exact ⟨claim, hc, hid, hsub⟩

-- What remains: the id is a convention. A claim with the id that `impostor` states, issued
-- about the text generated for `impostor`, lets the plan pass.
#guard passes
  (Plan.check [provenAbout "scale.split.realizes" .rust directRust 0 65535] [.rust]
    planImpostor impostorLowering boundsSmall "scale")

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

-- No claim is at hand: no function, and the refusal of the check.
#guard (match Plan.toRust? [] [.rust] planSmall directLowering boundsSmall "scale" with
  | .error e => e == [directUnmet]
  | .ok _ => false)

/-! ## 9. A function name that injects code -/

/-- A name that closes the signature, gives a body, and opens a second function. -/
def injecting : String := "scale(x: u32) -> u32 {\n    x\n}\npub fn unused"

theorem injecting_invalid : Target.validName injecting = false := by decide

theorem invalidName_kind (n : String) : (Refusal.invalidName n).kind = .precondition := rfl

/-- The check refuses the name for a plan sited in Rust, whatever the claims and the sites. -/
theorem injecting_name_refused_rust (cs : List Assurance.Claim) (available : List Site) :
    ∃ refusals, Plan.check cs available planSmall directLowering boundsSmall injecting =
        .error refusals ∧ Refusal.invalidName injecting ∈ refusals :=
  Plan.check_invalidName cs available planSmall directLowering boundsSmall injecting_invalid

/-- The check refuses the name for a plan sited in WGSL, whatever the claims and the sites. -/
theorem injecting_name_refused_wgsl (cs : List Assurance.Claim) (available : List Site) :
    ∃ refusals, Plan.check cs available planApprox fixedLowering boundsApprox injecting =
        .error refusals ∧ Refusal.invalidName injecting ∈ refusals :=
  Plan.check_invalidName cs available planApprox fixedLowering boundsApprox injecting_invalid

/-- No Rust function is returned under the name, whatever the claims and the sites. -/
theorem no_rust_code_under_injecting_name (cs : List Assurance.Claim) (available : List Site)
    (f : Rust.U32FnDef) :
    Plan.toRust? cs available planSmall directLowering boundsSmall injecting ≠ .ok f := by
  intro h
  have hname := Plan.toRust?_name h
  rw [hname.1, injecting_invalid] at hname
  exact absurd hname.2 (by decide)

/-- No WGSL function is returned under the name, whatever the claims and the sites. -/
theorem no_wgsl_code_under_injecting_name (cs : List Assurance.Claim) (available : List Site)
    (f : Wgsl.U32FnDef) :
    Plan.toWgsl? cs available planApprox fixedLowering boundsApprox injecting ≠ .ok f := by
  intro h
  have hname := Plan.toWgsl?_name h
  rw [hname.1, injecting_invalid] at hname
  exact absurd hname.2 (by decide)

-- The refusal is the name alone: nothing is generated, so no requirement is evaluated. Also
-- with a claim about the very text that the name would print.
#guard refuses (Plan.check claims [.rust] planSmall directLowering boundsSmall injecting)
  [.invalidName injecting]
#guard refuses
  (Plan.check [provenAbout "scale.direct.realizes" .rust
      ("pub fn " ++ injecting ++ "(x: u32) -> u32 {\n    x.wrapping_mul(7u32) / 10u32\n}")
      0 65535] [.rust] planSmall directLowering boundsSmall injecting)
  [.invalidName injecting]
#guard refuses (Plan.check claims [.wgsl] planApprox fixedLowering boundsApprox injecting)
  [.invalidName injecting]

-- Other names that are not identifiers of the targets: a line break, a keyword, an
-- uppercase letter, the empty name.
#guard ["scale\n", "fn", "Scale", "", "scale() {"].all fun n =>
  refuses (Plan.check claims [.rust] planSmall directLowering boundsSmall n) [.invalidName n]

/-! ## 10. A level that is not a guarantee -/

/--
error: Unknown constant `Evident.Computation.Level.refuted`

Note: Inferred this name from the expected resulting type of `.refuted`:
  Level
-/
#guard_msgs in
example : Need Site Nat := { needSmall with evidence := .refuted }

/--
error: Type mismatch
  Assurance.Status.unknown
has type
  Assurance.Status
but is expected to have type
  Level
-/
#guard_msgs in
example : Need Site Nat := { needSmall with evidence := Assurance.Status.unknown }

/--
error: Unknown constant `Evident.Computation.Level.refuted`

Note: Inferred this name from the expected resulting type of `.refuted`:
  Level
-/
#guard_msgs in
example : Further := { claim := "bit_exact", required := .refuted }

/--
error: Application type mismatch: The argument
  { claim := "bit_exact", required := Assurance.Status.refuted }
has type
  Assurance.Requirement
but is expected to have type
  Further
in the application
  List.cons { claim := "bit_exact", required := Assurance.Status.refuted }
-/
#guard_msgs in
example : Need Site Nat :=
  { needSmall with profile := [({ claim := "bit_exact", required := .refuted } :
    Assurance.Requirement)] }

/-- `needSmall` at the level `l`. -/
def needSmallAt (l : Level) : Need Site Nat := { needSmall with evidence := l }

def planSmallAt (l : Level) : Plan scale (needSmallAt l) where
  chosen := direct
  fit := { covers := fun a (h : a < 65536) => show 7 * a < 2 ^ 32 by omega,
           accuracy := rfl, site := rfl }

def boundsSmallAt (l : Level) : Bounds (needSmallAt l) wordConvention where
  intervals := [⟨0, 65535⟩]
  inside := fun x (h : x.toNat < 65536) => within_word x ⟨by omega, by omega⟩

/-- At every level that can be asked, a claim about the generated code whose status is
`refuted` or `unknown` does not let the plan pass. Evaluated. -/
def weak_claim_refused : Bool :=
  [Level.proven, .tested, .assumed].all fun l =>
    [Assurance.Status.refuted, .unknown].all fun s =>
      !passes (Plan.check
        [{ provenAbout "scale.direct.realizes" .rust directRust 0 65535 with status := s }]
        [.rust] (planSmallAt l) (directLowering : Lowering wordConvention (planSmallAt l).chosen)
        (boundsSmallAt l) "scale")

#guard weak_claim_refused

-- The levels are not vacuous: a tested claim serves a need that asks for `tested`, and an
-- assumed claim does not serve a need that asks for `assumed`, since the check allows no
-- assumption.
#guard passes (Plan.check
  [{ provenAbout "scale.direct.realizes" .rust directRust 0 65535 with status := .tested }]
  [.rust] (planSmallAt .tested)
  (directLowering : Lowering wordConvention (planSmallAt .tested).chosen)
  (boundsSmallAt .tested) "scale")
#guard !passes (Plan.check
  [{ provenAbout "scale.direct.realizes" .rust directRust 0 65535 with status := .assumed }]
  [.rust] (planSmallAt .assumed)
  (directLowering : Lowering wordConvention (planSmallAt .assumed).chosen)
  (boundsSmallAt .assumed) "scale")

end Evidentc.Realization.Negative
