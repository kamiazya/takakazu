import Evidentc.Realization.Examples

/-!
# Negative controls

Ways to pair a model, a need, a realization, a lowering, a request and claims that must not
be accepted, on the fixtures of `Evidentc.Realization.Examples`. There are three kinds of
control here:

* a theorem, checked by the kernel: `¬ Fit …`, or that a plan is refused, for every list of
  sites and every function name (`Refused`), or a statement for every list of claims;
* a pinned message (`#guard_msgs`), which shows what the elaborator answers to something that
  cannot be written, and is not a kernel-checked fact;
* an evaluated outcome of `Plan.check` (`#guard`, with `refuses` and `passes`), by compiled
  code.

**Which rejection is which.** The check compares the subject of a claim with the text that
the printer gives, and the kernel does not evaluate the printer. A rejection that does not
depend on that text is a theorem here, from `Plan.check_refused`, `Plan.check_refused_further`
and `Plan.check_refused_site`: no claim, a tested claim where proven is asked, a claim that
rests on an assumption, another id, no subject, no range, the other site, a narrower range,
another variable, a range split in two, a refuted, unknown or assumed claim, a further
requirement that is not met, and a site that is not available. Three kinds of outcome depend
on the printed text and are evaluated by `#guard` only: that a correctly stated claim passes
(the positive cases), that a claim about the text of another function is refused (which
includes the impostor of section 6), and that a claim about the text under another function
name is refused. The exact list of refusals that the check returns is also evaluated, where
it is shown.

1. **A theorem about another model.** `half_realizes` proves `Realizes half …`. It is accepted
   in a realization of `half` (`halfRealization`) and rejected in a realization of `scale`:
   the statement names the model.
2. **An input range that is not covered.** `direct` is exact only where `7 * x` does not wrap.
   It does not fit the full range (`direct_not_fit_full`, at `613566757`), and the plan that
   passes the need's inputs as the domain's does not elaborate.
3. **An accuracy or evidence that is missing.** (a) `fixed` is within `2`, and does not fit a
   need for the exact value (`fixed_not_fit_exact`). (b) The plan is refused when no claim is
   at hand, when the claim about the generated code is tested and the request asks it
   proven, and when the claim carries an assumption (`small_no_claim`, `small_tested`,
   `small_assumption`). (c) **What the claim is about.** The requirement states the subject
   and the range that the check computed. The claim that states them is the positive case
   (`#guard`). The plan is refused when the claim has another id, states no subject, states
   no range, is about the other site, is over a range that does not cover the arguments of
   the use, names another variable, or when two claims cover that range only together
   (`small_other_id`, `small_bare`, `small_no_subject`, `small_no_range`, `small_other_site`,
   `small_narrow`, `small_other_variable`, `small_two_ranges`); and, evaluated, when it is
   about the text of another function or the text under another name. `planSmall_evidence`
   is the statement for every list of claims. (d) A further requirement of the request, with
   the subject and the range that the request states (`askBitExact`): `bitExact_other_subject`,
   `bitExact_narrow`, `bitExact_two_ranges`.
4. **A target that does not match.** The plan chooses the site, and a realization names none.
   On the need's side, no contract fits at Rust a need that admits WGSL only
   (`wgsl_only_not_fit_rust`), while the contract of `direct` fits it at WGSL (an `example`).
   On the environment's side, a plan whose site is not available is refused
   (`small_site_unavailable`), with `siteUnavailable`, of kind `capability`, reported together
   with an unmet requirement (evaluated).
   `Plan.toRust?` refuses a plan sited in WGSL.
5. **Another realization than the one named.** A plan generates code from a lowering of the
   implementation of its chosen realization only: the lowering of `direct` is rejected for
   `planFull`, which chose `split`. The lowering of `split` is accepted for both plans that
   chose it.
6. **The same name and claim id with another meaning.** `impostor` is `direct` under the label
   of `split`, and the plan that chose it states the claim id of `split`. A label does not
   identify a realization: `impostor` does not
   fit the full range (`impostor_not_fit_full`), the fit proved for `split` is rejected for
   it, and a plan that chose it (`planImpostor`, for the small range) does not take the
   lowering of `split`. It takes the lowering of `direct` (`directLowering`), since a lowering
   is indexed by the implementation function and not by the label, so the refusal below rests
   on the subject alone. **The claim of `split` does not let the impostor pass**: that claim
   is about the text of `split`, and the check requires a claim about the text generated for
   the impostor (`planImpostor_evidence`, for every list of claims; the refusal with the
   claims of `Examples` depends on the printed text and is evaluated). The label plays no part
   in `Plan.check`, and the claim id is text that each plan writes: `planImpostor` is
   `planSmall` up to the label, with the claim id of `split`, and the check still refuses
   the claim of `split` by its subject.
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
   with which the plan passed the check (`Plan.toRust?_checked`): with no claim at hand, no
   function is returned, for every list of sites and every name (`small_no_code`).
9. **A function name that injects code.** The printers put the name into the text as it is
   written. A name that is not one the printers may emit gives no code in either target,
   whatever the claims (`injecting_name_refused_rust`, `injecting_name_refused_wgsl`,
   `no_rust_code_under_injecting_name`, `no_wgsl_code_under_injecting_name`), also when a
   claim is about the very text that such a name would print.
10. **A level that is not a guarantee.** A request cannot ask for `refuted`, `unknown` or
    `assumed`: its level and that of a further requirement are `Evidentc.Level`
    (`Evidentc.Claim`), which has `proven` and `tested` only, and the attempts do not elaborate
    (`Further.asks_guarantee` is the theorem for a further requirement). A refuted, unknown
    or assumed claim about the generated code lets the plan pass at neither level
    (`small_weak_claims`, `small_weak_claims_tested`; `Plan.check_evidence` and
    `Further.satisfied_witness` are the statements for every input).

A need that supplies no input is served by every realization with an admissible accuracy and
site, and the theorems say nothing about its function: that is what such a need asks, and no
control here rejects it.

**What remains, stated and not hidden.** The subject fixes the code, and the claim id stays a
convention: it is text that each plan writes, and it and the label play no part in what the
check requires of the subject and the range. A claim with the id that `planImpostor` states,
issued about the text generated for `impostor`, lets `planImpostor` pass (`#guard` in
section 6): the check cannot tell who
issued a claim or what the issuer meant by the id. Two plans with one id and one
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
def halfRealization : Realization half wordInterface where
  impl := { impl := halfImpl, label := "half" }
  contract := { domain := fun a => a < 2 ^ 32, accuracy := .exact }
  realizes := half_realizes

/--
error: Type mismatch
  half_realizes
has type
  Realizes half BitVec.toNat BitVec.toNat (fun a => a < 2 ^ 32) Accuracy.exact halfImpl
but is expected to have type
  Realizes scale wordInterface.readIn wordInterface.readOut
    { domain := fun a => a < 2 ^ 32, accuracy := Accuracy.exact }.domain
    { domain := fun a => a < 2 ^ 32, accuracy := Accuracy.exact }.accuracy { impl := halfImpl, label := "half" }.impl
-/
#guard_msgs in
example : Realization scale wordInterface where
  impl := { impl := halfImpl, label := "half" }
  contract := { domain := fun a => a < 2 ^ 32, accuracy := .exact }
  realizes := half_realizes

/-! ## 2. An input range that is not covered -/

/-- `7 * 613566757` is `2 ^ 32 + 3`: the input is in the need's space and outside the domain
of `direct`. -/
theorem direct_not_fit_full (s : Site) : ¬ Fit needFull direct.contract s := fun h =>
  have : 7 * 613566757 < 2 ^ 32 := h.covers 613566757 (show 613566757 < 2 ^ 32 by decide)
  absurd this (by decide)

/--
error: Type mismatch
  h
has type
  needFull.space a
but is expected to have type
  direct.contract.domain a
-/
#guard_msgs in
example : Plan scale needFull where
  chosen := direct
  site := .rust
  claim := "scale.direct.realizes"
  fit := { covers := fun a (h : needFull.space a) => h, accuracy := rfl, site := rfl }

/-! ## 3. An accuracy or evidence that is missing -/

/-- Inputs below `65536`, exactly, in WGSL. -/
def needExactWgsl : Need Site Nat where
  interface := wordInterface
  space := fun a => a < 65536
  accuracy := .exact
  sites := fun s => s == .wgsl

/-- (a) Within `2` does not give the exact value. -/
theorem fixed_not_fit_exact (s : Site) : ¬ Fit needExactWgsl fixed.contract s := fun h =>
  absurd h.accuracy (by decide)

/--
error: Tactic `decide` proved that the proposition
  fixed.contract.accuracy.implies needExactWgsl.accuracy = true
is false
-/
#guard_msgs in
example : Plan scale needExactWgsl where
  chosen := fixed
  site := .wgsl
  claim := "scale.fixed.realizes"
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

/-- The check of `planSmall` with the request `req` and the claims `cs`, where Rust is
available. -/
def checkSmall (cs : List Assurance.Claim) (req : Request := askProven) :
    Except (List Refusal) Code :=
  Plan.check req cs [.rust] planSmall directLowering boundsSmall "scale"

/-- `planSmall` is refused with the request `req` and the claims `cs`: for every list of
sites and every function name, the check returns no function. -/
def Refused (req : Request) (cs : List Assurance.Claim) : Prop :=
  ∀ (available : List Site) (name : String) (code : Code),
    Plan.check req cs available planSmall directLowering boundsSmall name ≠ .ok code

/-- The claim of `direct` as an issuer writes it for the small range: proven, about the text
of `direct` in Rust, for `x` from `0` to `65535`. -/
def directClaim : Assurance.Claim := provenAbout "scale.direct.realizes" .rust directRust 0 65535

/-- (b, i) No claim is at hand. -/
theorem small_no_claim : Refused askProven [] :=
  fun a n c => Plan.check_refused (by decide) a n c

/-- (b, ii) The claim about the generated code is tested, and the request asks it proven. -/
theorem small_tested : Refused askProven [{ directClaim with status := .tested }] :=
  fun a n c => Plan.check_refused (by decide) a n c

/-- (b, iii) The claim is proven and names an assumption: the check allows none. -/
theorem small_assumption :
    Refused askProven [{ directClaim with assumptions := ["no-overflow"] }] :=
  fun a n c => Plan.check_refused (by decide) a n c

theorem unmetAssurance_kind (r : Assurance.Requirement) :
    (Refusal.unmetAssurance r).kind = .evidence := rfl

-- Evaluated: the refusal that the check returns for (b, i) to (b, iii) is the requirement.
#guard refuses (checkSmall []) [directUnmet]
#guard refuses (checkSmall [{ directClaim with status := .tested }]) [directUnmet]
#guard refuses (checkSmall [{ directClaim with assumptions := ["no-overflow"] }]) [directUnmet]

/-! ### (c) What the claim is about -/

-- The positive case, evaluated: the claim states the id, the text that is printed at the
-- plan's site, and a range that covers the arguments of the use.
#guard passes (checkSmall [directClaim])
#guard passes (checkSmall [provenAbout "scale.direct.realizes" .rust directRust 0 613566756])

/-- The claim is about the right text over the right range, and has another id. A claim of
another realization does not stand for `direct`, whatever it is about. -/
theorem small_other_id :
    Refused askProven [provenAbout "scale.split.realizes" .rust directRust 0 65535,
      provenAbout "scale.split.realizes" .rust splitRust 0 4294967295] :=
  fun a n c => Plan.check_refused (by decide) a n c

/-- The claim has the id and states neither a subject nor a range. -/
theorem small_bare : Refused askProven [proven "scale.direct.realizes"] :=
  fun a n c => Plan.check_refused (by decide) a n c

/-- The claim is over the right range and states no subject. -/
theorem small_no_subject : Refused askProven [{ directClaim with subject := none }] :=
  fun a n c => Plan.check_refused (by decide) a n c

/-- The claim is about the right text and states no range: no range is not every input. -/
theorem small_no_range : Refused askProven [{ directClaim with domain := none }] :=
  fun a n c => Plan.check_refused (by decide) a n c

/-- The claim is about the same text at the other site. -/
theorem small_other_site :
    Refused askProven [provenAbout "scale.direct.realizes" .wgsl directRust 0 65535] :=
  fun a n c => Plan.check_refused (by decide) a n c

/-- The claim is over a range that does not cover the arguments of the use. -/
theorem small_narrow :
    Refused askProven [provenAbout "scale.direct.realizes" .rust directRust 0 100] :=
  fun a n c => Plan.check_refused (by decide) a n c

/-- The claim names another variable than the parameter of the generated function. -/
theorem small_other_variable :
    Refused askProven [{ directClaim with domain := some ⟨[("y", ⟨0, 65535⟩)]⟩ }] :=
  fun a n c => Plan.check_refused (by decide) a n c

/-- Two claims whose ranges cover the arguments only together: the assurance model has no
union of ranges. -/
theorem small_two_ranges :
    Refused askProven [provenAbout "scale.direct.realizes" .rust directRust 0 40000,
      provenAbout "scale.direct.realizes" .rust directRust 40001 65535] :=
  fun a n c => Plan.check_refused (by decide) a n c

-- Evaluated, since it depends on the printed text: the claim is about the text of another
-- function.
#guard refuses (checkSmall [provenAbout "scale.direct.realizes" .rust splitRust 0 65535])
  [directUnmet]

-- Evaluated, since it depends on the printed text: the claim is about the text under
-- another name. The subject is the whole text.
#guard refuses
  (Plan.check askProven [directClaim] [.rust] planSmall directLowering boundsSmall "scale_seven")
  [unmet "scale.direct.realizes" .rust
    "pub fn scale_seven(x: u32) -> u32 {\n    x.wrapping_mul(7u32) / 10u32\n}" 0 65535]

-- The positive case of the other id, evaluated: the claim of `split` is accepted for the
-- plan that chose `split` for the same need. The need does not say whose claim is read, the
-- plan does.
#guard passes
  (Plan.check askProven [provenAbout "scale.split.realizes" .rust splitRust 0 4294967295]
    [.rust] planSmallSplit splitLowering boundsSmall "scale")

/-- For every request and every list of claims and of sites: when `planSmall` passes the
check with the function `code`, a claim at hand has the id of `direct`, is about `code` in
Rust, and states a range that contains every argument below `65536` as the value of `x`. -/
theorem planSmall_evidence {req : Request} {cs : List Assurance.Claim} {available : List Site}
    {name : String} {code : Code}
    (h : Plan.check req cs available planSmall directLowering boundsSmall name = .ok code) :
    ∃ claim ∈ cs, claim.id = "scale.direct.realizes" ∧
      claim.subject = some (subject .rust code.print) ∧
      ∃ E, claim.domain = some E ∧
        ∀ x : BitVec 32, x.toNat < 65536 → E.Holds (assignment ["x"] [x]) := by
  obtain ⟨claim, hc, hid, hsub, _, _, _, E, hE, _, hin⟩ := Plan.check_evidence h
  exact ⟨claim, hc, hid, hsub, E, hE, hin⟩

/-! ### (d) A further requirement of the request -/

/-- A further requirement: `bit_exact` proven, about `scale`, on the inputs from `0` to
`65535`. The subject and the range are the request's own statement. -/
def bitExact : Further :=
  { requirement := { claim := "bit_exact", required := .proven, subject := some "scale",
                     domain := some (inputs 0 65535) },
    level := .proven }

/-- The request of the examples, with the further requirement. -/
def askBitExact : Request := { evidence := .proven, further := [bitExact] }

/-- The claim `bit_exact`, proven, about `subject`, on the inputs from `lo` to `hi`. -/
def bitExactClaim (subject : String) (lo hi : Int) : Assurance.Claim :=
  { proven "bit_exact" with subject := some subject, domain := some (inputs lo hi) }

-- The positive case, evaluated: a claim about `scale` over a range that covers the asked one.
#guard passes (checkSmall [directClaim, bitExactClaim "scale" 0 4294967295] askBitExact)

/-- The same claim about another subject is not read. -/
theorem bitExact_other_subject :
    Refused askBitExact [directClaim, bitExactClaim "half" 0 4294967295] :=
  fun a n c => Plan.check_refused_further (f := bitExact) (List.mem_singleton_self _)
    (by decide) a n c

/-- A claim about `scale` over a range that does not cover the asked one. -/
theorem bitExact_narrow : Refused askBitExact [directClaim, bitExactClaim "scale" 0 100] :=
  fun a n c => Plan.check_refused_further (f := bitExact) (List.mem_singleton_self _)
    (by decide) a n c

/-- Two claims whose ranges cover the asked one only together. -/
theorem bitExact_two_ranges :
    Refused askBitExact
      [directClaim, bitExactClaim "scale" 0 40000, bitExactClaim "scale" 40001 65535] :=
  fun a n c => Plan.check_refused_further (f := bitExact) (List.mem_singleton_self _)
    (by decide) a n c

-- Evaluated: the refusal is the further requirement, as it is written.
#guard refuses (checkSmall [directClaim, bitExactClaim "half" 0 4294967295] askBitExact)
  [.unmetAssurance bitExact.requirement]

/-! ## 4. A target that does not match -/

/-- The need's side: Rust is not admitted, so no contract fits there, whatever it states. -/
theorem wgsl_only_not_fit_rust (c : Contract scale needExactWgsl.interface) :
    ¬ Fit needExactWgsl c .rust := fun h =>
  absurd h.site (by decide)

/-- The contract of `direct` does fit the need at WGSL: the site is the plan's choice, not the
realization's. -/
example : Fit needExactWgsl direct.contract .wgsl :=
  { covers := fun a (h : a < 65536) => show 7 * a < 2 ^ 32 by omega,
    accuracy := rfl, site := rfl }

/--
error: Tactic `decide` proved that the proposition
  needExactWgsl.sites Backend.Target.rust = true
is false
-/
#guard_msgs in
example : Plan scale needExactWgsl where
  chosen := direct
  site := .rust
  claim := "scale.direct.realizes"
  fit := { covers := fun a (h : a < 65536) => show 7 * a < 2 ^ 32 by omega,
           accuracy := rfl, site := by decide }

/-- The environment's side: Rust is not available. The plan is refused, whatever the request,
the claims and the name. -/
theorem small_site_unavailable (req : Request) (cs : List Assurance.Claim) (name : String)
    (code : Code) :
    Plan.check req cs [.wgsl] planSmall directLowering boundsSmall name ≠ .ok code :=
  Plan.check_refused_site (p := planSmall) (available := [.wgsl]) directLowering boundsSmall
    (by decide) name code

-- Evaluated: the refusal that is returned.
#guard refuses (Plan.check askProven claims [.wgsl] planSmall directLowering boundsSmall "scale")
  [.siteUnavailable .rust]

theorem siteUnavailable_kind (s : Site) : (Refusal.siteUnavailable s).kind = .capability := rfl

-- Every refusal is reported, the site first.
#guard refuses (Plan.check askProven [] [] planSmall directLowering boundsSmall "scale")
  [.siteUnavailable .rust, directUnmet]

-- Rust code is not returned from a plan sited in WGSL (`Plan.toRust?_wgsl` is the theorem).
#guard (match Plan.toRust? askProven claims [.wgsl] planApprox fixedLowering boundsApprox
    "scale" with
  | .error e => e == [.siteMismatch .wgsl .rust]
  | .ok _ => false)

theorem siteMismatch_kind (a b : Site) : (Refusal.siteMismatch a b).kind = .capability := rfl

/-! ## 5. Another realization than the one named -/

-- The lowering of the chosen implementation is accepted, for each plan that chose `split`.
example := Plan.toRust? askProven claims [.rust] planFull splitLowering boundsFull "scale"
example := Plan.toRust? askProven claims [.rust] planSmallSplit splitLowering boundsSmall "scale"

/--
error: Application type mismatch: The argument
  directLowering
has type
  Lowering wordConvention direct.impl.impl
but is expected to have type
  Lowering wordConvention planFull.chosen.impl.impl
in the application
  Plan.toRust? askProven claims [Backend.Target.rust] planFull directLowering
-/
#guard_msgs in
example := Plan.toRust? askProven (conv := wordConvention) claims [.rust] planFull directLowering
  boundsFull "scale"

/-! ## 6. The same name and claim id with another meaning -/

/-- `direct`, under the label of `split`. A plan that chooses it states the claim id of `split`
(`planImpostor`). -/
def impostor : Realization scale wordInterface :=
  { direct with impl := { direct.impl with label := "split" } }

/-- The name does not give `impostor` the domain of `split`. -/
theorem impostor_not_fit_full (s : Site) : ¬ Fit needFull impostor.contract s := fun h =>
  have : 7 * 613566757 < 2 ^ 32 := h.covers 613566757 (show 613566757 < 2 ^ 32 by decide)
  absurd this (by decide)

/--
error: Type mismatch
  planFull.fit
has type
  Fit needFull planFull.chosen.contract planFull.site
but is expected to have type
  Fit needFull impostor.contract Backend.Target.rust
-/
#guard_msgs in
example : Plan scale needFull where
  chosen := impostor
  site := .rust
  claim := "scale.split.realizes"
  fit := planFull.fit

/-- `impostor` serves the small range, as `direct` does. -/
def planImpostor : Plan scale needSmall where
  chosen := impostor
  site := .rust
  claim := "scale.split.realizes"
  fit := { covers := fun a (h : a < 65536) => show 7 * a < 2 ^ 32 by omega,
           accuracy := rfl, site := rfl }

theorem impostor_named_split :
    impostor.impl.label = split.impl.label ∧ planImpostor.claim = planFull.claim :=
  ⟨rfl, rfl⟩

/--
error: Application type mismatch: The argument
  splitLowering
has type
  Lowering wordConvention split.impl.impl
but is expected to have type
  Lowering wordConvention planImpostor.chosen.impl.impl
in the application
  Plan.toRust? askProven claims [Backend.Target.rust] planImpostor splitLowering
-/
#guard_msgs in
example :=
  Plan.toRust? askProven (conv := wordConvention) claims [.rust] planImpostor splitLowering
    boundsSmall "scale"

-- The lowering of `direct` serves the plan that chose `impostor`: a lowering is indexed by the
-- implementation function, and the label is not part of it.
example : Lowering wordConvention planImpostor.chosen.impl.impl := directLowering

-- The claim of `split` does not let the impostor pass, although its plan states the
-- claim id of `split`: the claim is about the text of `split`, and the check requires a
-- claim about the text generated for the impostor, which is that of `direct`.
#guard refuses
  (Plan.check askProven [provenAbout "scale.split.realizes" .rust splitRust 0 4294967295] [.rust]
    planImpostor directLowering boundsSmall "scale")
  [unmet "scale.split.realizes" .rust directRust 0 65535]

-- Nor with every claim of `Examples` at hand.
#guard refuses
  (Plan.check askProven claims [.rust] planImpostor directLowering boundsSmall "scale")
  [unmet "scale.split.realizes" .rust directRust 0 65535]

/-- For every list of claims and of sites: when the plan that chose `impostor` passes the
check with the function `code`, a claim at hand is about `code`, the function generated from
the implementation of `impostor`. A claim about another text does not serve, whatever its
id. -/
theorem planImpostor_evidence {cs : List Assurance.Claim} {available : List Site}
    {name : String} {code : Code}
    (h : Plan.check askProven cs available planImpostor directLowering boundsSmall name =
      .ok code) :
    ∃ claim ∈ cs, claim.id = "scale.split.realizes" ∧
      claim.subject = some (subject .rust code.print) := by
  obtain ⟨claim, hc, hid, hsub, _⟩ := Plan.check_evidence h
  exact ⟨claim, hc, hid, hsub⟩

-- What remains: the id is a convention. A claim with the id that `planImpostor` states,
-- issued about the text generated for `impostor`, lets the plan pass.
#guard passes
  (Plan.check askProven [provenAbout "scale.split.realizes" .rust directRust 0 65535] [.rust]
    planImpostor directLowering boundsSmall "scale")

/-! ## 7. A reading chosen by the implementer -/

def idImpl (x : BitVec 32) : BitVec 32 := x

model_frontend idModel from idImpl

/-- (a) For the plain convention, no lowering of `split` has the identity as its frontend
model: at `10` the identity returns `10`, and `split` returns `7`. -/
theorem identity_not_lowering_of_split :
    ¬ ∃ l : Lowering wordConvention split.impl.impl, l.model = idModel := fun ⟨l, h⟩ => by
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
  ∀ (x : wordInterface.ρ), wordConvention.read (idModel.denote (wordConvention.args x)) = split.impl.impl x
-/
#guard_msgs in
example : Lowering wordConvention split.impl.impl where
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
def answerInReading : Realization scale answerInterface where
  impl := { impl := fun x => x, label := "identity" }
  contract := { domain := fun a => a < 2 ^ 32, accuracy := .exact }
  realizes := ⟨representable, fun _ _ => rfl⟩

/--
error: Type mismatch
  answerInReading
has type
  Realization scale answerInterface
but is expected to have type
  Realization scale needFull.interface
-/
#guard_msgs in
example : Realization scale needFull.interface := answerInReading

/--
error: Type mismatch
  answerInReading
has type
  Realization scale answerInterface
but is expected to have type
  Realization scale needFull.interface
-/
#guard_msgs in
example : Plan scale needFull where
  chosen := answerInReading
  site := .rust
  claim := "scale.identity.realizes"
  fit := { covers := fun _ h => h, accuracy := rfl, site := rfl }

/-! ## 8. Code from a plan that does not pass the check -/

/-- No claim is at hand: no Rust function is returned, for every list of sites and every
name. -/
theorem small_no_code (available : List Site) (name : String) (f : Rust.U32FnDef) :
    Plan.toRust? askProven [] available planSmall directLowering boundsSmall name ≠ .ok f :=
  fun h => small_no_claim available name (.rust f) (Plan.toRust?_checked h)

-- Evaluated: the refusal of the check is what is returned.
#guard (match Plan.toRust? askProven [] [.rust] planSmall directLowering boundsSmall "scale" with
  | .error e => e == [directUnmet]
  | .ok _ => false)

/-! ## 9. A function name that injects code -/

/-- A name that closes the signature, gives a body, and opens a second function. -/
def injecting : String := "scale(x: u32) -> u32 {\n    x\n}\npub fn unused"

theorem injecting_invalid : Target.validName injecting = false := by decide

theorem invalidName_kind (n : String) : (Refusal.invalidName n).kind = .precondition := rfl

/-- The check refuses the name for a plan sited in Rust, whatever the claims and the sites. -/
theorem injecting_name_refused_rust (cs : List Assurance.Claim) (available : List Site) :
    ∃ refusals, Plan.check askProven cs available planSmall directLowering boundsSmall injecting =
        .error refusals ∧ Refusal.invalidName injecting ∈ refusals :=
  Plan.check_invalidName askProven cs available planSmall directLowering boundsSmall
    injecting_invalid

/-- The check refuses the name for a plan sited in WGSL, whatever the claims and the sites. -/
theorem injecting_name_refused_wgsl (cs : List Assurance.Claim) (available : List Site) :
    ∃ refusals,
      Plan.check askProven cs available planApprox fixedLowering boundsApprox injecting =
        .error refusals ∧ Refusal.invalidName injecting ∈ refusals :=
  Plan.check_invalidName askProven cs available planApprox fixedLowering boundsApprox
    injecting_invalid

/-- No Rust function is returned under the name, whatever the claims and the sites. -/
theorem no_rust_code_under_injecting_name (cs : List Assurance.Claim) (available : List Site)
    (f : Rust.U32FnDef) :
    Plan.toRust? askProven cs available planSmall directLowering boundsSmall injecting ≠
      .ok f := by
  intro h
  have hname := Plan.toRust?_name h
  rw [hname.1, injecting_invalid] at hname
  exact absurd hname.2 (by decide)

/-- No WGSL function is returned under the name, whatever the claims and the sites. -/
theorem no_wgsl_code_under_injecting_name (cs : List Assurance.Claim) (available : List Site)
    (f : Wgsl.U32FnDef) :
    Plan.toWgsl? askProven cs available planApprox fixedLowering boundsApprox injecting ≠
      .ok f := by
  intro h
  have hname := Plan.toWgsl?_name h
  rw [hname.1, injecting_invalid] at hname
  exact absurd hname.2 (by decide)

-- The refusal is the name alone: nothing is generated, so no requirement is evaluated. Also
-- with a claim about the very text that the name would print.
#guard refuses (Plan.check askProven claims [.rust] planSmall directLowering boundsSmall injecting)
  [.invalidName injecting]
#guard refuses
  (Plan.check askProven [provenAbout "scale.direct.realizes" .rust
      ("pub fn " ++ injecting ++ "(x: u32) -> u32 {\n    x.wrapping_mul(7u32) / 10u32\n}")
      0 65535] [.rust] planSmall directLowering boundsSmall injecting)
  [.invalidName injecting]
#guard refuses (Plan.check askProven claims [.wgsl] planApprox fixedLowering boundsApprox injecting)
  [.invalidName injecting]

-- Other names that are not identifiers of the targets: a line break, a keyword, an
-- uppercase letter, the empty name.
#guard ["scale\n", "fn", "Scale", "", "scale() {"].all fun n =>
  refuses (Plan.check askProven claims [.rust] planSmall directLowering boundsSmall n)
    [.invalidName n]

/-! ## 10. A level that is not a guarantee -/

/--
error: Unknown constant `Evidentc.Level.refuted`

Note: Inferred this name from the expected resulting type of `.refuted`:
  Level
-/
#guard_msgs in
example : Request := { evidence := .refuted, further := [] }

/--
error: Unknown constant `Evidentc.Level.assumed`

Note: Inferred this name from the expected resulting type of `.assumed`:
  Level
-/
#guard_msgs in
example : Request := { evidence := .assumed, further := [] }

/--
error: Type mismatch
  Assurance.Status.unknown
has type
  Assurance.Status
but is expected to have type
  Level
-/
#guard_msgs in
example : Request := { evidence := Assurance.Status.unknown, further := [] }

/--
error: Tactic `decide` proved that the proposition
  { claim := "bit_exact", required := Assurance.Status.refuted }.required = Level.proven.toStatus
is false
-/
#guard_msgs in
example : Further :=
  { requirement := { claim := "bit_exact", required := .refuted }, level := .proven,
    asks := by decide }

/--
error: Tactic `decide` proved that the proposition
  { claim := "bit_exact", required := Assurance.Status.assumed }.required = Level.tested.toStatus
is false
-/
#guard_msgs in
example : Further :=
  { requirement := { claim := "bit_exact", required := .assumed }, level := .tested,
    asks := by decide }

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
example : Request :=
  { evidence := .proven,
    further := [({ claim := "bit_exact", required := .refuted } : Assurance.Requirement)] }

/-- The request for a tested claim of the chosen realization, and nothing further. -/
def askTested : Request := { evidence := .tested, further := [] }

/-- The claim of `direct` with the status `s`. -/
def directAt (s : Assurance.Status) : Assurance.Claim := { directClaim with status := s }

/-- A refuted, an unknown and an assumed claim about the generated code, together, do not
let the plan pass where proven is asked. -/
theorem small_weak_claims :
    Refused askProven [directAt .refuted, directAt .unknown, directAt .assumed] :=
  fun a n c => Plan.check_refused (by decide) a n c

/-- Nor where tested is asked. An assumed claim carries itself as an assumption, and the
check allows none. -/
theorem small_weak_claims_tested :
    Refused askTested [directAt .refuted, directAt .unknown, directAt .assumed] :=
  fun a n c => Plan.check_refused (by decide) a n c

-- The levels are not vacuous, evaluated: a tested claim serves a request for `tested`, and
-- does not serve a request for `proven` (`small_tested`).
#guard passes (checkSmall [directAt .tested] askTested)
#guard passes (checkSmall [directAt .proven] askTested)

end Evidentc.Realization.Negative
