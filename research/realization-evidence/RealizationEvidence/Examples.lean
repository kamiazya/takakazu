import RealizationEvidence.Mutants
import RealizationEvidence.Small
import RealizationEvidence.Accuracy

/-!
# The six worked examples, and the refusal tables of P8

Theorems are checked by the kernel. `#guard` lines are evaluated by Lean's interpreter (not a
proof); they record outcomes that the README reports as evaluated.
-/

namespace RealizationEvidence

open Evident.Computation Evident.Verification Evidentc Evidentc.Realization
open Evidentc.Realization.Examples

/-! ## E1: the exact u32 realization with its proof (product `split`) -/

/-- B: `split`, adopted at `proven` with the product's claims and bounds. -/
def e1B : Adopted (m := scale) claims needFull wordConvention where
  chosen := splitB
  fit := (fit_iff splitSubject).1 planFull.fit
  params := ["x"]
  bounds := boundsFull
  level := .proven
  adopted := by decide +kernel
  proof := fun _ => split_realizes

/-- The proven path is the product's: the realization of `e1B` is `split`. -/
theorem e1B_realization : e1B.realization rfl = split := rfl

/-- C: `split` as an implementation with its own property, one proven link. -/
def splitC : Impl wordInterface := implOf split splitSubject

def e1Link : Link splitC wordConvention where
  property := propertyOf split
  space := fun a => a < 2 ^ 32
  covers := fun _ h => h
  params := ["x"]
  bounds := ⟨[⟨0, 4294967295⟩], fun x _ => within_word x ⟨by omega, by have := x.isLt; omega⟩⟩
  level := .proven
  proof := fun _ => propertyOf_holds split splitSubject

def e1C : Assured claims splitC wordConvention := ⟨[e1Link], by decide +kernel⟩

/-- D: `split` of kind `.proof`. -/
def e1D : AdoptedD (m := scale) claims needFull wordConvention where
  kind := .proof
  chosen := toD split splitSubject
  covers := fun _ h => h
  accuracy := rfl
  site := rfl
  params := ["x"]
  bounds := boundsFull
  level := .proven
  adopted := by decide +kernel
  kindOk := fun _ => rfl

/-! ## E2a: binary32, the Lean model; kernel subset, compiled exhaustive run -/

def toolCompiled : String := "tool:lean-compiled-evaluation"

/-- The tested claim of the compiled exhaustive run over `[1, 2)` (numbers: `Records`). -/
def e2aClaims : List Assurance.Claim :=
  [cl e2Claim .tested e2aB.subject 0x3F800000 0x3FFFFFFF [toolCompiled]
    (evidence := "lake exe measure: all 8388608 inputs of [1, 2), max 1 step, compiled")]

/-- With the compiled evaluation allowed, E2a is adopted at `tested`. -/
def e2aAdopted : Adopted (m := thirdModel) e2aClaims needBinade f32Convention where
  chosen := e2aB
  fit := { covers := fun _ h => h, accuracy := rfl, site := rfl }
  params := ["x"]
  bounds := boundsBinade
  level := .tested
  allowed := [toolCompiled]
  adopted := by decide +kernel
  proof := fun h => nomatch h

/-- Without it, the same ask is refused: the compiled run is not taken as a proof. -/
theorem e2a_needs_tool :
    adopts e2aClaims [e2aB.ask ["x"] boundsBinade.intervals .tested []] = false := by decide +kernel

/-- E2a-k: the kernel-checked subset, adopted at `proven` with its proof. -/
def needKernel : Need Site (BitVec 32) where
  interface := f32Interface
  space := fun x => binadeLo ≤ x.toNat ∧ x.toNat < binadeLo + kernelCount
  accuracy := .within 1
  sites := fun s => s == .rust

def boundsKernel : Bounds needKernel f32Convention where
  intervals := [⟨0x3F800000, 0x3F800000 + 255⟩]
  inside := fun x (h : binadeLo ≤ x.toNat ∧ x.toNat < binadeLo + kernelCount) => by
    simp only [binadeLo, kernelCount] at h
    exact within_word x ⟨by omega, by omega⟩

def e2kClaims : List Assurance.Claim :=
  [cl e2kB.claim .proven e2kB.subject 0x3F800000 (0x3F800000 + 255)
    (evidence := "theorem e2a_kernel_points (decide +kernel)")]

def e2kAdopted : Adopted (m := thirdModel) e2kClaims needKernel f32Convention where
  chosen := e2kB
  fit := { covers := fun _ h => h, accuracy := rfl, site := rfl }
  params := ["x"]
  bounds := boundsKernel
  level := .proven
  adopted := by decide +kernel
  proof := fun _ => e2kB_statement

/-- At `proven`, the conclusion of `Fit.meets` on the subset. -/
theorem e2k_meets (x : BitVec 32) (hx : binadeLo ≤ x.toNat ∧ x.toNat < binadeLo + kernelCount) :
    (Accuracy.within 1).Holds (thirdModel x) (keyOf (mulThird x)) :=
  e2kAdopted.meets_of_proven rfl x hx

/-! ## E2b and E4: the host `Float32`, under an environment assumption -/

def e2bClaims : List Assurance.Claim :=
  [cl e2Claim .tested e2bB.subject 0x3F800000 0x3FFFFFFF [toolCompiled, envFloat32]
    (evidence := "lake exe measure: host Float32 on all 8388608 inputs of [1, 2), x86_64")]

theorem e4_refused_without_env :
    adopts e2bClaims [e2bB.ask ["x"] boundsBinade.intervals .tested [toolCompiled]] = false ∧
      (e2bB.ask ["x"] boundsBinade.intervals .tested [toolCompiled]).refusals e2bClaims =
        [.assumptions [envFloat32]] := by decide +kernel

def e4Adopted : Adopted (m := thirdModel) e2bClaims needBinade f32Convention where
  chosen := e2bB
  fit := { covers := fun _ h => h, accuracy := rfl, site := rfl }
  params := ["x"]
  bounds := boundsBinade
  level := .tested
  allowed := [toolCompiled, envFloat32]
  adopted := by decide +kernel
  proof := fun h => nomatch h

/-- The Lean-model evidence is not about the host implementation, and conversely (P4). -/
theorem e2_subjects_apart :
    adopts e2aClaims [e2bB.ask ["x"] boundsBinade.intervals .tested [toolCompiled, envFloat32]]
        = false ∧
      adopts e2bClaims [e2aB.ask ["x"] boundsBinade.intervals .tested [toolCompiled, envFloat32]]
        = false := by decide +kernel

/-! ## E3: one implementation, three tiers (C), and two candidates (B) -/

def tierT1 : Link fixedImplC wordConvention where
  property := propertyOf fixed
  space := fun a => a < 65536
  covers := fun _ h => h
  params := ["x"]
  bounds := ⟨[⟨0, 65535⟩], fun x (h : x.toNat < 65536) => within_word x ⟨by omega, by omega⟩⟩
  level := .proven
  proof := fun _ => fixed_realizes

def wideProperty : Property wordInterface :=
  accuracyProperty scale fixed.claim (fun a => a ≤ 93623) (.within 2)

def tierT2 : Link fixedImplC wordConvention where
  property := wideProperty
  space := fun a => 65536 ≤ a ∧ a ≤ 93623
  covers := fun _ h => h.2
  params := ["x"]
  bounds := ⟨[⟨65536, 93623⟩], fun x (h : 65536 ≤ x.toNat ∧ x.toNat ≤ 93623) =>
    within_word x ⟨by omega, by omega⟩⟩
  level := .tested
  proof := fun h => nomatch h

def e3C : Assured e3Claims fixedImplC wordConvention := ⟨[tierT1, tierT2], by decide +kernel⟩

/-- E3′: the same tier, proven. -/
def tierT2proven : Link fixedImplC wordConvention :=
  { tierT2 with level := .proven, proof := fun _ => fixedWide_realizes }

def c2proven : Assurance.Claim := { c2 with status := .proven }

def e3C' : Assured [c1, c2proven, c3] fixedImplC wordConvention :=
  ⟨[tierT1, tierT2proven], by decide +kernel⟩

/-- B: the wider tier as a second candidate sharing `fixedImpl`. -/
def e3B : Adopted (m := scale) e3Claims needT2 wordConvention where
  chosen := fixedWideB
  fit := { covers := fun _ h => h.2, accuracy := rfl, site := rfl }
  params := ["x"]
  bounds := boundsT2
  level := .tested
  adopted := by decide +kernel
  proof := fun h => nomatch h

/-- The tier table (a3 = T3, sp = spanning, full = every word), by the kernel. -/
theorem e3_tiers :
    (ask fixed.claim fixedSubject 0 65535 .proven).refusals e3Claims = [] ∧
    (ask fixed.claim fixedSubject 0 65535 .tested).refusals e3Claims = [] ∧
    (ask fixed.claim fixedSubject 65536 93623 .proven).refusals e3Claims = [.level .tested] ∧
    (ask fixed.claim fixedSubject 65536 93623 .tested).refusals e3Claims = [] ∧
    (ask fixed.claim fixedSubject 93624 maxWord .proven).refusals e3Claims =
      [.noCover, .level .refuted] ∧
    (ask fixed.claim fixedSubject 93624 maxWord .tested).refusals e3Claims =
      [.noCover, .level .refuted] ∧
    (ask fixed.claim fixedSubject 0 93623 .proven).refusals e3Claims = [.noCover] ∧
    (ask fixed.claim fixedSubject 0 93623 .tested).refusals e3Claims = [.noCover] ∧
    (ask fixed.claim fixedSubject 0 maxWord .proven).refusals e3Claims =
      [.noCover, .level .refuted] ∧
    (ask fixed.claim fixedSubject 0 maxWord .tested).refusals e3Claims =
      [.noCover, .level .refuted] := by
  decide +kernel

/-- E3′: with `c2` proven, T2 at `proven` is adopted. -/
theorem e3'_T2 : (ask fixed.claim fixedSubject 65536 93623 .proven).refusals
    [c1, c2proven, c3] = [] := by decide +kernel

-- S1: the tested tier reaches WGSL code through the research copy of the plan.
#guard (match CPlan.toWgsl? askTested e3Claims [.wgsl] cplanT2 clowerT2 boundsT2 "scale" with
  | .ok f => f.print == fixedWgsl
  | .error _ => false)

-- And is refused there at `proven`.
#guard (match CPlan.toWgsl? { askTested with evidence := .proven } e3Claims [.wgsl] cplanT2
    clowerT2 boundsT2 "scale" with
  | .ok _ => false
  | .error _ => true)

/-! ## P8: single events from the base `[c1, c2, c3]`, the tested ask over T2 -/

def t2ask : Ask := ask fixed.claim fixedSubject 65536 93623 .tested

theorem p8_events :
    t2ask.refusals [c1, c2, c3] = [] ∧
    t2ask.refusals [c1, c3] = [.noCover] ∧
    t2ask.refusals [c1, c2, c3, cl fixed.claim .refuted fixedSubject 70000 70000] =
      [.level .refuted] ∧
    t2ask.refusals [c1, c2, c3, cl fixed.claim .tested fixedSubject 65536 93623 ["env:x"]] =
      [.assumptions ["env:x"]] ∧
    t2ask.refusals [c1, { c2 with status := .unknown }, c3] = [.level .unknown] ∧
    t2ask.refusals [c1, c2, c3, cl fixed.claim .tested fixedSubject 5 4] = [.illFormedRange] ∧
    t2ask.refusals [c1, { c2 with subject := some "other" }, c3] = [.noCover] := by
  decide +kernel

/-- M11 is caught: the constant reason differs from the expected list on every refused row of
the P8 table (six) and of the E3 tier table (seven). -/
theorem M11_caught :
    refusalsM11 [c1, c3] t2ask ≠ t2ask.refusals [c1, c3] ∧
    refusalsM11 [c1, c2, c3, cl fixed.claim .refuted fixedSubject 70000 70000] t2ask ≠
      t2ask.refusals [c1, c2, c3, cl fixed.claim .refuted fixedSubject 70000 70000] ∧
    refusalsM11 [c1, c2, c3, cl fixed.claim .tested fixedSubject 65536 93623 ["env:x"]] t2ask ≠
      t2ask.refusals [c1, c2, c3, cl fixed.claim .tested fixedSubject 65536 93623 ["env:x"]] ∧
    refusalsM11 [c1, { c2 with status := .unknown }, c3] t2ask ≠
      t2ask.refusals [c1, { c2 with status := .unknown }, c3] ∧
    refusalsM11 [c1, c2, c3, cl fixed.claim .tested fixedSubject 5 4] t2ask ≠
      t2ask.refusals [c1, c2, c3, cl fixed.claim .tested fixedSubject 5 4] ∧
    refusalsM11 [c1, { c2 with subject := some "other" }, c3] t2ask ≠
      t2ask.refusals [c1, { c2 with subject := some "other" }, c3] ∧
    refusalsM11 e3Claims (ask fixed.claim fixedSubject 65536 93623 .proven) ≠
      (ask fixed.claim fixedSubject 65536 93623 .proven).refusals e3Claims ∧
    refusalsM11 e3Claims (ask fixed.claim fixedSubject 93624 maxWord .proven) ≠
      (ask fixed.claim fixedSubject 93624 maxWord .proven).refusals e3Claims ∧
    refusalsM11 e3Claims (ask fixed.claim fixedSubject 93624 maxWord .tested) ≠
      (ask fixed.claim fixedSubject 93624 maxWord .tested).refusals e3Claims ∧
    refusalsM11 e3Claims (ask fixed.claim fixedSubject 0 93623 .proven) ≠
      (ask fixed.claim fixedSubject 0 93623 .proven).refusals e3Claims ∧
    refusalsM11 e3Claims (ask fixed.claim fixedSubject 0 93623 .tested) ≠
      (ask fixed.claim fixedSubject 0 93623 .tested).refusals e3Claims ∧
    refusalsM11 e3Claims (ask fixed.claim fixedSubject 0 maxWord .proven) ≠
      (ask fixed.claim fixedSubject 0 maxWord .proven).refusals e3Claims ∧
    refusalsM11 e3Claims (ask fixed.claim fixedSubject 0 maxWord .tested) ≠
      (ask fixed.claim fixedSubject 0 maxWord .tested).refusals e3Claims := by
  decide +kernel

/-! ## E5: several realizations of one model; the need changes what is adopted -/

def directB' : CandidateRealization Site scale wordInterface := directB

/-- The adoption matrix at `proven` with the product's claims and bounds. Fit is separate: the
need's range and accuracy are the product's `Fit`. -/
theorem e5_matrix :
    adopts claims [splitB.ask ["x"] boundsFull.intervals .proven []] = true ∧
    adopts claims [directB.ask ["x"] boundsFull.intervals .proven []] = false ∧
    adopts claims [directB.ask ["x"] boundsSmall.intervals .proven []] = true ∧
    adopts claims [splitB.ask ["x"] boundsSmall.intervals .proven []] = true ∧
    adopts claims [fixedB.ask ["x"] boundsApprox.intervals .proven []] = true ∧
    adopts claims [fixedB.ask ["x"] boundsFull.intervals .proven []] = false := by
  decide +kernel

/-- A tested-only `fixed`: refused at `proven`, adopted at `tested`. -/
def fixedTestedClaims : List Assurance.Claim := [cl fixed.claim .tested fixedSubject 0 65535]

theorem e5_tested_only :
    adopts fixedTestedClaims [fixedB.ask ["x"] boundsApprox.intervals .proven []] = false ∧
      adopts fixedTestedClaims [fixedB.ask ["x"] boundsApprox.intervals .tested []] = true := by
  decide +kernel

/-! ## Design C for E2a, E4 and E5 -/

def mulThirdC : Impl f32Interface := ⟨e2aB.subject, .rust, mulThird⟩
def hostMulThirdC : Impl f32Interface := ⟨e2bB.subject, .rust, hostMulThird⟩

def thirdProperty : Property f32Interface :=
  accuracyProperty thirdModel e2Claim (fun x => binadeLo ≤ x.toNat ∧ x.toNat ≤ binadeHi) (.within 1)

def binadeBounds : Bounds (tierNeed f32Interface
    (fun x => binadeLo ≤ x.toNat ∧ x.toNat ≤ binadeHi) .exact) f32Convention :=
  ⟨boundsBinade.intervals, boundsBinade.inside⟩

def e2aLink : Link mulThirdC f32Convention where
  property := thirdProperty
  space := fun x => binadeLo ≤ x.toNat ∧ x.toNat ≤ binadeHi
  covers := fun _ h => h
  params := ["x"]
  bounds := binadeBounds
  level := .tested
  allowed := [toolCompiled]
  proof := fun h => nomatch h

def e2aC : Assured e2aClaims mulThirdC f32Convention := ⟨[e2aLink], by decide +kernel⟩

def e4Link : Link hostMulThirdC f32Convention :=
  { e2aLink with allowed := [toolCompiled, envFloat32], proof := fun h => nomatch h }

def e4C : Assured e2bClaims hostMulThirdC f32Convention := ⟨[e4Link], by decide +kernel⟩

theorem e4C_refused_without_env :
    adopts e2bClaims [{ e4Link with allowed := [toolCompiled] }.ask] = false := by decide +kernel

/-- E5 in C: the three implementations, each with its own property, for the needs. -/
def directC : Impl wordInterface := implOf direct directSubject
def fixedC : Impl wordInterface := implOf fixed fixedSubject

def e5LinkSmall : Link directC wordConvention where
  property := propertyOf direct
  space := fun a => a < 65536
  covers := fun a (h : a < 65536) => show 7 * a < 2 ^ 32 by omega
  params := ["x"]
  bounds := ⟨[⟨0, 65535⟩], fun x (h : x.toNat < 65536) => within_word x ⟨by omega, by omega⟩⟩
  level := .proven
  proof := fun _ => propertyOf_holds direct directSubject

def e5LinkApprox : Link fixedC wordConvention :=
  { tierT1 with proof := fun _ => propertyOf_holds fixed fixedSubject }

def e5C : Assured claims directC wordConvention × Assured claims fixedC wordConvention ×
    Assured claims splitC wordConvention :=
  (⟨[e5LinkSmall], by decide +kernel⟩, ⟨[e5LinkApprox], by decide +kernel⟩, e1C)

/-! ## E6: proven bound, observed maximum, estimate (S2) -/

def observedClaim : String := "scale.fixed.observedMaxError"

/-- The requirement on the observed maximum, over the inputs it was measured on (post-hoc, D14:
it asked no range before). -/
def observedReq : Assurance.Requirement :=
  { claim := observedClaim, required := .tested, subject := some fixedSubject,
    domain := some (inputs 0 65535) }

/-- The same requirement over every word: a use of the observed value the run does not cover. -/
def observedReqFull : Assurance.Requirement := { observedReq with domain := some (inputs 0 maxWord) }

/-- The tested claim of the observed maximum, with the range the run covered. -/
def observedC : Assurance.Claim :=
  cl observedClaim .tested fixedSubject 0 65535
    (evidence := "lake exe measure: all 65536 inputs below 65536")

/-- The observed claim does not reach a full-range use. -/
theorem observed_full_refused :
    Assurance.check [observedC] [observedReqFull] = .unmet [observedReqFull] := by
  decide +kernel

theorem observed_small_met : Assurance.check [observedC] [observedReq] = .met := by
  decide +kernel

def fixedValued (o : Nat) : Valued :=
  { name := "fixed", subject := fixedSubject, impl := fixedImpl, proven := [⟨fixed, rfl⟩],
    observed := [(o, observedReq)],
    estimated := [1],
    claims := [observedC] }

def bound (m : Quality.Metric) (n : Nat) : Quality.Requirement :=
  { hard := [{ metric := m, limit := n }], objectives := [m] }

/-- With the observed maximum of the run (1, `Records.e6MaxError`). -/
def fixedV : Valued := fixedValued 1

def fixedVNoClaim : Valued := { fixedV with claims := [] }

-- Evaluated, not proved: the selection's exclusions.
#guard exclusions (bound maxErrorProven' 1) (fixedV.toCandidate.facts fixedV.profile) ==
  [.violates { metric := maxErrorProven', limit := 1 } 2]
#guard exclusions (bound maxErrorObserved 1) (fixedV.toCandidate.facts fixedV.profile) == []
#guard exclusions (bound maxErrorEstimated 1) (fixedV.toCandidate.facts []) == []
#guard exclusions (bound maxErrorObserved 1) (fixedVNoClaim.toCandidate.facts fixedV.profile) != []

/-- A full-range use of the observed value: the profile asks the range of every word. -/
def fixedVFull : Valued := { fixedV with observed := [(1, observedReqFull)] }

#guard exclusions (bound maxErrorObserved 1) (fixedVFull.toCandidate.facts fixedVFull.profile) != []

/-- **M18 caught** (the cross-realization probe `{ fixedV with proven := [split] }`, post-hoc):
`split`'s bound 0 cannot be listed as a proven bound of `fixedImpl`, since no proof of
`split.impl = fixedImpl` exists. -/
theorem M18_caught : split.impl ≠ fixedImpl := fun h => by
  have := congrFun h (BitVec.ofNat 32 93624)
  change splitImpl (BitVec.ofNat 32 93624) = fixedImpl (BitVec.ofNat 32 93624) at this
  revert this
  decide +kernel

theorem M18_caught' (v : Valued) (hv : v.impl = fixedImpl) : ∀ r ∈ v.proven, r.1 ≠ split :=
  fun r _ hr => M18_caught (hr ▸ r.2.trans hv)

end RealizationEvidence
