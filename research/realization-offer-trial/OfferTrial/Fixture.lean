import OfferTrial.Base
import Evidentc.Realization.Examples
import Evidentc.Realization.Negative
import Evidentc.Realization.Select
import Evidentc.Realization.Offer

/-!
# The fixture (PREREGISTRATION.md, Fixture)

Namespace `OfferTrial`. It imports `Evident` and `Evidentc.Realization.{Select, Plan, Examples,
Negative, Offer}`, never `OfferExamples` or `FeasibleExamples`. It builds at C1 and later.

From `Examples`: `scale`, `direct`, `split`, `fixed`, their lowerings, `wordInterface`,
`wordConvention`, `needFull`. From `Negative`: `direct_not_fit_full`, `needExactWgsl`,
`fixed_not_fit_exact`, `direct_not_fit_wgsl`, `halfRealization`.

Own: the needs `needTrial`, `needExact`, `needRustOnly`, `needHalf` and their bounds; the
offers `oD`, `oS`, `oF`, `oI` over `needTrial` (each fit proved here); the unfit offers
`oDfull` (domain), `oFexact` (accuracy), `oFrust` (site); the offers over `needExactWgsl`,
none applicable by fit: `oDw`, `oSw` (site), `oFw` (accuracy); `oH`, `halfRealization` with
the claim id of `split`; the claim `Kh`; the requests `R0`, `R1`; the profiles `pA`, `pB`,
`Pown`, `Pcommon`, `P0`; and trial 2's candidates `cD`, `cS`, `cF` with trial 2's values.
-/

namespace OfferTrial

open Evident.Computation Evident.Verification Evidentc Evidentc.Realization
open Evident.Computation.Quality (Metric)
open Evidentc.Realization.Selection (Candidate Record Decision Exclusion Step)
open Evidentc.Realization.Examples (scale direct split fixed directLowering splitLowering
  fixedLowering directModel within_word needFull boundsFull)
open Evidentc.Realization.Negative (needExactWgsl direct_not_fit_full fixed_not_fit_exact
  direct_not_fit_wgsl halfRealization halfImpl)

/-! ## Needs and bounds -/

/-- Inputs below `65536`, within `2`, at Rust or WGSL. -/
def needTrial : Need Site Nat where
  interface := wordInterface
  space := fun a => a < 65536
  accuracy := .within 2
  sites := fun s => s == .rust || s == .wgsl

/-- `needTrial`, exactly. -/
def needExact : Need Site Nat := { needTrial with accuracy := .exact }

/-- `needTrial`, at Rust only. -/
def needRustOnly : Need Site Nat := { needTrial with sites := fun s => s == .rust }

/-- Inputs below `65536`, exactly, in Rust: the need of `oH`. -/
def needHalf : Need Site Nat where
  interface := wordInterface
  space := fun a => a < 65536
  accuracy := .exact
  sites := fun s => s == .rust

/-- The one argument word in `[0, 65535]`. -/
def bT : Bounds needTrial wordConvention where
  intervals := [⟨0, 65535⟩]
  inside := fun x (h : x.toNat < 65536) => within_word x ⟨by omega, by omega⟩

def bExact : Bounds needExact wordConvention where
  intervals := [⟨0, 65535⟩]
  inside := fun x (h : x.toNat < 65536) => within_word x ⟨by omega, by omega⟩

def bRust : Bounds needRustOnly wordConvention where
  intervals := [⟨0, 65535⟩]
  inside := fun x (h : x.toNat < 65536) => within_word x ⟨by omega, by omega⟩

def bW : Bounds needExactWgsl wordConvention where
  intervals := [⟨0, 65535⟩]
  inside := fun x (h : x.toNat < 65536) => within_word x ⟨by omega, by omega⟩

def bHalf : Bounds needHalf wordConvention where
  intervals := [⟨0, 65535⟩]
  inside := fun x (h : x.toNat < 65536) => within_word x ⟨by omega, by omega⟩

/-! ## The offers over `needTrial` -/

abbrev TrialOffer := Offer scale needTrial wordConvention

def oD : TrialOffer where
  chosen := direct
  lowering := directLowering
  fit := .fits { covers := fun a (h : a < 65536) => show 7 * a < 2 ^ 32 by omega,
                 accuracy := rfl, site := rfl }

def oS : TrialOffer where
  chosen := split
  lowering := splitLowering
  fit := .fits { covers := fun a (h : a < 65536) => show a < 2 ^ 32 by omega,
                 accuracy := rfl, site := rfl }

def oF : TrialOffer where
  chosen := fixed
  lowering := fixedLowering
  fit := .fits { covers := fun _ h => h, accuracy := rfl, site := rfl }

/-- The implementation of `direct` under the name `impostor` and the claim id of `split`. -/
def impostorR : Realization Site scale wordInterface :=
  { direct with name := "impostor", claim := split.claim }

/-- The lowering of `impostorR`: `direct`'s frontend model, re-declared for this realization. -/
def impostorLowering : Lowering wordConvention impostorR where
  model := directModel
  arity := fun _ => rfl
  agrees := directModel.denote_eq

def oI : TrialOffer where
  chosen := impostorR
  lowering := impostorLowering
  fit := .fits { covers := fun a (h : a < 65536) => show 7 * a < 2 ^ 32 by omega,
                 accuracy := rfl, site := rfl }

/-- The offer lists of oracle A. -/
def L1 : List TrialOffer := [oS, oF, oD]
def L2 : List TrialOffer := [oD, oF, oS]
def L3 : List TrialOffer := [oI, oS]
def L4 : List TrialOffer := [oD, oI, oS, oF]
def L5 : List TrialOffer := [oD, oS, oD]

def offerLists : List (String × List TrialOffer) :=
  [("L1", L1), ("L2", L2), ("L3", L3), ("L4", L4), ("L5", L5)]

/-! ## Unfit offers, one per `FitReason` -/

/-- `direct` over `needFull`: its domain does not cover every word. -/
def oDfull : Offer scale needFull wordConvention where
  chosen := direct
  lowering := directLowering
  fit := .unfit .domain direct_not_fit_full

theorem fixed_not_fit_needExact : ¬ Fit needExact fixed := fun h =>
  absurd h.accuracy (by decide)

/-- `fixed` over `needExact`: within `2` is not exact. -/
def oFexact : Offer scale needExact wordConvention where
  chosen := fixed
  lowering := fixedLowering
  fit := .unfit .accuracy fixed_not_fit_needExact

theorem fixed_not_fit_rustOnly : ¬ Fit needRustOnly fixed := fun h =>
  absurd h.site (by decide)

/-- `fixed` over `needRustOnly`: its site is WGSL. -/
def oFrust : Offer scale needRustOnly wordConvention where
  chosen := fixed
  lowering := fixedLowering
  fit := .unfit .site fixed_not_fit_rustOnly

/-! ## None applicable by fit, over one need (`needExactWgsl`) -/

theorem split_not_fit_wgsl : ¬ Fit needExactWgsl split := fun h =>
  absurd h.site (by decide)

abbrev WgslOffer := Offer scale needExactWgsl wordConvention

def oDw : WgslOffer where
  chosen := direct
  lowering := directLowering
  fit := .unfit .site direct_not_fit_wgsl

def oSw : WgslOffer where
  chosen := split
  lowering := splitLowering
  fit := .unfit .site split_not_fit_wgsl

def oFw : WgslOffer where
  chosen := fixed
  lowering := fixedLowering
  fit := .unfit .accuracy fixed_not_fit_exact

def unfitW : List WgslOffer := [oDw, oSw, oFw]

/-! ## Another model under the claim id of `split` -/

model_frontend halfModel from halfImpl

/-- `halfRealization` under the claim id of `split`. -/
def halfR : Realization Site Negative.half wordInterface :=
  { halfRealization with claim := split.claim }

def oH : Offer Negative.half needHalf wordConvention where
  chosen := halfR
  lowering := { model := halfModel, arity := fun _ => rfl, agrees := halfModel.denote_eq }
  fit := .fits { covers := fun a (h : a < 65536) => show a < 2 ^ 32 by omega,
                 accuracy := rfl, site := rfl }

/-- The printed text generated for an offer under the name `scale`, when there is one. -/
def textOf {α : Type} {m : α → Nat} {need : Need Site α} {conv : Convention need.interface}
    (o : Offer m need conv) : Option String :=
  match o.code? "scale" with
  | some (.ok code) => some code.print
  | _ => none

/-- `Kh`: the id of `split` about the text generated for `oH`, over `[0, 65535]`. -/
def Kh : Assurance.Claim :=
  claimAt "scale.split.realizes" .proven (about "rust" ((textOf oH).getD "")) 65535

/-- The claims of the normal cases: `K1`, `K2`, `K3`. -/
def K123 : List Assurance.Claim := [K1, K2, K3]

/-! ## Requests -/

def R0 : Request := { evidence := .proven, further := [] }

/-- The further requirement of `R1`: `scale.reviewed`, proven, no subject, no range. -/
def reviewedF : Further :=
  { requirement := { claim := "scale.reviewed", required := .proven }, level := .proven }

def R1 : Request := { evidence := .proven, further := [reviewedF] }

def requests : List (String × Request) := [("R0", R0), ("R1", R1)]

/-- The own requirement that the trial writes from the literal for a claim id and a subject:
the id, `proven`, the subject, `[0, 65535]`. -/
def ownReq (id subject : String) : Assurance.Requirement :=
  { claim := id, required := .proven, subject := some subject, domain := some (upTo 65535) }

/-! ## Profiles -/

/-- The empty profile of every grid cell. -/
def p0 : Assurance.Profile := []

/-- `scale.nowrap`, proven, no subject, `[0, 65535]`: asked about each candidate's subject. -/
def rA : Assurance.Requirement :=
  { claim := "scale.nowrap", required := .proven, domain := some (upTo 65535) }
def pA : Assurance.Profile := [rA]

/-- `scale.reviewed`, proven, subject `scale`, no range: asked as written. -/
def rB : Assurance.Requirement :=
  { claim := "scale.reviewed", required := .proven, subject := some "scale" }
def pB : Assurance.Profile := [rB]

/-! ## Trial 2's candidates and profiles, re-declared with trial 2's values

Trial 2 computed the subjects of `cD`, `cS`, `cF` from the generated code; here they are
written from the literals of section C, which trial 3 pinned as those texts. -/

def t2maxError : Metric := { name := "maxError", lowerIsBetter := true }
def t2divisions : Metric := { name := "divisions", lowerIsBetter := true }
def t2inputBits : Metric := { name := "inputBits", lowerIsBetter := false }

def vD : List (Metric × Nat) := [(t2maxError, 0), (t2divisions, 1), (t2inputBits, 29)]
def vS : List (Metric × Nat) := [(t2maxError, 0), (t2divisions, 3), (t2inputBits, 32)]
def vF : List (Metric × Nat) := [(t2maxError, 2), (t2divisions, 0), (t2inputBits, 16)]

/-- A proven claim with the id `id` about `text` at `site`, for `x` in `[0, 65535]`. -/
def issued (id site text : String) : Assurance.Claim :=
  claimAt id .proven (about site text) 65535

def kD : Assurance.Claim := issued "scale.direct.realizes" "rust" L_direct
def kS : Assurance.Claim := issued "scale.split.realizes" "rust" L_split
def kF : Assurance.Claim := issued "scale.fixed.realizes" "wgsl" L_fixed

def renamed (c : Assurance.Claim) : Assurance.Claim := { c with id := "scale.realizes" }

def Pown (id : String) : Assurance.Profile :=
  [{ claim := id, required := .proven, domain := some (upTo 65535) }]
def Pcommon : Assurance.Profile := Pown "scale.realizes"
def P0 : Assurance.Profile := []

def cD : Candidate :=
  { name := "direct", subject := about "rust" L_direct, values := vD, claims := [renamed kD] }
def cS : Candidate :=
  { name := "split", subject := about "rust" L_split, values := vS, claims := [renamed kS] }
def cF : Candidate :=
  { name := "fixed", subject := about "wgsl" L_fixed, values := vF, claims := [renamed kF] }

/-- `cD` with the subject of the code generated under `scale2`. -/
def cD2 : Candidate :=
  { cD with
    subject := about "rust" "pub fn scale2(x: u32) -> u32 {\n    x.wrapping_mul(7u32) / 10u32\n}" }

def cands : List Candidate := [cD, cS, cF]

def Q1 : Quality.Requirement := { hard := [], objectives := [t2maxError, t2divisions] }
def Q2 : Quality.Requirement :=
  { hard := [{ metric := t2maxError, limit := 2 }], objectives := [t2divisions, t2maxError] }
def Q3 : Quality.Requirement :=
  { hard := [{ metric := t2maxError, limit := 0 }], objectives := [t2divisions, t2maxError] }
def Q4 : Quality.Requirement :=
  { hard := [{ metric := t2inputBits, limit := 30 }], objectives := [t2divisions] }
def Q5 : Quality.Requirement := { hard := [], objectives := [t2maxError] }
def Q6 : Quality.Requirement := { Q5 with tie := .leastName }
def allQ : List Quality.Requirement := [Q1, Q2, Q3, Q4, Q5, Q6]

/-! ## Derived candidates -/

/-- The candidates derived from `offers` under `req` with the claims `cs`, for the function
`scale` (the plain path: no site filter). -/
def derive (req : Request) (cs : List Assurance.Claim) (offers : List TrialOffer) :
    List Candidate :=
  offers.filterMap (Offer.toCandidate req bT cs "scale")

/-- The value of a metric among values (`Facts.value?`'s rule: the first entry). -/
def valueOf (vs : List (Metric × Nat)) (m : Metric) : Option Nat :=
  (vs.find? (·.1 == m)).map (·.2)

end OfferTrial
