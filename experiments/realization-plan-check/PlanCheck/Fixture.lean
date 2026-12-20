import Evident
import Evidentc.Realization.Examples
import Evidentc.Realization.Select

/-!
# The fixture of the trial

Written by the trial, importing only `Evident` and `Evidentc` (PREREGISTRATION.md, Fixture).
From `Evidentc.Realization.Examples` it takes the model `scale`, the realizations `direct`,
`split` and `fixed`, and their lowerings; `wordInterface` and `wordConvention` are those of
`Evidentc.Realization.Plan`. The values of the second trial's fixture are re-declared here (its
package is not imported). New items: the plans over `needExact` (`pDexact`, `pSexact`), their
fits and the bound `bExact`, and the literal texts `L_direct`, `L_split`, `L_fixed` as the
independent anchor of H1.

The pieces that are glue in the sense of the preregistration (H13) are marked `G1` to `G4` in
their doc strings; the README counts their lines.
-/

namespace PlanCheck

open Evident.Computation Evident.Verification Evidentc Evidentc.Realization
open Evident.Computation.Quality (Metric)
open Evidentc.Realization.Selection (Candidate Decision)
open Evidentc.Realization.Examples (scale direct split fixed directLowering splitLowering
  fixedLowering within_word)

/-! ## Literal texts (the independent anchor)

The texts an issuer examined, as string literals. `check.sh` checks their SHA-256 (each with
one final newline) against the values that PREREGISTRATION.md pins. -/

def L_direct : String := "pub fn scale(x: u32) -> u32 {\n    x.wrapping_mul(7u32) / 10u32\n}"

def L_split : String :=
  "pub fn scale(x: u32) -> u32 {\n    (x / 10u32).wrapping_mul(7u32).wrapping_add((x % 10u32).wrapping_mul(7u32) / 10u32)\n}"

def L_fixed : String := "fn scale(x: u32) -> u32 {\n    return (x * 45875u) >> 16u;\n}"

/-! ## Needs -/

/-- The need of the trial: one word in and one out, inputs below `65536`, within `2`, at Rust
or WGSL. -/
def needTrial : Need Site Nat where
  interface := wordInterface
  space := fun a => a < 65536
  accuracy := .within 2
  sites := fun s => s == .rust || s == .wgsl

/-- `needTrial`, exactly. -/
def needExact : Need Site Nat := { needTrial with accuracy := .exact }

/-- `needTrial`, at Rust only. -/
def needRustOnly : Need Site Nat := { needTrial with sites := fun s => s == .rust }

/-! ## Fits and plans -/

theorem fitD : Fit needTrial direct :=
  { covers := fun a (h : a < 65536) => show 7 * a < 2 ^ 32 by omega,
    accuracy := rfl, site := rfl }

theorem fitS : Fit needTrial split :=
  { covers := fun a (h : a < 65536) => show a < 2 ^ 32 by omega,
    accuracy := rfl, site := rfl }

theorem fitF : Fit needTrial fixed :=
  { covers := fun _ h => h, accuracy := rfl, site := rfl }

/-- H4: `direct` fits the exact need. -/
theorem fitDexact : Fit needExact direct :=
  { covers := fun a (h : a < 65536) => show 7 * a < 2 ^ 32 by omega,
    accuracy := rfl, site := rfl }

/-- H4: `split` fits the exact need. -/
theorem fitSexact : Fit needExact split :=
  { covers := fun a (h : a < 65536) => show a < 2 ^ 32 by omega,
    accuracy := rfl, site := rfl }

def pD : Plan scale needTrial := { chosen := direct, fit := fitD }
def pS : Plan scale needTrial := { chosen := split, fit := fitS }
def pF : Plan scale needTrial := { chosen := fixed, fit := fitF }
def pDexact : Plan scale needExact := { chosen := direct, fit := fitDexact }
def pSexact : Plan scale needExact := { chosen := split, fit := fitSexact }

/-- The bounds of the use over `needTrial`: the one argument word in `[0, 65535]`. -/
def bT : Bounds needTrial wordConvention where
  intervals := [⟨0, 65535⟩]
  inside := fun x (h : x.toNat < 65536) => within_word x ⟨by omega, by omega⟩

/-- The bounds of the use over `needExact`: the one argument word in `[0, 65535]`. -/
def bExact : Bounds needExact wordConvention where
  intervals := [⟨0, 65535⟩]
  inside := fun x (h : x.toNat < 65536) => within_word x ⟨by omega, by omega⟩

/-! ## Metrics and their values (G1) -/

def maxError : Metric := { name := "maxError", lowerIsBetter := true }
def divisions : Metric := { name := "divisions", lowerIsBetter := true }
def inputBits : Metric := { name := "inputBits", lowerIsBetter := false }

/-- G1: the metric values of `direct`, written by hand. -/
def vD : List (Metric × Nat) := [(maxError, 0), (divisions, 1), (inputBits, 29)]
/-- G1: the metric values of `split`, written by hand. -/
def vS : List (Metric × Nat) := [(maxError, 0), (divisions, 3), (inputBits, 32)]
/-- G1: the metric values of `fixed`, written by hand. -/
def vF : List (Metric × Nat) := [(maxError, 2), (divisions, 0), (inputBits, 16)]

/-! ## Claims as an issuer writes them -/

/-- The parameter `x` from `0` to `hi`. -/
def upTo (hi : Int) : Assurance.Domain := ⟨[("x", ⟨0, hi⟩)]⟩

/-- A proven claim with the id `id` about the text `text` at `site`, for `x` in
`[0, 65535]`. -/
def issued (id : String) (site : Site) (text : String) : Assurance.Claim :=
  { id, status := .proven, evidence := "", scope := "", premises := [], assumptions := [],
    subject := some (subject site text), domain := some (upTo 65535) }

def kD : Assurance.Claim := issued "scale.direct.realizes" .rust L_direct
def kS : Assurance.Claim := issued "scale.split.realizes" .rust L_split
def kF : Assurance.Claim := issued "scale.fixed.realizes" .wgsl L_fixed

/-- `K`: the claims of the three realizations, each with its own id. -/
def K : List Assurance.Claim := [kD, kS, kF]

/-- G2: the id of a claim renamed to the one id that a single profile asks of every
candidate. -/
def renamed (c : Assurance.Claim) : Assurance.Claim := { c with id := "scale.realizes" }

/-! ## Profiles -/

/-- `Pown id`: the claim `id`, proven, for `x` in `[0, 65535]`, with no subject (so it is
asked of each candidate about its own subject). -/
def Pown (id : String) : Assurance.Profile :=
  [{ claim := id, required := .proven, domain := some (upTo 65535) }]

def Pcommon : Assurance.Profile := Pown "scale.realizes"

/-- G2: the empty profile. -/
def P0 : Assurance.Profile := []

/-! ## Candidates (G3) -/

/-- G3: a candidate built from a plan: the name of the chosen realization, and the subject
that `Plan.code?` and `subject` give for the code generated under `fn`. The values and the
claims are given. -/
def candidate (p : Plan scale needTrial) (l : Lowering wordConvention p.chosen) (fn : String)
    (values : List (Metric × Nat)) (claims : List Assurance.Claim) : Except Refusal Candidate :=
  (p.code? l fn).map fun code =>
    { name := p.chosen.name, subject := subject p.chosen.site code.print, values, claims }

/-- G3: the candidate that was built. When the builder refused, a candidate that no claim can
be about; the theorems `cD_built`, `cS_built`, `cF_built` and `cD2_built` state that this
does not happen for the candidates of the trial. -/
def built (e : Except Refusal Candidate) : Candidate :=
  match e with
  | .ok c => c
  | .error _ => { name := "", subject := "", values := [], claims := [] }

def cD : Candidate := built (candidate pD directLowering "scale" vD [renamed kD])
def cS : Candidate := built (candidate pS splitLowering "scale" vS [renamed kS])
def cF : Candidate := built (candidate pF fixedLowering "scale" vF [renamed kF])

/-- `cD` with the subject of the code generated under `scale2`, and the name `direct`. -/
def cD2 : Candidate := built (candidate pD directLowering "scale2" vD [renamed kD])

theorem cD_built : candidate pD directLowering "scale" vD [renamed kD] = .ok cD := rfl
theorem cS_built : candidate pS splitLowering "scale" vS [renamed kS] = .ok cS := rfl
theorem cF_built : candidate pF fixedLowering "scale" vF [renamed kF] = .ok cF := rfl
theorem cD2_built : candidate pD directLowering "scale2" vD [renamed kD] = .ok cD2 := rfl

/-! ## Quality requirements

Only the three that lead to a plan (H2) and the one of H12 are declared; they are `Q1`, `Q2`
and `Q4` of the second trial, with the same values. -/

def Q1 : Quality.Requirement := { hard := [], objectives := [maxError, divisions] }
def Q2 : Quality.Requirement :=
  { hard := [{ metric := maxError, limit := 2 }], objectives := [divisions, maxError] }
def Q4 : Quality.Requirement :=
  { hard := [{ metric := inputBits, limit := 30 }], objectives := [divisions] }

/-! ## Requests and sites -/

def Rp : Request := { evidence := .proven, further := [] }
def Rt : Request := { evidence := .tested, further := [] }

/-- The further requirement of `Rf`: `scale.nowrap`, proven, about `"scale"`, for `x` in
`[0, 65535]`. -/
def nowrap : Further :=
  { requirement := { claim := "scale.nowrap", required := .proven, subject := some "scale",
                     domain := some (upTo 65535) },
    level := .proven }

def Rf : Request := { Rp with further := [nowrap] }

def A : List Site := [.rust, .wgsl]

/-! ## From the chosen name to the code (G4) -/

/-- G4: the name in a decision that names one candidate. -/
def chosenName : Decision → Option String
  | .chosen n _ => some n
  | .tieBroken n _ => some n
  | _ => none

/-- G4: the Rust function for the realization of that name, by its plan and lowering. A match,
because the type of the lowering depends on the realization. -/
def rustOf (req : Request) (claims : List Assurance.Claim) (available : List Site) :
    String → Option (Except (List Refusal) Rust.U32FnDef)
  | "direct" => some (Plan.toRust? req claims available pD directLowering bT "scale")
  | "split" => some (Plan.toRust? req claims available pS splitLowering bT "scale")
  | "fixed" => some (Plan.toRust? req claims available pF fixedLowering bT "scale")
  | _ => none

/-- G4: the WGSL function for the realization of that name, by its plan and lowering. -/
def wgslOf (req : Request) (claims : List Assurance.Claim) (available : List Site) :
    String → Option (Except (List Refusal) Wgsl.U32FnDef)
  | "direct" => some (Plan.toWgsl? req claims available pD directLowering bT "scale")
  | "split" => some (Plan.toWgsl? req claims available pS splitLowering bT "scale")
  | "fixed" => some (Plan.toWgsl? req claims available pF fixedLowering bT "scale")
  | _ => none

/-! ## The path, end to end -/

/-- The candidates of the trial. -/
def cands : List Candidate := [cD, cS, cF]

/-- The text of the Rust function that the path gives under the quality requirement `q`:
select, look the chosen name up, check with `Rp` and the claims `K`, print. -/
def rustPath (q : Quality.Requirement) : Option String := do
  let n ← chosenName (selectWith Pcommon q cands).decision
  match ← rustOf Rp K A n with
  | .ok f => some f.print
  | .error _ => none

/-- As `rustPath`, for WGSL. -/
def wgslPath (q : Quality.Requirement) : Option String := do
  let n ← chosenName (selectWith Pcommon q cands).decision
  match ← wgslOf Rp K A n with
  | .ok f => some f.print
  | .error _ => none

end PlanCheck
