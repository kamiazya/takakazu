import Evident
import Evidentc.Realization.Plan

/-!
# What the trial writes without the product: literals, claims, metrics, the grid's axes

This module imports only `Evident` and `Evidentc.Realization.Plan` (for `Site`, whose blob is
the same at `7a527f6` and at every combination, PREREGISTRATION.md, R1), so that it builds at
the base `7a527f6` as well, where the hand-written twins of P2(c) are evaluated.

Everything here is written from PREREGISTRATION.md (oracle A's text, sections C and D), not
computed by the product: the literal texts, the claims `K1` to `K8`, the metrics by name, the
quality requirements `QA` to `QL`, and the axes of the grid in oracle A's order.
-/

namespace OfferTrial

open Evident.Computation Evident.Verification Evidentc.Realization
open Evident.Computation.Quality (Metric)

/-! ## The literal texts (section C) -/

def L_direct : String := "pub fn scale(x: u32) -> u32 {\n    x.wrapping_mul(7u32) / 10u32\n}"

def L_split : String :=
  "pub fn scale(x: u32) -> u32 {\n    (x / 10u32).wrapping_mul(7u32).wrapping_add((x % 10u32).wrapping_mul(7u32) / 10u32)\n}"

def L_fixed : String := "fn scale(x: u32) -> u32 {\n    return (x * 45875u) >> 16u;\n}"

/-- The label of a printed text: `TD`, `TS`, `TF` only by equality with the literals, `T?`
otherwise (section C). -/
def labelOf (text : String) : String :=
  if text == L_direct then "TD"
  else if text == L_split then "TS"
  else if text == L_fixed then "TF"
  else "T?"

/-- The subject of a claim about `text` at the site named `site`, written by the trial as the
site, a colon and a space, and the text. -/
def about (site text : String) : String := site ++ ": " ++ text

/-- The label of a subject: `site:label`, as oracle A writes it (for example `rust:TD`). A
subject not of the form `<site>: <text>` gives `?:T?`. -/
def subjectLabel (s : String) : String :=
  if s.startsWith "rust: " then "rust:" ++ labelOf (s.drop 6).copy
  else if s.startsWith "wgsl: " then "wgsl:" ++ labelOf (s.drop 6).copy
  else "?:T?"

/-! ## Claims `K1` to `K8` (oracle A) -/

/-- The parameter `x` from `0` to `hi`. -/
def upTo (hi : Int) : Assurance.Domain := ⟨[("x", ⟨0, hi⟩)]⟩

/-- A claim with the id `id` and the status `st`, about `subject` over `x ∈ [0, hi]`. -/
def claimAt (id : String) (st : Assurance.Status) (subject : String) (hi : Int) :
    Assurance.Claim :=
  { id, status := st, evidence := "", scope := "", premises := [], assumptions := [],
    subject := some subject, domain := some (upTo hi) }

def K1 : Assurance.Claim := claimAt "scale.direct.realizes" .proven (about "rust" L_direct) 65535
def K2 : Assurance.Claim := claimAt "scale.split.realizes" .proven (about "rust" L_split) 65535
def K3 : Assurance.Claim := claimAt "scale.fixed.realizes" .proven (about "wgsl" L_fixed) 65535
def K4 : Assurance.Claim := claimAt "scale.direct.realizes" .tested (about "rust" L_direct) 65535
def K5 : Assurance.Claim := claimAt "scale.split.realizes" .proven (about "rust" L_direct) 65535
def K6 : Assurance.Claim := claimAt "scale.direct.realizes" .proven (about "rust" L_split) 65535
/-- `scale.reviewed`, proven, with no subject and no range. -/
def K7 : Assurance.Claim :=
  { id := "scale.reviewed", status := .proven, evidence := "", scope := "", premises := [],
    assumptions := [] }
def K8 : Assurance.Claim := claimAt "scale.fixed.realizes" .proven (about "wgsl" L_fixed) 65534

/-- The claims with their names, in increasing number. -/
def allClaims : List (String × Assurance.Claim) :=
  [("K1", K1), ("K2", K2), ("K3", K3), ("K4", K4), ("K5", K5), ("K6", K6), ("K7", K7),
   ("K8", K8)]

/-- The claim subset `m`: `Kj` is in it when bit `j - 1` of `m` is set. -/
def subset (m : Nat) : List (String × Assurance.Claim) :=
  (allClaims.zip (List.range 8)).filterMap fun (k, j) =>
    if (m >>> j) % 2 == 1 then some k else none

/-! ## Metrics, by name (section D; the names of `Offer.Metrics`) -/

def maxError : Metric := { name := "maxError", lowerIsBetter := true }
def divisions : Metric := { name := "divisions", lowerIsBetter := true }
def selections : Metric := { name := "selections", lowerIsBetter := true }
def loops : Metric := { name := "loops", lowerIsBetter := true }
def operations : Metric := { name := "operations", lowerIsBetter := true }

/-- The values of section D for `direct`, `split`, `fixed` (and `impostor`, as `direct`),
without `operations`, which is not predicted. -/
def valuesD : List (Metric × Nat) := [(maxError, 0), (divisions, 1), (selections, 0), (loops, 0)]
def valuesS : List (Metric × Nat) := [(maxError, 0), (divisions, 3), (selections, 0), (loops, 0)]
def valuesF : List (Metric × Nat) := [(maxError, 2), (divisions, 0), (selections, 0), (loops, 0)]

/-! ## Quality requirements (oracle A) -/

def QA : Quality.Requirement := { hard := [], objectives := [maxError, divisions] }
def QC2 : Quality.Requirement :=
  { hard := [{ metric := maxError, limit := 2 }], objectives := [divisions] }
def QC0 : Quality.Requirement :=
  { hard := [{ metric := maxError, limit := 0 }], objectives := [divisions] }
def QT : Quality.Requirement := { hard := [], objectives := [maxError] }
def QL : Quality.Requirement := { hard := [], objectives := [maxError], tie := .leastName }

def qualities : List (String × Quality.Requirement) :=
  [("QA", QA), ("QC2", QC2), ("QC0", QC0), ("QT", QT), ("QL", QL)]

/-! ## Sites, in oracle A's order -/

def siteSets : List (List String × List Site) :=
  [([], []), (["rust"], [.rust]), (["wgsl"], [.wgsl]), (["rust", "wgsl"], [.rust, .wgsl])]

def listNames : List String := ["L1", "L2", "L3", "L4", "L5"]

def requestNames : List String := ["R0", "R1"]

/-! ## JSON, as oracle A prints it (`sort_keys`, no spaces) -/

/-- A JSON string. The strings of the grid have no character that needs an escape other than
these. -/
def jstr (s : String) : String :=
  "\"" ++ (s.replace "\\" "\\\\" |>.replace "\"" "\\\"" |>.replace "\n" "\\n") ++ "\""

def jarr (xs : List String) : String := "[" ++ ",".intercalate (xs.map jstr) ++ "]"

def jopt : Option String → String
  | some s => jstr s
  | none => "null"

/-- An object with the keys in the order given; the callers give them sorted. -/
def jobj (fields : List (String × String)) : String :=
  "{" ++ ",".intercalate (fields.map fun (k, v) => jstr k ++ ":" ++ v) ++ "}"

end OfferTrial
