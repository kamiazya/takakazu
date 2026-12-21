import OfferTrial.Base
import Evidentc.Realization.Select

/-!
# Trial 5: the candidates whose printed form P41 reads (main and E)

This module builds at main (`357c838`) and at E (`eb2b02f`): it imports only trial 4's `Base`
and `Evidentc.Realization.Select`.

- `xr`: the candidate of P41(i), written without the field `own`.
- `T5.cD`, `T5.cS`, `T5.cF`: trial 2's candidates for P41(ii), with the text of trial 4's
  `OfferTrial/Fixture.lean` (which imports `Offer`, absent at main), in the namespace
  `OfferTrial.T5`. At E, `T5S.lean` proves each equal to `Fixture`'s by `rfl`.
-/

namespace OfferTrial

open Evidentc.Realization.Selection (Candidate)

/-- P41(i): a candidate written without `own`. -/
def xr : Candidate := { name := "a", subject := "s", values := [], claims := [] }

namespace T5

open Evident.Verification
open Evident.Computation.Quality (Metric)

def t2maxError : Metric := { name := "maxError", lowerIsBetter := true }
def t2divisions : Metric := { name := "divisions", lowerIsBetter := true }
def t2inputBits : Metric := { name := "inputBits", lowerIsBetter := false }

def vD : List (Metric × Nat) := [(t2maxError, 0), (t2divisions, 1), (t2inputBits, 29)]
def vS : List (Metric × Nat) := [(t2maxError, 0), (t2divisions, 3), (t2inputBits, 32)]
def vF : List (Metric × Nat) := [(t2maxError, 2), (t2divisions, 0), (t2inputBits, 16)]

def issued (id site text : String) : Assurance.Claim :=
  claimAt id .proven (about site text) 65535

def kD : Assurance.Claim := issued "scale.direct.realizes" "rust" L_direct
def kS : Assurance.Claim := issued "scale.split.realizes" "rust" L_split
def kF : Assurance.Claim := issued "scale.fixed.realizes" "wgsl" L_fixed

def renamed (c : Assurance.Claim) : Assurance.Claim := { c with id := "scale.realizes" }

def cD : Candidate :=
  { name := "direct", subject := about "rust" L_direct, values := vD, claims := [renamed kD] }
def cS : Candidate :=
  { name := "split", subject := about "rust" L_split, values := vS, claims := [renamed kS] }
def cF : Candidate :=
  { name := "fixed", subject := about "wgsl" L_fixed, values := vF, claims := [renamed kF] }

end T5

end OfferTrial
