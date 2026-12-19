import Evidentc.Realization.Examples
import Evidentc.Realization.Pipeline

/-!
# Scenarios of the path: one model, several requests

The model is `Examples.scale`, with the realizations `direct`, `split` and `fixed` of
`Evidentc.Realization.Examples`, all at the Rust site (`fixedRust` is `fixed` with the same
implementation and proof at that site). Only the request changes from one scenario to the
next. Each scenario pins the printed Rust and the text of the record.

The costs are counts of division and remainder operations read from the expression of each
implementation. They are not measurements, and no scenario claims a speed.
-/

namespace Evidentc.Realization.Scenarios

open Evidentc Evident.Computation Evident.Verification
open Evidentc.Realization.Examples Evidentc.Realization.Pipeline
open Evident.Computation.Quality (Metric)

/-- `fixed` at the Rust site. -/
def fixedRust : Realization Site scale wordInterface := { fixed with site := .rust }

def fixedRustLowering : Lowering wordConvention fixedRust where
  model := fixedModel
  arity := fun _ => rfl
  agrees := fixedModel.denote_eq

/-- A count of division and remainder operations, read from the expression. -/
def divisions : Metric := { name := "divisions", lowerIsBetter := true }

def counted (n : Nat) : CostFact :=
  { metric := divisions, value := n, provenance := .derived "the expression" }

/-- A need for the plain interface on Rust, with proven evidence. -/
def need (space : Nat → Prop) (guarantee : Guarantee) : Need Site Nat where
  interface := wordInterface
  space := space
  guarantee := guarantee
  sites := fun s => s == .rust
  evidence := .proven
  profile := []

def allCapabilities : List Capability := [.multiply, .divide, .shift]

/-- What changes from one scenario to the next. -/
structure Setting where
  space : Nat → Prop
  /-- The description of `space`. -/
  scope : String
  guarantee : Guarantee
  objectives : List Metric
  capabilities : List Capability := allCapabilities
  claims : List Assurance.Claim := Examples.claims
  tie : TieRule := .none

/-- The request of a setting: `scale`, the plain interface and convention, the Rust target. -/
def Setting.request (s : Setting) : Request Nat where
  subject := "scale x = 7 * x / 10"
  function := "scale"
  need := need s.space s.guarantee
  scope := s.scope
  convention := wordConvention
  available := [.rust]
  capabilities := s.capabilities
  claims := s.claims
  objectives := s.objectives
  tie := s.tie

def full : Nat → Prop := fun a => a < 2 ^ 32
def small : Nat → Prop := fun a => a < 65536

def fullText : String := "x < 2^32"
def smallText : String := "x < 65536"

/-! ## Fit of each realization, for each kind of need -/

theorem direct_not_full (g : Guarantee) : ¬ Fit (need full g) direct := fun h =>
  have : 7 * 613566757 < 2 ^ 32 := h.covers 613566757 (show 613566757 < 2 ^ 32 by decide)
  absurd this (by decide)

theorem fixed_not_exact (space : Nat → Prop) : ¬ Fit (need space .exact) fixedRust := fun h =>
  have : (Guarantee.within 2).implies .exact = true := h.guarantee
  absurd this (by decide)

theorem direct_small (g : Guarantee) : Fit (need small g) direct where
  covers := fun a (h : a < 65536) => show 7 * a < 2 ^ 32 by omega
  guarantee := by cases g <;> rfl
  site := rfl

theorem split_full (g : Guarantee) : Fit (need full g) split where
  covers := fun _ h => h
  guarantee := by cases g <;> rfl
  site := rfl

theorem split_small (g : Guarantee) : Fit (need small g) split where
  covers := fun a (h : a < 65536) => show a < 2 ^ 32 by omega
  guarantee := by cases g <;> rfl
  site := rfl

theorem fixed_small_within : Fit (need small (.within 2)) fixedRust where
  covers := fun _ h => h
  guarantee := rfl
  site := rfl

/-! ## The candidates of a setting -/

def directCandidate (s : Setting) (fit : FitDecision s.request.need direct) :
    Candidate scale s.request where
  realization := direct
  lowering := directLowering
  domain := "7 * x < 2^32"
  requires := [.multiply, .divide]
  costs := [counted 1]
  fit := fit

def splitCandidate (s : Setting) (fit : FitDecision s.request.need split) :
    Candidate scale s.request where
  realization := split
  lowering := splitLowering
  domain := "x < 2^32"
  requires := [.multiply, .divide]
  costs := [counted 3]
  fit := fit

def fixedCandidate (s : Setting) (fit : FitDecision s.request.need fixedRust) :
    Candidate scale s.request where
  realization := fixedRust
  lowering := fixedRustLowering
  domain := "x < 65536"
  requires := [.multiply, .shift]
  costs := [counted 0]
  fit := fit

/-- The three candidates, with the fit of each for the setting's need. -/
def candidates (s : Setting) (d : FitDecision s.request.need direct)
    (sp : FitDecision s.request.need split) (f : FitDecision s.request.need fixedRust) :
    List (Candidate scale s.request) :=
  [directCandidate s d, splitCandidate s sp, fixedCandidate s f]

/-- The candidates for an exact need on every word. -/
def fullExact (s : Setting) (hs : s.space = full := by rfl)
    (hg : s.guarantee = .exact := by rfl) : List (Candidate scale s.request) :=
  candidates s
    (.unfit .domain (by unfold Setting.request; rw [hs]; exact direct_not_full _))
    (.fits (by unfold Setting.request; rw [hs]; exact split_full _))
    (.unfit .guarantee (by unfold Setting.request; rw [hg]; exact fixed_not_exact _))

/-- The candidates for an exact need on the inputs below `65536`. -/
def smallExact (s : Setting) (hs : s.space = small := by rfl)
    (hg : s.guarantee = .exact := by rfl) : List (Candidate scale s.request) :=
  candidates s
    (.fits (by unfold Setting.request; rw [hs]; exact direct_small _))
    (.fits (by unfold Setting.request; rw [hs]; exact split_small _))
    (.unfit .guarantee (by unfold Setting.request; rw [hg]; exact fixed_not_exact _))

/-- The candidates for a need within `2` on the inputs below `65536`. -/
def smallWithin (s : Setting) (hs : s.space = small := by rfl)
    (hg : s.guarantee = .within 2 := by rfl) : List (Candidate scale s.request) :=
  candidates s
    (.fits (by unfold Setting.request; rw [hs]; exact direct_small _))
    (.fits (by unfold Setting.request; rw [hs]; exact split_small _))
    (.fits (by unfold Setting.request; rw [hs, hg]; exact fixed_small_within))

/-! ## Scenarios -/

/-- A. Exactness on every word. -/
def A : Setting :=
  { space := full, scope := fullText, guarantee := .exact, objectives := [maxError, divisions] }

/-- B. Within `2` below `65536`, fewest divisions first. -/
def B : Setting :=
  { space := small, scope := smallText, guarantee := .within 2,
    objectives := [divisions, maxError] }

/-- E. As A, in an environment without divide. -/
def E : Setting := { A with capabilities := [.multiply, .shift] }

#eval IO.println ((run A.request (fullExact A)).code?.getD "no code")
#eval IO.println (run A.request (fullExact A)).text
#eval IO.println ((run B.request (smallWithin B)).code?.getD "no code")
#eval IO.println (run B.request (smallWithin B)).text
#eval IO.println ((run E.request (fullExact E)).code?.getD "no code")
#eval IO.println (run E.request (fullExact E)).text

end Evidentc.Realization.Scenarios
