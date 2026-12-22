import EvidenceContracts.Controls
import RealizationEvidence.DesignB
import RealizationEvidence.DesignC2

/-!
# The core on both bases: C′ (`Impl'`, `Link'`) and B (`CandidateRealization`, `Adopted`)

Each adapter only computes the required contract from what its design holds: the
implementation's subject and function, the use's convention and `Bounds`, the need's accuracy
and the allowed names. No copied declaration changes. Under this core, B's own `domain`,
`accuracy` and `claim` fields are not read (only `CFit` is kept), and C′'s `Contract'` is not used.
-/

namespace EvidenceContracts

open Evident.Computation Evident.Verification Evidentc Evidentc.Realization RealizationEvidence
open Evidentc.Realization.Examples

variable {α : Type} {m : α → Nat}

/-! ## C′ -/

def reqOfLink (need : Need Site α) (conv : Convention need.interface)
    (impl : Impl' need.interface) (convName : String) (params : List String)
    (b : Bounds need conv) (allowed : List String) : EContract m need.interface :=
  ⟨⟨impl.subject, impl.run⟩, conv, convName, .model, need.accuracy, params, b.intervals, allowed⟩

/-- One requirement on an implementation of C′, admitted on the evidence `evs`. -/
structure LinkE (need : Need Site α) (conv : Convention need.interface)
    (impl : Impl' need.interface) (evs : List (Evid m need.interface)) where
  convName : String
  params : List String
  bounds : Bounds need conv
  level : Level
  allowed : List String := []
  admit : Admit evs (reqOfLink (m := m) need conv impl convName params bounds allowed) level

/-- **EC8 on C′.** At `proven`, the need's accuracy on every input the use supplies: the
conclusion of `Fit.meets`. -/
theorem LinkE.meets_of_proven {need : Need Site α} {conv : Convention need.interface}
    {impl : Impl' need.interface} {evs : List (Evid m need.interface)}
    (l : LinkE need conv impl evs) (h : l.level = .proven) (i : need.interface.ρ)
    (hi : need.space (need.interface.readIn i)) :
    need.accuracy.Holds (m (need.interface.readIn i)) (need.interface.readOut (impl.run i)) := by
  have hp := l.admit
  rw [h] at hp
  exact (Admit.holds_of_proven hp).2 i (l.bounds.inside i hi)

/-! ## B -/

def reqOfCandidate (need : Need Site α) (conv : Convention need.interface)
    (c : CandidateRealization Site m need.interface) (convName : String) (params : List String)
    (b : Bounds need conv) (allowed : List String) : EContract m need.interface :=
  ⟨⟨c.subject, c.impl⟩, conv, convName, .model, need.accuracy, params, b.intervals, allowed⟩

/-- An adopted candidate of B, admitted on the evidence `evs`. -/
structure AdoptedE (need : Need Site α) (conv : Convention need.interface)
    (evs : List (Evid m need.interface)) where
  chosen : CandidateRealization Site m need.interface
  fit : CFit need chosen
  convName : String
  params : List String
  bounds : Bounds need conv
  level : Level
  allowed : List String := []
  admit : Admit evs (reqOfCandidate need conv chosen convName params bounds allowed) level

/-- **EC8 on B.** -/
theorem AdoptedE.meets_of_proven {need : Need Site α} {conv : Convention need.interface}
    {evs : List (Evid m need.interface)} (x : AdoptedE need conv evs) (h : x.level = .proven)
    (i : need.interface.ρ) (hi : need.space (need.interface.readIn i)) :
    need.accuracy.Holds (m (need.interface.readIn i))
      (need.interface.readOut (x.chosen.impl i)) := by
  have hp := x.admit
  rw [h] at hp
  exact (Admit.holds_of_proven hp).2 i (x.bounds.inside i hi)

/-- The two adapters compute the same contract for the same implementation: every result on the
core holds on both bases alike. -/
theorem adapters_agree (need : Need Site α) (conv : Convention need.interface)
    (impl : Impl' need.interface) (c : CandidateRealization Site m need.interface)
    (hs : impl.subject = c.subject) (hr : impl.run = c.impl) (convName : String)
    (params : List String) (b : Bounds need conv) (allowed : List String) :
    reqOfLink (m := m) need conv impl convName params b allowed =
      reqOfCandidate need conv c convName params b allowed := by
  unfold reqOfLink reqOfCandidate
  rw [hs, hr]

/-! ## The controls through both adapters -/

def implFixedC : Impl' wordInterface := ⟨"fixed", fixedSubject, .wgsl, fixedImpl⟩
def implSplitC : Impl' wordInterface := ⟨"split", splitSubject, .rust, splitImpl⟩
def implMixedC : Impl' wordInterface := ⟨"mixed", fixedSubject, .wgsl, splitImpl⟩
def mixedB : CandidateRealization Site scale wordInterface := { fixedB with impl := splitImpl }

theorem K1_C' :
    ¬ Admit [k1e] (reqOfLink (m := scale) needSmall wordConvention implFixedC "word" ["x"]
      boundsSmall []) .tested := K1_C
theorem K1_B :
    ¬ Admit [k1e] (reqOfCandidate needSmall wordConvention fixedB "word" ["x"] boundsSmall [])
      .tested := K1_C
theorem K5b_C' :
    ¬ Admit [k1e] (reqOfLink (m := scale) needApprox wordConvention implMixedC "word" ["x"]
      boundsApprox []) .tested := K5b_C
theorem K5b_B :
    ¬ Admit [k1e] (reqOfCandidate needApprox wordConvention mixedB "word" ["x"] boundsApprox [])
      .tested := K5b_C
theorem K6_C' :
    ¬ Admit [k6be] (reqOfLink (m := scale) needApprox wordConvention implFixedC "word" ["x"]
      boundsApprox []) .tested := K6_C.2
theorem K6_B :
    ¬ Admit [k6be] (reqOfCandidate needApprox wordConvention fixedB "word" ["x"] boundsApprox [])
      .tested := K6_C.2
theorem KSUP_C' :
    ¬ Admit [ksupE, ksupF] (reqOfLink (m := scale) needSmall wordConvention implFixedC "word"
      ["x"] boundsSmall []) .proven := KSUP_C
theorem KSUP_B :
    ¬ Admit [ksupE, ksupF] (reqOfCandidate needSmall wordConvention fixedB "word" ["x"]
      boundsSmall []) .proven := KSUP_C

/-- R6 on C′: `split` stated within 0 serves the exact full-word need, and gives `Fit.meets`'s
conclusion. -/
def r6Link : LinkE needFull wordConvention implSplitC [r6E] where
  convName := "word"
  params := ["x"]
  bounds := boundsFull
  level := .proven
  admit := R6_C

/-- R6 on B. -/
def r6Adopted : AdoptedE needFull wordConvention [r6E] where
  chosen := splitB
  fit := { covers := fun _ h => h, accuracy := rfl, site := rfl }
  convName := "word"
  params := ["x"]
  bounds := boundsFull
  level := .proven
  admit := R6_C

theorem r6_meets (x : BitVec 32) :
    (Accuracy.exact).Holds (scale x.toNat) (splitImpl x).toNat ∧
      (Accuracy.exact).Holds (scale x.toNat) (splitB.impl x).toNat :=
  ⟨r6Link.meets_of_proven rfl x x.isLt, r6Adopted.meets_of_proven rfl x x.isLt⟩

/-- R5's tier T2 on both bases (`fixedWideB` covers the tier). -/
def t2Link : LinkE needT2 wordConvention implFixedC r5Evs where
  convName := "word"
  params := ["x"]
  bounds := boundsT2
  level := .tested
  admit := R5_C.2.1

def t2Adopted : AdoptedE needT2 wordConvention r5Evs where
  chosen := fixedWideB
  fit := { covers := fun _ h => h.2, accuracy := rfl, site := rfl }
  convName := "word"
  params := ["x"]
  bounds := boundsT2
  level := .tested
  admit := R5_C.2.1

end EvidenceContracts
