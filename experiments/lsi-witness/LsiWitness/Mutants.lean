import LsiWitness.Examples

/-!
# Mutated checkers, each with one case changed

Three mutants of `analyze`, which the generator can print vectors with
(`generate vectors --mutant NAME`), so that check.sh can require the oracle to catch each:

* `dropConst`: `addConst c a` recognized with the impulse response of `a` (the constant
  dropped);
* `zshiftCyclic`: `zshift k a` recognized as `shift k a` (the zero-padded boundary taken for
  the cyclic one);
* `uncheckedWitness`: when nothing is recognized, the first candidate of `linCandidates`
  returned as a counterexample to linearity without checking it.

For each, a theorem decided by the kernel shows on one operator that the mutant's verdict
breaks the statement of `recognition_sound` or of `refutation_sound_linear`
(`mutant_dropConst_wrong`, `mutant_zshiftCyclic_wrong`, `mutant_uncheckedWitness_wrong`).

This module imports Lean core and `NttConvolution` only; through `NttConvolution` it depends
transitively on `experiments/modular-arithmetic` and evidentc.
-/

namespace LsiWitness

open NttConvolution Op

inductive Mutant where
  | dropConst
  | zshiftCyclic
  | uncheckedWitness
  deriving Repr, DecidableEq

def Mutant.name : Mutant → String
  | .dropConst => "drop-const"
  | .zshiftCyclic => "zshift-cyclic"
  | .uncheckedWitness => "unchecked-witness"

def Mutant.all : List Mutant := [.dropConst, .zshiftCyclic, .uncheckedWitness]

/-- `structural` with the case of the mutant changed. -/
def structuralM (mu : Mutant) (n m : Nat) : Op → Option (List Nat)
  | .input => some ((List.range n).map fun j => if j = 0 then 1 % m else 0)
  | .shift k a => (structuralM mu n m a).map fun h =>
    (List.range n).map fun j => h.getD (cidx n k j) 0
  | .scale c a => (structuralM mu n m a).map fun h =>
    (List.range n).map fun j => c * h.getD j 0 % m
  | .add a b =>
    match structuralM mu n m a, structuralM mu n m b with
    | some ha, some hb => some ((List.range n).map fun j => (ha.getD j 0 + hb.getD j 0) % m)
    | _, _ => none
  | .addConst _ a => if mu = .dropConst then structuralM mu n m a else none
  | .zshift k a =>
    if mu = .zshiftCyclic then
      (structuralM mu n m a).map fun h => (List.range n).map fun j => h.getD (cidx n k j) 0
    else none
  | _ => none

def analyzeM (mu : Mutant) (n m : Nat) (op : Op) : Verdict :=
  match structuralM mu n m op with
  | some h => .lsi h
  | none =>
    if mu = .uncheckedWitness then
      match (linCandidates n m).head? with
      | some w => .notLinear w
      | none => .unknown
    else
      match findLin n m op with
      | some w => .notLinear w
      | none =>
        match findSi n m op with
        | some w => .notShiftInvariant w
        | none => .unknown

/-- The checker, or a mutant of it. -/
def analyzeWith : Option Mutant → Nat → Nat → Op → Verdict
  | none => analyze
  | some mu => analyzeM mu

/-- The mutant recognizes `x + δ_0` as the identity, which it is not on the zero input. -/
theorem mutant_dropConst_wrong :
    analyzeM .dropConst 4 17 (addConst [1,0,0,0] input) = .lsi [1,0,0,0] ∧
    eval 4 17 (addConst [1,0,0,0] input) (ofList [0,0,0,0]) 0 = 1 ∧
    cconv 4 (ofList [1,0,0,0]) (ofList [0,0,0,0]) 0 % 17 = 0 := by
  decide +kernel

/-- The mutant recognizes the zero-padded delay by one as the cyclic one: on `δ_3` they
differ at the index `0`. -/
theorem mutant_zshiftCyclic_wrong :
    analyzeM .zshiftCyclic 4 17 (zshift 1 input) = .lsi [0,1,0,0] ∧
    eval 4 17 (zshift 1 input) (ofList [0,0,0,1]) 0 = 0 ∧
    cconv 4 (ofList [0,1,0,0]) (ofList [0,0,0,1]) 0 % 17 = 1 := by
  decide +kernel

/-- The mutant calls the zero-padded delay by one nonlinear, with a witness that does not
break linearity; the operator is linear (`zshift_linear`). -/
theorem mutant_uncheckedWitness_wrong :
    analyzeM .uncheckedWitness 4 17 (zshift 1 input) =
      .notLinear (.additive [0,0,0,0] [0,0,0,0] 0) ∧
    (LinWitness.additive [0,0,0,0] [0,0,0,0] 0).breaks 4 17 (zshift 1 input) = false ∧
    Linear 4 17 (zshift 1 input) :=
  ⟨by decide +kernel, by decide +kernel, zshift_linear 4 17 1⟩

end LsiWitness
