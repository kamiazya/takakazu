/-!
# Relation-based test specifications

A test that compares an output with a reference output needs an oracle for the output. A
relation-based (metamorphic) test needs none: it runs the code on a source input and on a
follow-up input derived from it, and checks a relation between the two outputs (Segura, Fraser,
Sanchez and Ruiz-Cortés, "A Survey on Metamorphic Testing", IEEE Transactions on Software
Engineering 42(9), 2016, https://doi.org/10.1109/TSE.2016.2532875, for the notions of source and
follow-up test case and of metamorphic relation; no text or formalization is taken from it).

`Spec` is such a specification as a value: a decidable precondition on the test case, the
source input, the transformation that gives the follow-up input (which may read the source
output, as the decoding of an encoded value does), and the relation between the outputs. It
names two executions, of `f` and of `g`, which are the same function for a symmetry or a
monotonicity and an encoder and a decoder for a round trip.

The module is about any types and any functions: it depends on no generator, no IR and no
target, and on Lean core only. What a run of the checker over a list of test cases establishes
is stated by the theorems below, and it is exactly a statement about the listed test cases
(`violations_eq_nil_iff`): a passing run is a sampled observation, and `Spec.Holds`, the
statement about every test case, is proven separately or not at all.

Searched for an existing definition of a relation between two executions, with the words
`metamorphic`, `followUp`, `follow-up` and `oracle`: Lean core v4.19.0, `Evidentc/`, `std/` and
the other experiments; and, in the copies that the experiments with mathlib pin (mathlib at
revision `c44e0c8e`, Plausible at `77e08edd`, Batteries as mathlib requires it), the sources of
mathlib, Plausible and Batteries. No match in any of them. `Evident.Verification.Contract` is a
precondition and a postcondition of one execution. Plausible's `Testable p` tests a proposition
on generated values, with shrinking; `Spec.Holds` could be given to it as the proposition, but
it has no notion of a source and a follow-up execution, and using it would make this module
depend on a package outside Lean core. The search tools Loogle and LeanSearch were not used.
-/

namespace Metamorphic

/-- A relation-based test specification over test cases `ι`: the first execution maps `α` to
`β`, the second `α'` to `β'`. -/
structure Spec (ι α β α' β' : Type) where
  /-- The precondition of the test case: the relation is claimed only where it holds. -/
  pre : ι → Bool
  /-- The source input. -/
  source : ι → α
  /-- The follow-up input, from the test case and the source output. -/
  followUp : ι → β → α'
  /-- The relation between the source output and the follow-up output. -/
  rel : ι → β → β' → Bool

namespace Spec

variable {ι α β α' β' : Type} (s : Spec ι α β α' β')

/-- The relation on one test case: two executions and one comparison. No reference output. -/
def check (f : α → β) (g : α' → β') (i : ι) : Bool :=
  let y := f (s.source i)
  s.rel i y (g (s.followUp i y))

/-- The property that the specification states: the relation on every test case that satisfies
the precondition. -/
def Holds (f : α → β) (g : α' → β') : Prop := ∀ i, s.pre i = true → s.check f g i = true

/-- The test cases of a list that satisfy the precondition: the ones a run exercises. -/
def exercised (inputs : List ι) : List ι := inputs.filter s.pre

/-- The test cases of a list that satisfy the precondition and fail the relation. -/
def violations (f : α → β) (g : α' → β') (inputs : List ι) : List ι :=
  inputs.filter (fun i => s.pre i && !s.check f g i)

/-- **What a passing run establishes**: the relation on the listed test cases that satisfy the
precondition, and nothing about any other test case. -/
theorem violations_eq_nil_iff (f : α → β) (g : α' → β') (inputs : List ι) :
    s.violations f g inputs = [] ↔ ∀ i ∈ inputs, s.pre i = true → s.check f g i = true := by
  simp only [violations, List.filter_eq_nil_iff, Bool.and_eq_true, Bool.not_eq_true',
    not_and, Bool.not_eq_false]

/-- **No false alarm**: where the property is proven, no run reports a violation, whatever the
test cases. -/
theorem violations_eq_nil_of_holds {f : α → β} {g : α' → β'} (h : s.Holds f g) (inputs : List ι) :
    s.violations f g inputs = [] :=
  (s.violations_eq_nil_iff f g inputs).2 (fun i _ hp => h i hp)

/-- **A reported violation refutes the property.** -/
theorem not_holds_of_mem_violations {f : α → β} {g : α' → β'} {inputs : List ι} {i : ι}
    (h : i ∈ s.violations f g inputs) : ¬ s.Holds f g := by
  intro hh
  rw [s.violations_eq_nil_of_holds hh inputs] at h
  cases h

/-- **A vacuous run passes**: when no listed test case satisfies the precondition, there is no
violation whatever the functions are. A run therefore reports how many test cases it
exercised. -/
theorem violations_eq_nil_of_exercised_eq_nil {inputs : List ι} (h : s.exercised inputs = [])
    (f : α → β) (g : α' → β') : s.violations f g inputs = [] := by
  rw [violations_eq_nil_iff]
  intro i hi hp
  have : i ∈ s.exercised inputs := List.mem_filter.2 ⟨hi, hp⟩
  rw [h] at this
  cases this

/-- **The blind spot, in general**: a specification whose relation accepts the output `c` twice
holds of the function that returns `c` on every input. A relation of this kind cannot tell the
kernel from a function that ignores its input. -/
theorem holds_const {β : Type} (s : Spec ι α β α' β) (c : β) (hr : ∀ i, s.rel i c c = true) :
    s.Holds (fun _ => c) (fun _ => c) := fun i _ => hr i

end Spec

end Metamorphic
