import Conversions.Kinds

/-!
# Realizations

A realization links two things that are kept apart: a mathematical domain `D` (a Lean type
with its own operations and laws, for example `Int` or `Nat`) and a representation `R` (a type
of executable values, for example `BitVec 32`). The link is an interpretation relation
`rel : R → D → Prop`, read "the representation value `r` stands for the domain value `d`".

It is a relation, and is not required to be a function in either direction: a representation
value may stand for no
domain value (a NaN, a word above a bound), for one, or for many (a word stands for every
integer of its residue class); and a domain value may have no representative, one, or many
(the two zeros of binary32). `Realization.ofReading` is the special case of a total function
from `R` to `D`.

An operation `impl` of the representation preserves an operation `op` of the domain on a
domain of validity `valid` (`Realization.Preserves₂`) when related arguments in `valid` give
related results. This is the condition of a logical relation at a first-order binary type
(Mitchell, Representation Independence and Data Abstraction, POPL 1986), with an explicit
domain of validity.

Realizations compose as relations (`Realization.comp`), and preservation composes with them
(`Realization.Preserves₂.comp`): the composite is valid where the outer operation is valid and
every intermediate value is in the validity of the inner one (`Realization.pullValid`).

A conversion between two representations of one domain keeps the value when it maps related
values to related values (`Realization.Converts`); for total readings this is `IsExact` of
`experiments/conversions` (`Realization.converts_ofReading_iff`).

No definition of this notion was found in Lean core (searched `Init` and `Std` for
`Realiz`, `Represent`, `Abstraction`, `Simulation`, `Refines`); the module documentation of
`RealizationRelations.Words` records what the other experiments have.

Mathlib has the unconditional form: `Relator.LiftFun` (`Mathlib/Logic/Relator.lean`, notation
`R ⇒ S`) is `∀ a b, R a b → S (f a) (g b)`, so `ρ.Preserves₂ (fun _ _ => True) op impl` is
`(ρ.rel ⇒ ρ.rel ⇒ ρ.rel) impl op`, and the uniqueness hypothesis of
`Realization.comm_of_leftUnique` is `Relator.LeftUnique ρ.rel`. This agreement is read off the
two definitions and is not checked in Lean, since mathlib is not imported. `Relator.LiftFun`
has no domain of validity, and its module lists composition laws as not done. Mathlib is not used here: this package,
like the two it requires, depends on Lean core and evidentc only. The names follow mathlib's
where they overlap, so that the definitions can be replaced.
-/

namespace RealizationRelations

/-- A realization of the domain `D` by the representation `R`: `rel r d` says that `r` stands
for `d`. -/
structure Realization (D R : Type) where
  rel : R → D → Prop

namespace Realization

variable {D M R R₁ R₂ : Type}

/-- The realization of a total reading `val`: `r` stands for `val r` and for nothing else. -/
abbrev ofReading (val : R → D) : Realization D R := ⟨fun r d => val r = d⟩

/-- `impl` preserves `op` on `valid`: related arguments in `valid` give related results. The
statement is vacuous where nothing is related (an empty relation preserves everything), so an
instance needs a statement that values are related, as `mod32_total` is for `mod32`. -/
def Preserves₂ (ρ : Realization D R) (valid : D → D → Prop) (op : D → D → D)
    (impl : R → R → R) : Prop :=
  ∀ r₁ r₂ d₁ d₂, ρ.rel r₁ d₁ → ρ.rel r₂ d₂ → valid d₁ d₂ → ρ.rel (impl r₁ r₂) (op d₁ d₂)

/-- Preservation on a domain of validity holds on every smaller one. -/
theorem Preserves₂.mono {ρ : Realization D R} {valid valid' : D → D → Prop} {op : D → D → D}
    {impl : R → R → R} (h : ρ.Preserves₂ valid op impl)
    (hv : ∀ d₁ d₂, valid' d₁ d₂ → valid d₁ d₂) : ρ.Preserves₂ valid' op impl :=
  fun r₁ r₂ d₁ d₂ h₁ h₂ hd => h r₁ r₂ d₁ d₂ h₁ h₂ (hv d₁ d₂ hd)

/-- The composite of `σ` (`R` realizes `M`) and `τ` (`M` realizes `D`): `r` stands for `d`
when it stands for some `m` that stands for `d`. -/
abbrev comp (σ : Realization M R) (τ : Realization D M) : Realization D R :=
  ⟨fun r d => ∃ m, σ.rel r m ∧ τ.rel m d⟩

/-- The domain of validity of a composite: `validD` holds, and every pair of intermediate
values that stand for the arguments is in `validM`. -/
def pullValid (τ : Realization D M) (validM : M → M → Prop) (validD : D → D → Prop) :
    D → D → Prop :=
  fun d₁ d₂ => validD d₁ d₂ ∧ ∀ m₁ m₂, τ.rel m₁ d₁ → τ.rel m₂ d₂ → validM m₁ m₂

/-- **Exact realizations compose.** If `impl` preserves `opM` on `validM` under `σ`, and `opM`
preserves `opD` on `validD` under `τ`, then `impl` preserves `opD` under the composite, on
`pullValid τ validM validD`. The proof uses the two hypotheses and nothing else. -/
theorem Preserves₂.comp {σ : Realization M R} {τ : Realization D M} {validM : M → M → Prop}
    {validD : D → D → Prop} {opM : M → M → M} {opD : D → D → D} {impl : R → R → R}
    (hσ : σ.Preserves₂ validM opM impl) (hτ : τ.Preserves₂ validD opD opM) :
    (σ.comp τ).Preserves₂ (pullValid τ validM validD) opD impl := by
  intro r₁ r₂ d₁ d₂ ⟨m₁, hr₁, hm₁⟩ ⟨m₂, hr₂, hm₂⟩ ⟨hd, hm⟩
  exact ⟨opM m₁ m₂, hσ r₁ r₂ m₁ m₂ hr₁ hr₂ (hm m₁ m₂ hm₁ hm₂), hτ m₁ m₂ d₁ d₂ hm₁ hm₂ hd⟩

/-- A law of the domain reaches the representation where representatives are unique: if every
domain value has at most one representative under `ρ` (the relation is left unique, in
mathlib's term) and `op` is commutative, then `impl`
gives the same result in both orders on arguments that stand for values in `valid`. -/
theorem comm_of_leftUnique {ρ : Realization D R} {valid : D → D → Prop} {op : D → D → D}
    {impl : R → R → R} (h : ρ.Preserves₂ valid op impl)
    (huniq : ∀ r r' d, ρ.rel r d → ρ.rel r' d → r = r') (hcomm : ∀ a b, op a b = op b a)
    {r₁ r₂ : R} {d₁ d₂ : D} (h₁ : ρ.rel r₁ d₁) (h₂ : ρ.rel r₂ d₂) (hv : valid d₁ d₂)
    (hv' : valid d₂ d₁) : impl r₁ r₂ = impl r₂ r₁ := by
  have a := h r₁ r₂ d₁ d₂ h₁ h₂ hv
  have b := h r₂ r₁ d₂ d₁ h₂ h₁ hv'
  rw [hcomm d₂ d₁] at b
  exact huniq _ _ _ a b

/-- `c` converts the representation `R₁` of `D` to the representation `R₂` of `D` and keeps
the value: what stands for `d` is mapped to something that stands for `d`. -/
def Converts (ρ₁ : Realization D R₁) (ρ₂ : Realization D R₂) (c : R₁ → R₂) : Prop :=
  ∀ r d, ρ₁.rel r d → ρ₂.rel (c r) d

/-- Between total readings, a value-keeping conversion is an exact conversion of
`experiments/conversions`. -/
theorem converts_ofReading_iff {va : R₁ → D} {vb : R₂ → D} {c : R₁ → R₂} :
    Converts (ofReading va) (ofReading vb) c ↔ Conversions.IsExact va vb c :=
  ⟨fun h x => h x (va x) rfl, fun h r _ hr => (h r).trans hr⟩

/-- A value-keeping conversion carries preservation to the other representation, provided the
operations commute with it: if `impl₁` preserves `op` under `ρ₁`, `c` converts `ρ₁` to `ρ₂`,
and `c (impl₁ r₁ r₂) = impl₂ (c r₁) (c r₂)`, then `impl₂` preserves `op` on converted
arguments. -/
theorem Converts.preserves {ρ₁ : Realization D R₁} {ρ₂ : Realization D R₂} {c : R₁ → R₂}
    {valid : D → D → Prop} {op : D → D → D} {impl₁ : R₁ → R₁ → R₁} {impl₂ : R₂ → R₂ → R₂}
    (hc : Converts ρ₁ ρ₂ c) (h : ρ₁.Preserves₂ valid op impl₁)
    (hcomm : ∀ r₁ r₂, c (impl₁ r₁ r₂) = impl₂ (c r₁) (c r₂))
    {r₁ r₂ : R₁} {d₁ d₂ : D} (h₁ : ρ₁.rel r₁ d₁) (h₂ : ρ₁.rel r₂ d₂) (hv : valid d₁ d₂) :
    ρ₂.rel (impl₂ (c r₁) (c r₂)) (op d₁ d₂) := by
  rw [← hcomm]
  exact hc _ _ (h r₁ r₂ d₁ d₂ h₁ h₂ hv)

end Realization

end RealizationRelations
