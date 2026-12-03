/-!
# Four kinds of conversion

A conversion maps a value of one numeric type to a value of another. Both types have a reading
into a common set of values (`ℕ` or `ℤ`, in a unit fixed per statement: `1` for integers,
`2^-149` for binary32 and for the fixed-point format of `Conversions.Fixed`), and a conversion is
described by how the reading of its result relates to the reading of its input. Four kinds are
kept apart, because each promises something different:

* **exact** (`IsExact`): the result has the value of the input, for every input. Widening integer
  conversions and the conversion of an `i16` to fixed point are exact.
* **rounded** (`IsRounded`): on a stated domain, the result is within a stated error of the
  input's value. The error may be zero on part of the domain (an integer below `2^24` converted
  to binary32), but the kind does not promise it. Integer to binary32, binary32 to integer
  (truncation toward zero) and fixed point to binary32 are rounded.
* **checked** (`IsChecked`): a total conversion `g` restricted to a domain: the result is
  `some (g x)` on the domain and `none` outside it. `g` is exact or rounded, and the domain is
  where `g`'s result is in the target type. What a program does with `none` is not part of the
  conversion; the saturating and wrapping policies of `Conversions.Integer` and
  `Conversions.FloatInt` are two total replacements, and they are not checked conversions.
* **bitcast** (`IsBitcast`): the result has the bits of the input, and the conversion has an
  inverse. It keeps no value: the same 32 bits read as `u32` and as binary32 are different
  numbers (`Conversions.bitcast_not_value`).

The predicates are stated for arbitrary types and readings; the theorems of the other modules
instantiate them. No definition of these notions was found in Lean core (searched
`Init/Data/BitVec`, `Init/Data/Int`, `Init/Data/Nat` for `exact`, `lossless`, `checked`,
`bitcast`, `reinterpret`); mathlib is not used.
-/

namespace Conversions

/-- The four kinds of conversion. -/
inductive Kind where
  | exact
  | rounded
  | checked
  | bitcast
  deriving Repr, DecidableEq

/-- `f` is exact for the readings `va` of its inputs and `vb` of its results: it keeps the value
of every input. -/
def IsExact {α β V : Type} (va : α → V) (vb : β → V) (f : α → β) : Prop :=
  ∀ x, vb (f x) = va x

/-- `f` is rounded within `err` on `dom`: for every input in `dom`, the reading of the result is
within `err x` of the reading of the input. -/
def IsRounded {α β : Type} (dom : α → Prop) (va : α → Int) (vb : β → Int) (err : α → Nat)
    (f : α → β) : Prop :=
  ∀ x, dom x → (vb (f x) - va x).natAbs ≤ err x

/-- `f` is the checked form of the total conversion `g` on `dom`: `some (g x)` on `dom`, `none`
outside it. -/
def IsChecked {α β : Type} (dom : α → Prop) (g : α → β) (f : α → Option β) : Prop :=
  ∀ x, (dom x → f x = some (g x)) ∧ (¬ dom x → f x = none)

/-- `f` is a bitcast for the bit readings `ba` and `bb`: it keeps the bits of every input, and
`g` is its inverse on both sides. -/
def IsBitcast {α β : Type} {n : Nat} (ba : α → BitVec n) (bb : β → BitVec n) (f : α → β)
    (g : β → α) : Prop :=
  (∀ x, bb (f x) = ba x) ∧ (∀ x, g (f x) = x) ∧ ∀ y, f (g y) = y

/-- A checked conversion returns `none` exactly outside its domain. -/
theorem IsChecked.none_iff {α β : Type} {dom : α → Prop} {g : α → β} {f : α → Option β}
    (h : IsChecked dom g f) (x : α) : f x = none ↔ ¬ dom x := by
  constructor
  · intro hn hd
    rw [(h x).1 hd] at hn
    exact Option.noConfusion hn
  · exact (h x).2

/-- An exact conversion is rounded within `0` on every domain. -/
theorem IsExact.isRounded {α β : Type} {va : α → Int} {vb : β → Int} {f : α → β}
    (h : IsExact va vb f) (dom : α → Prop) : IsRounded dom va vb (fun _ => 0) f := by
  intro x _
  rw [h x]
  simp

end Conversions
