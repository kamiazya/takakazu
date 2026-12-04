import Dimensioned.Quantity

/-!
# Expressions with units, and their checker

`Expr` is an expression over named variables: literals with a unit, `+`, `-`, `*`, `/`, and an
explicit conversion `conv a u p q`, "`a` in the unit `u`, which is `a`'s magnitude times
`p / q`". A `Model` is a list of parameters with their units, a list of declarations and a
result with its declared unit.

`Expr.check Γ e` returns the unit of `e` in the context `Γ`, or the reason for rejecting it:

* `+` and `-` need operands of one unit. Operands of different dimensions are rejected
  (`dimMismatch`); operands of one dimension and different scales are rejected too
  (`unitMismatch`): the conversion has to be written;
* `*` and `/` combine units;
* `conv a u p q` needs `a` of the dimension of `u`, and the written factor to be the ratio of
  the scales, `scale(a) * q = scale(u) * p` (`wrongFactor` otherwise);
* the result of a model needs the declared unit.

The checker decides equality of units on the exact rationals, so a unit built as a product
(`µm·µm`) equals the same unit built another way.

`Expr.den I env e` is the quantity that `e` denotes, as its magnitude in the coherent units:
`env` holds the quantities of the variables, a literal `m / 10^e` in the unit `u` denotes
`m / 10^e * I u`, and a conversion denotes what its operand denotes (a conversion changes the
unit, not the quantity). `I` is the size of each unit in the coherent unit, `MUnit.scale`; it is
a parameter so that `Dimensioned.Gauge` can state what changes under another choice of base
units. `Model.den I xs` is the quantity a model denotes on the input magnitudes `xs`, each in
the unit of its parameter.
-/

namespace Dimensioned

/-- An expression with units. -/
inductive Expr where
  /-- A parameter or a declaration. -/
  | var (name : String)
  /-- The decimal `m / 10 ^ e`, in the unit `u`. -/
  | lit (m e : Nat) (u : MUnit)
  | add (a b : Expr)
  | sub (a b : Expr)
  | mul (a b : Expr)
  | div (a b : Expr)
  /-- `a` in the unit `u`: the magnitude of `a` times `p / q`. -/
  | conv (a : Expr) (u : MUnit) (p q : Nat)

/-- Why the checker rejects an expression or a model. -/
inductive TypeError where
  /-- A name that is neither a parameter nor an earlier declaration. -/
  | unbound (name : String)
  /-- Operands of `+` or `-`, a conversion and its target, or a result and its declared
  unit, of different dimensions. -/
  | dimMismatch (found expected : Dim)
  /-- One dimension, different scales: a conversion is missing. -/
  | unitMismatch
  /-- The factor of a conversion is not the ratio of the scales. -/
  | wrongFactor
  /-- A conversion factor with `p = 0` or `q = 0`. -/
  | zeroFactor
  /-- Two parameters of one name. -/
  | duplicateParam
  deriving DecidableEq, Repr

/-- Equality of checker results is decidable (Lean core has no such instance for `Except`). -/
instance {ε α : Type} [DecidableEq ε] [DecidableEq α] : DecidableEq (Except ε α) := fun a b =>
  match a, b with
  | .ok x, .ok y => if h : x = y then isTrue (by rw [h]) else isFalse fun e => h (by cases e; rfl)
  | .error x, .error y =>
    if h : x = y then isTrue (by rw [h]) else isFalse fun e => h (by cases e; rfl)
  | .ok _, .error _ => isFalse fun e => by cases e
  | .error _, .ok _ => isFalse fun e => by cases e

/-- A context: the unit of each name, the innermost first. -/
abbrev Ctx := List (String × MUnit)

/-- `u` if `found` is the unit `expected`. -/
def sameUnit (found expected : MUnit) : Except TypeError MUnit :=
  if found.dim ≠ expected.dim then .error (.dimMismatch found.dim expected.dim)
  else if found.scale ≠ expected.scale then .error .unitMismatch
  else .ok expected

theorem sameUnit_ok {u v w : MUnit} (h : sameUnit u v = .ok w) : u = v ∧ w = v := by
  unfold sameUnit at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i hd hs
      cases h
      exact ⟨MUnit.ext (Decidable.not_not.mp hd) (Decidable.not_not.mp hs), rfl⟩

/-- Equal units are accepted. -/
theorem sameUnit_self (u : MUnit) : sameUnit u u = .ok u := by
  simp [sameUnit]

/-- Units of different dimensions are rejected as a dimension mismatch. -/
theorem sameUnit_dimMismatch {u v : MUnit} (h : u.dim ≠ v.dim) :
    sameUnit u v = .error (.dimMismatch u.dim v.dim) := by
  simp [sameUnit, h]

/-- Units of one dimension and different scales are rejected as a unit mismatch. -/
theorem sameUnit_unitMismatch {u v : MUnit} (hd : u.dim = v.dim) (hs : u.scale ≠ v.scale) :
    sameUnit u v = .error .unitMismatch := by
  simp [sameUnit, hd, hs]

/-- The unit of an expression, or the reason for rejecting it. -/
def Expr.check (Γ : Ctx) : Expr → Except TypeError MUnit
  | .var n => match Γ.lookup n with
    | some u => .ok u
    | none => .error (.unbound n)
  | .lit _ _ u => .ok u
  | .add a b => do sameUnit (← a.check Γ) (← b.check Γ)
  | .sub a b => do sameUnit (← a.check Γ) (← b.check Γ)
  | .mul a b => do pure ((← a.check Γ) * (← b.check Γ))
  | .div a b => do pure ((← a.check Γ) / (← b.check Γ))
  | .conv a u p q => do
    let ua ← a.check Γ
    if ua.dim ≠ u.dim then .error (.dimMismatch ua.dim u.dim)
    else if p = 0 ∨ q = 0 then .error .zeroFactor
    else if ua.scale * Q.ofNat q ≠ u.scale * Q.ofNat p then .error .wrongFactor
    else .ok u

/-- **A sum is accepted exactly when both operands are accepted with one unit**, which is then
the unit of the sum. -/
theorem check_add_iff {Γ : Ctx} {a b : Expr} {u : MUnit} :
    (Expr.add a b).check Γ = .ok u ↔ a.check Γ = .ok u ∧ b.check Γ = .ok u := by
  simp only [Expr.check]
  constructor
  · intro h
    cases ha : a.check Γ with
    | error _ => rw [ha] at h; cases h
    | ok ua =>
      cases hb : b.check Γ with
      | error _ => rw [ha, hb] at h; cases h
      | ok ub =>
        rw [ha, hb] at h
        obtain ⟨rfl, rfl⟩ := sameUnit_ok h
        exact ⟨rfl, rfl⟩
  · rintro ⟨ha, hb⟩
    rw [ha, hb]
    exact sameUnit_self u

/-- The same for a difference. -/
theorem check_sub_iff {Γ : Ctx} {a b : Expr} {u : MUnit} :
    (Expr.sub a b).check Γ = .ok u ↔ a.check Γ = .ok u ∧ b.check Γ = .ok u := by
  simp only [Expr.check]
  constructor
  · intro h
    cases ha : a.check Γ with
    | error _ => rw [ha] at h; cases h
    | ok ua =>
      cases hb : b.check Γ with
      | error _ => rw [ha, hb] at h; cases h
      | ok ub =>
        rw [ha, hb] at h
        obtain ⟨rfl, rfl⟩ := sameUnit_ok h
        exact ⟨rfl, rfl⟩
  · rintro ⟨ha, hb⟩
    rw [ha, hb]
    exact sameUnit_self u

/-- A sum of accepted operands of different dimensions is rejected as a dimension mismatch. -/
theorem check_add_dimMismatch {Γ : Ctx} {a b : Expr} {ua ub : MUnit} (ha : a.check Γ = .ok ua)
    (hb : b.check Γ = .ok ub) (h : ua.dim ≠ ub.dim) :
    (Expr.add a b).check Γ = .error (.dimMismatch ua.dim ub.dim) := by
  simp only [Expr.check, ha, hb]
  exact sameUnit_dimMismatch h

/-- A sum of accepted operands of one dimension and different scales is rejected as a unit
mismatch. -/
theorem check_add_unitMismatch {Γ : Ctx} {a b : Expr} {ua ub : MUnit} (ha : a.check Γ = .ok ua)
    (hb : b.check Γ = .ok ub) (hd : ua.dim = ub.dim) (hs : ua.scale ≠ ub.scale) :
    (Expr.add a b).check Γ = .error .unitMismatch := by
  simp only [Expr.check, ha, hb]
  exact sameUnit_unitMismatch hd hs

/-- What a conversion accepted by the checker satisfies. -/
theorem conv_ok {Γ : Ctx} {a : Expr} {u w : MUnit} {p q : Nat}
    (h : (Expr.conv a u p q).check Γ = .ok w) :
    ∃ ua, a.check Γ = .ok ua ∧ ua.dim = u.dim ∧ p ≠ 0 ∧ q ≠ 0 ∧
      ua.scale * Q.ofNat q = u.scale * Q.ofNat p ∧ w = u := by
  simp only [Expr.check] at h
  cases ha : a.check Γ with
  | error e => rw [ha] at h; cases h
  | ok ua =>
    rw [ha] at h
    simp only [bind, Except.bind] at h
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · rename_i hd hz hf
          cases h
          exact ⟨ua, rfl, Decidable.not_not.mp hd, fun h0 => hz (Or.inl h0),
            fun h0 => hz (Or.inr h0), Decidable.not_not.mp hf, rfl⟩

/-- The converse of `conv_ok`: a conversion of an accepted operand to a unit of its dimension,
by a factor of non-zero naturals that is the ratio of the scales, is accepted with that unit. -/
theorem conv_check {Γ : Ctx} {a : Expr} {ua u : MUnit} {p q : Nat} (ha : a.check Γ = .ok ua)
    (hd : ua.dim = u.dim) (hp : p ≠ 0) (hq : q ≠ 0)
    (hf : ua.scale * Q.ofNat q = u.scale * Q.ofNat p) :
    (Expr.conv a u p q).check Γ = .ok u := by
  simp [Expr.check, ha, bind, Except.bind, hd, hp, hq, hf]

/-- A conversion of an accepted operand by a factor of non-zero naturals that is not the ratio
of the scales is rejected. -/
theorem conv_wrongFactor {Γ : Ctx} {a : Expr} {ua u : MUnit} {p q : Nat}
    (ha : a.check Γ = .ok ua) (hd : ua.dim = u.dim) (hp : p ≠ 0) (hq : q ≠ 0)
    (hf : ua.scale * Q.ofNat q ≠ u.scale * Q.ofNat p) :
    (Expr.conv a u p q).check Γ = .error .wrongFactor := by
  simp [Expr.check, ha, bind, Except.bind, hd, hp, hq, hf]

/-- The quantity an expression denotes, in coherent units; `none` if a variable is unbound. -/
def Expr.den (I : MUnit → Q) (env : List (String × Q)) : Expr → Option Q
  | .var n => env.lookup n
  | .lit m e u => some (Q.ofNat m / Q.ofNat (10 ^ e) * I u)
  | .add a b => do pure ((← a.den I env) + (← b.den I env))
  | .sub a b => do pure ((← a.den I env) - (← b.den I env))
  | .mul a b => do pure ((← a.den I env) * (← b.den I env))
  | .div a b => do pure ((← a.den I env) / (← b.den I env))
  | .conv a _ _ _ => a.den I env

/-- A model: parameters with their units, declarations, and a result with its declared unit. -/
structure Model where
  params : List (String × MUnit)
  /-- Declarations `(name, value)`, in order; each may read the parameters and the earlier
  declarations. -/
  decls : List (String × Expr)
  result : Expr
  resultUnit : MUnit

/-- The context after the declarations. -/
def checkDecls (Γ : Ctx) : List (String × Expr) → Except TypeError Ctx
  | [] => .ok Γ
  | (n, e) :: ds => do checkDecls ((n, ← e.check Γ) :: Γ) ds

/-- The context in which the result is checked: the declarations, innermost first, then the
parameters. -/
def Model.ctx (m : Model) : Except TypeError Ctx :=
  if (m.params.map (·.1)).Nodup then checkDecls m.params m.decls else .error .duplicateParam

/-- The unit of the model's result, which is the declared one, or the reason for rejecting
the model. -/
def Model.check (m : Model) : Except TypeError MUnit := do
  sameUnit (← m.result.check (← m.ctx)) m.resultUnit

/-- The quantities of the parameters: the magnitude `x` of a parameter of unit `u` is the
quantity `x * I u`. -/
def initEnv (I : MUnit → Q) : List (String × MUnit) → List Q → List (String × Q)
  | (n, u) :: ps, x :: xs => (n, x * I u) :: initEnv I ps xs
  | _, _ => []

/-- The quantities after the declarations. -/
def denDecls (I : MUnit → Q) (env : List (String × Q)) :
    List (String × Expr) → Option (List (String × Q))
  | [] => some env
  | (n, e) :: ds => do denDecls I ((n, ← e.den I env) :: env) ds

/-- The quantity a model denotes on the input magnitudes `xs`, in coherent units. -/
def Model.den (m : Model) (I : MUnit → Q) (xs : List Q) : Option Q := do
  m.result.den I (← denDecls I (initEnv I m.params xs) m.decls)

end Dimensioned
