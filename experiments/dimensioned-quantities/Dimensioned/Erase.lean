import Dimensioned.Expr
import Evidentc.Ir.RustLower
import Evidentc.Ir.WgslLower
import Evidentc.Ir.F32Rewrite

/-!
# Erasure to the shared IR

`Expr.erase` turns an expression with units into an `f32` expression of the shared IR
(`Evidentc.Ir.FExpr`), which has no units: a variable stays a variable, a literal keeps its
digits and loses its unit, and a conversion `conv a u p q` becomes the arithmetic `a * p / q`
(`a / q` when `p = 1`, `a * p` when `q = 1`). `Model.toIr` is the `f32` program of a model: its
parameters, its declarations and its result, erased. Nothing of the units remains in the
program; the generator writes them to the manifest and to comments from the checker's result.

The erased program computes magnitudes. `Model.erase_sound`: if the checker accepts the model
with the unit `u`, then on every list of input magnitudes the program, evaluated over exact
rational arithmetic (`exactOps`, the IR's binary32 interface instantiated with `Q`), returns
`v / u.scale`, where `v` is the quantity the model denotes: the magnitude of that quantity in
the unit `u`. The statement fails for models the checker rejects for their scales: adding µm to
nm without a conversion computes a number that is the magnitude of the sum neither in µm nor in
nm (`Dimensioned.addUmNm_rejected`, in `Dimensioned.Instance`).

`Model.rust_sound` and `Model.wgsl_sound` carry the statement to the Rust and WGSL functions
that the shared checked lowerings produce after the exact rewrite of the shared library
(`Evidentc.Ir.F32Program.rewrite_toRust?_eval`, `rewrite_toWgsl?_eval`).

These statements are about exact arithmetic. The emitted code computes in binary32; how far its
result is from the exact magnitude is not proven here.
-/

namespace Dimensioned

open Evidentc

/-- Exact rational arithmetic as a binary32 interface: a literal is its decimal value, negation is
that of `Q`, and nothing is rounded. The square root, the truncation, the floor, the conversion to `u32`, the bit cast, the
exponent field and the comparison (`Q` is given no order here) have no rational meaning and are given placeholders;
erased expressions do not contain them (`Expr.erase_arith`). Not a model of `f32`. -/
def exactOps : Binary32Ops Q :=
  { ofDecimal := fun m e => Q.ofNat m / Q.ofNat (10 ^ e)
    mul := (· * ·)
    div := (· / ·)
    add := (· + ·)
    sub := (· - ·)
    neg := (- ·)
    ofU32 := fun n => Q.ofNat n.toNat
    sqrt := fun _ => 0
    trunc := fun _ => 0
    floor := fun _ => 0
    toU32 := fun _ => none
    ofBits := fun _ => none
    exponentField := fun _ => none
    lt := fun _ _ => false }

/-- The erased expression: the arithmetic on magnitudes, without units. -/
def Expr.erase : Expr → Ir.FExpr
  | .var n => .var n
  | .lit m e _ => .lit m e
  | .add a b => .add a.erase b.erase
  | .sub a b => .sub a.erase b.erase
  | .mul a b => .mul a.erase b.erase
  | .div a b => .div a.erase b.erase
  | .conv a _ p q =>
    if p = 1 then .div a.erase (.lit q 0)
    else if q = 1 then .mul a.erase (.lit p 0)
    else .div (.mul a.erase (.lit p 0)) (.lit q 0)

/-- Variables, literals, `+`, `-`, `*` and `/` only. -/
def arith : Ir.FExpr → Bool
  | .var _ | .lit _ _ => true
  | .add a b | .sub a b | .mul a b | .div a b => arith a && arith b
  | _ => false

/-- An erased expression uses only the operations that `exactOps` gives their exact meaning. -/
theorem Expr.erase_arith (e : Expr) : arith e.erase = true := by
  induction e with
  | var _ => rfl
  | lit _ _ _ => rfl
  | add a b iha ihb => simp [Expr.erase, arith, iha, ihb]
  | sub a b iha ihb => simp [Expr.erase, arith, iha, ihb]
  | mul a b iha ihb => simp [Expr.erase, arith, iha, ihb]
  | div a b iha ihb => simp [Expr.erase, arith, iha, ihb]
  | conv a u p q iha =>
    simp only [Expr.erase]
    split
    · simp [arith, iha]
    · split <;> simp [arith, iha]

/-- The `f32` program of a model. -/
def Model.toIr (m : Model) : Ir.F32Program :=
  { params := m.params.map fun p => (p.1, .f32)
    body := []
    decls := m.decls.map fun (d : String × Expr) => (d.1, d.2.erase)
    result := m.result.erase }

/-! ## Evaluation over exact arithmetic -/

section Eval

variable (uenv : Ir.Env) (fenv : List (String × Q))

theorem eval_lit (m e : Nat) :
    (Ir.FExpr.lit m e).evalWith exactOps uenv fenv = some (Q.ofNat m / Q.ofNat (10 ^ e)) := rfl

theorem eval_lit_zero (m : Nat) :
    (Ir.FExpr.lit m 0).evalWith exactOps uenv fenv = some (Q.ofNat m) := by
  rw [eval_lit]
  show some (Q.ofNat m * (1 : Q)⁻¹) = _
  rw [Q.inv_one, Q.mul_one]

variable {uenv fenv} {a b : Ir.FExpr} {x y : Q}

theorem eval_add (ha : a.evalWith exactOps uenv fenv = some x)
    (hb : b.evalWith exactOps uenv fenv = some y) :
    (Ir.FExpr.add a b).evalWith exactOps uenv fenv = some (x + y) := by
  rw [Ir.FExpr.evalWith, ha, hb]; rfl

theorem eval_sub (ha : a.evalWith exactOps uenv fenv = some x)
    (hb : b.evalWith exactOps uenv fenv = some y) :
    (Ir.FExpr.sub a b).evalWith exactOps uenv fenv = some (x - y) := by
  rw [Ir.FExpr.evalWith, ha, hb]; rfl

theorem eval_mul (ha : a.evalWith exactOps uenv fenv = some x)
    (hb : b.evalWith exactOps uenv fenv = some y) :
    (Ir.FExpr.mul a b).evalWith exactOps uenv fenv = some (x * y) := by
  rw [Ir.FExpr.evalWith, ha, hb]; rfl

theorem eval_div (ha : a.evalWith exactOps uenv fenv = some x)
    (hb : b.evalWith exactOps uenv fenv = some y) :
    (Ir.FExpr.div a b).evalWith exactOps uenv fenv = some (x / y) := by
  rw [Ir.FExpr.evalWith, ha, hb]; rfl

end Eval

/-! ## Soundness of the erasure -/

/-- The quantities and the magnitudes agree: each variable of unit `u` holds the magnitude
`x` in the program and the quantity `x * u.scale` in the model. -/
def EraseRel (Γ : Ctx) (env fenv : List (String × Q)) : Prop :=
  ∀ n u, Γ.lookup n = some u →
    ∃ x, fenv.lookup n = some x ∧ env.lookup n = some (x * u.scale)

theorem EraseRel.cons {Γ : Ctx} {env fenv : List (String × Q)} (h : EraseRel Γ env fenv)
    (n : String) (u : MUnit) (x : Q) :
    EraseRel ((n, u) :: Γ) ((n, x * u.scale) :: env) ((n, x) :: fenv) := by
  intro k w hk
  simp only [List.lookup_cons] at hk ⊢
  cases hkn : k == n with
  | true =>
    rw [hkn] at hk
    have hw : u = w := by cases hk; rfl
    subst hw
    exact ⟨x, rfl, rfl⟩
  | false => rw [hkn] at hk; exact h k w hk

/-- **An accepted expression erases to its magnitude**: over exact arithmetic the erased
expression has the value `v / u.scale`, the magnitude in the checker's unit `u` of the
quantity `v` the expression denotes. -/
theorem Expr.erase_sound {Γ : Ctx} {env fenv : List (String × Q)} (hrel : EraseRel Γ env fenv)
    (uenv : Ir.Env) :
    ∀ (e : Expr) (u : MUnit), e.check Γ = .ok u →
      ∃ v, e.den MUnit.scale env = some v ∧
        e.erase.evalWith exactOps uenv fenv = some (v / u.scale) := by
  intro e
  induction e with
  | var n =>
    intro u h
    simp only [Expr.check] at h
    cases hl : Γ.lookup n with
    | none => rw [hl] at h; cases h
    | some w =>
      rw [hl] at h
      have hw : w = u := by cases h; rfl
      subst hw
      obtain ⟨x, hx, hv⟩ := hrel n w hl
      refine ⟨_, hv, ?_⟩
      rw [Q.mul_div_cancel_right x w.scale_ne]
      exact hx
  | lit m e w =>
    intro u h
    have hw : w = u := by cases h; rfl
    subst hw
    refine ⟨_, rfl, ?_⟩
    rw [Q.mul_div_cancel_right _ w.scale_ne]
    rfl
  | add a b iha ihb =>
    intro u h
    simp only [Expr.check] at h
    cases ha : a.check Γ with
    | error _ => rw [ha] at h; cases h
    | ok ua =>
      cases hb : b.check Γ with
      | error _ => rw [ha, hb] at h; cases h
      | ok ub =>
        rw [ha, hb] at h
        obtain ⟨rfl, rfl⟩ := sameUnit_ok h
        obtain ⟨va, hva, hea⟩ := iha _ ha
        obtain ⟨vb, hvb, heb⟩ := ihb _ hb
        refine ⟨va + vb, by rw [Expr.den, hva, hvb]; rfl, ?_⟩
        rw [Expr.erase, eval_add hea heb]
        exact congrArg some (Q.add_mul _ _ _).symm
  | sub a b iha ihb =>
    intro u h
    simp only [Expr.check] at h
    cases ha : a.check Γ with
    | error _ => rw [ha] at h; cases h
    | ok ua =>
      cases hb : b.check Γ with
      | error _ => rw [ha, hb] at h; cases h
      | ok ub =>
        rw [ha, hb] at h
        obtain ⟨rfl, rfl⟩ := sameUnit_ok h
        obtain ⟨va, hva, hea⟩ := iha _ ha
        obtain ⟨vb, hvb, heb⟩ := ihb _ hb
        refine ⟨va - vb, by rw [Expr.den, hva, hvb]; rfl, ?_⟩
        rw [Expr.erase, eval_sub hea heb]
        exact congrArg some (Q.sub_mul _ _ _).symm
  | mul a b iha ihb =>
    intro u h
    simp only [Expr.check] at h
    cases ha : a.check Γ with
    | error _ => rw [ha] at h; cases h
    | ok ua =>
      cases hb : b.check Γ with
      | error _ => rw [ha, hb] at h; cases h
      | ok ub =>
        rw [ha, hb] at h
        have hu : ua * ub = u := by cases h; rfl
        subst hu
        obtain ⟨va, hva, hea⟩ := iha _ ha
        obtain ⟨vb, hvb, heb⟩ := ihb _ hb
        refine ⟨va * vb, by rw [Expr.den, hva, hvb]; rfl, ?_⟩
        rw [Expr.erase, eval_mul hea heb]
        show some (va * ua.scale⁻¹ * (vb * ub.scale⁻¹)) = some (va * vb * (ua.scale * ub.scale)⁻¹)
        rw [Q.mul_inv]
        congr 1
        ac_rfl
  | div a b iha ihb =>
    intro u h
    simp only [Expr.check] at h
    cases ha : a.check Γ with
    | error _ => rw [ha] at h; cases h
    | ok ua =>
      cases hb : b.check Γ with
      | error _ => rw [ha, hb] at h; cases h
      | ok ub =>
        rw [ha, hb] at h
        have hu : ua / ub = u := by cases h; rfl
        subst hu
        obtain ⟨va, hva, hea⟩ := iha _ ha
        obtain ⟨vb, hvb, heb⟩ := ihb _ hb
        refine ⟨va / vb, by rw [Expr.den, hva, hvb]; rfl, ?_⟩
        rw [Expr.erase, eval_div hea heb]
        show some (va * ua.scale⁻¹ * (vb * ub.scale⁻¹)⁻¹) =
          some (va * vb⁻¹ * (ua.scale * ub.scale⁻¹)⁻¹)
        rw [Q.mul_inv, Q.mul_inv, Q.inv_inv]
        congr 1
        ac_rfl
  | conv a w p q iha =>
    intro u h
    obtain ⟨ua, ha, -, hp, hq, hcross, rfl⟩ := conv_ok h
    obtain ⟨va, hva, hea⟩ := iha _ ha
    have hinv := Q.inv_eq_of_cross ua.scale_ne u.scale_ne (Q.ofNat_ne_zero hq) hcross
    refine ⟨va, hva, ?_⟩
    simp only [Expr.erase]
    split
    · rename_i hp1
      subst hp1
      rw [eval_div hea (eval_lit_zero uenv fenv q)]
      show some (va * ua.scale⁻¹ * (Q.ofNat q)⁻¹) = some (va * u.scale⁻¹)
      rw [hinv]
      show _ = some (va * (ua.scale⁻¹ * 1 * (Q.ofNat q)⁻¹))
      rw [Q.mul_one, Q.mul_assoc]
    · split
      · rename_i hq1
        subst hq1
        rw [eval_mul hea (eval_lit_zero uenv fenv p)]
        show some (va * ua.scale⁻¹ * Q.ofNat p) = some (va * u.scale⁻¹)
        rw [hinv]
        show _ = some (va * (ua.scale⁻¹ * Q.ofNat p * (1 : Q)⁻¹))
        rw [Q.inv_one, Q.mul_one, Q.mul_assoc]
      · rw [eval_div (eval_mul hea (eval_lit_zero uenv fenv p)) (eval_lit_zero uenv fenv q)]
        show some (va * ua.scale⁻¹ * Q.ofNat p * (Q.ofNat q)⁻¹) = some (va * u.scale⁻¹)
        rw [hinv]
        congr 1
        ac_rfl

/-- The magnitudes of the parameters, as the program binds them. -/
def fenvOf : List (String × MUnit) → List Q → List (String × Q)
  | (n, _) :: ps, x :: xs => (n, x) :: fenvOf ps xs
  | _, _ => []

theorem bindParams_params :
    ∀ (ps : List (String × MUnit)) (xs : List Q), xs.length = ps.length →
      Ir.bindParams (ps.map fun (p : String × MUnit) => (p.1, Ir.Ty.f32)) (xs.map Sum.inr) =
        some (([] : Ir.Env), fenvOf ps xs) := by
  intro ps
  induction ps with
  | nil => intro xs h; cases xs with
    | nil => rfl
    | cons _ _ => cases h
  | cons p ps ih =>
    intro xs h
    cases xs with
    | nil => cases h
    | cons x xs =>
      have h' : xs.length = ps.length := by simpa using h
      simp only [List.map_cons, Ir.bindParams, ih xs h']
      rfl

theorem initEnv_rel :
    ∀ (ps : List (String × MUnit)) (xs : List Q), xs.length = ps.length →
      EraseRel ps (initEnv MUnit.scale ps xs) (fenvOf ps xs) := by
  intro ps
  induction ps with
  | nil => intro xs _ n u h; cases h
  | cons p ps ih =>
    intro xs h
    cases xs with
    | nil => cases h
    | cons x xs => exact (ih xs (by simpa using h)).cons p.1 p.2 x

theorem execFDecls_erase (uenv : Ir.Env) :
    ∀ (ds : List (String × Expr)) (Γ Γ' : Ctx) (env fenv : List (String × Q)),
      EraseRel Γ env fenv → checkDecls Γ ds = .ok Γ' →
      ∃ env' fenv', denDecls MUnit.scale env ds = some env' ∧
        Ir.execFDecls exactOps uenv (ds.map fun (d : String × Expr) => (d.1, d.2.erase)) fenv = some fenv' ∧
        EraseRel Γ' env' fenv' := by
  intro ds
  induction ds with
  | nil =>
    intro Γ Γ' env fenv hrel h
    cases h
    exact ⟨env, fenv, rfl, rfl, hrel⟩
  | cons d ds ih =>
    intro Γ Γ' env fenv hrel h
    obtain ⟨n, e⟩ := d
    simp only [checkDecls] at h
    cases he : e.check Γ with
    | error _ => rw [he] at h; cases h
    | ok u =>
      rw [he] at h
      obtain ⟨v, hv, hev⟩ := Expr.erase_sound hrel uenv e u he
      have hrel' := hrel.cons n u (v / u.scale)
      rw [Q.div_mul_cancel v u.scale_ne] at hrel'
      obtain ⟨env', fenv', h1, h2, h3⟩ := ih _ _ _ _ hrel' h
      refine ⟨env', fenv', ?_, ?_, h3⟩
      · rw [denDecls, hv]; exact h1
      · rw [List.map_cons, Ir.execFDecls, hev]; exact h2

/-- **An accepted model erases to its magnitude**: if the checker accepts the model with the
unit `u`, then on every list `xs` of input magnitudes (one per parameter, each in the unit of
its parameter) the model denotes a quantity `v`, and its `f32` program, evaluated over exact
rational arithmetic, returns `v / u.scale`, the magnitude of `v` in `u`. -/
theorem Model.erase_sound (m : Model) (u : MUnit) (h : m.check = .ok u) (xs : List Q)
    (hl : xs.length = m.params.length) :
    ∃ v, m.den MUnit.scale xs = some v ∧
      m.toIr.evalWith exactOps (xs.map Sum.inr) = some (v / u.scale) := by
  simp only [Model.check, Model.ctx] at h
  split at h
  · rename_i hn
    cases hc : checkDecls m.params m.decls with
    | error _ => rw [hc] at h; cases h
    | ok Γ =>
      rw [hc] at h
      simp only [bind, Except.bind] at h
      cases hr : m.result.check Γ with
      | error _ => rw [hr] at h; cases h
      | ok ur =>
        rw [hr] at h
        obtain ⟨rfl, rfl⟩ := sameUnit_ok h
        obtain ⟨env', fenv', h1, h2, hrel⟩ :=
          execFDecls_erase [] m.decls _ _ _ _ (initEnv_rel m.params xs hl) hc
        obtain ⟨v, hv, hev⟩ := Expr.erase_sound hrel [] m.result _ hr
        refine ⟨v, by rw [Model.den, h1]; exact hv, ?_⟩
        have hn' : ((m.toIr.params).map (·.1)).Nodup := by
          simpa [Model.toIr, List.map_map, Function.comp_def] using hn
        rw [Ir.F32Program.evalWith, if_pos hn']
        show (do
          let (env, fenv) ← Ir.bindParams (m.params.map fun (p : String × MUnit) => (p.1, Ir.Ty.f32)) (xs.map Sum.inr)
          let env ← Ir.execStmts env []
          let fenv ← Ir.execFDecls exactOps env (m.decls.map fun (d : String × Expr) => (d.1, d.2.erase)) fenv
          m.result.erase.evalWith exactOps env fenv) = _
        rw [bindParams_params m.params xs hl]
        show (do
          let fenv ← Ir.execFDecls exactOps [] (m.decls.map fun (d : String × Expr) => (d.1, d.2.erase))
            (fenvOf m.params xs)
          m.result.erase.evalWith exactOps [] fenv) = _
        rw [h2]
        exact hev
  · cases h

/-- **The erased program returns a `Quantity.mag`**: the statement of `Model.erase_sound` with
the typed quantity. If the checker accepts the model with the unit `u`, there is a quantity `q`
of the dimension of `u` whose magnitude in the coherent unit is what the model denotes, and the
erased program returns the magnitude of `q` in `u`. -/
theorem Model.erase_sound_mag (m : Model) (u : MUnit) (h : m.check = .ok u) (xs : List Q)
    (hl : xs.length = m.params.length) :
    ∃ q : Quantity u.dim, m.den MUnit.scale xs = some q.val ∧
      m.toIr.evalWith exactOps (xs.map Sum.inr) = some (q.mag u rfl) := by
  obtain ⟨v, hv, he⟩ := m.erase_sound u h xs hl
  exact ⟨⟨v⟩, hv, he⟩

/-! ## The target functions -/

/-- The Rust function lowered from the model's program (after the exact rewrite of the shared
library) returns, over exact arithmetic, the magnitude of the model's quantity. -/
theorem Model.rust_sound (m : Model) (name : String) (f : Rust.F32FnDef)
    (hf : m.toIr.rewrite.1.toRust? name = .ok f) (u : MUnit) (h : m.check = .ok u) (xs : List Q)
    (hl : xs.length = m.params.length) :
    ∃ v, m.den MUnit.scale xs = some v ∧
      f.evalF32 exactOps (xs.map Sum.inr) = some (v / u.scale) := by
  obtain ⟨v, hv, he⟩ := m.erase_sound u h xs hl
  exact ⟨v, hv, by rw [Ir.F32Program.rewrite_toRust?_eval exactOps name _ f hf]; exact he⟩

/-- The same for the WGSL function. -/
theorem Model.wgsl_sound (m : Model) (name : String) (f : Wgsl.F32FnDef)
    (hf : m.toIr.rewrite.1.toWgsl? name = .ok f) (u : MUnit) (h : m.check = .ok u) (xs : List Q)
    (hl : xs.length = m.params.length) :
    ∃ v, m.den MUnit.scale xs = some v ∧
      f.evalF32 exactOps (xs.map Sum.inr) = some (v / u.scale) := by
  obtain ⟨v, hv, he⟩ := m.erase_sound u h xs hl
  exact ⟨v, hv, by rw [Ir.F32Program.rewrite_toWgsl?_eval exactOps name _ f hf]; exact he⟩

end Dimensioned
