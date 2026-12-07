import Evidentc.Target.Wgsl

/-!
# H1: the relation `Admits`, and the tree's value is admitted

`Admits ops env fenv e v`: the value `v` is admitted for the WGSL `f32` expression `e`
(PREREGISTRATION.md, section 3.2). A node `+` or `*` takes the terms of its chain, flattened
through parentheses and nodes of the same operator (`Terms`), one admitted value per term, and
combines them in any order and any grouping (`Combines`): associativity and commutativity of
`+` and of `*`. Every other node is the operation of `ops` on admitted values of its operands,
with the side conditions of `Evidentc.Wgsl.Expr.evalF32`. Fusion, rewrites through `-` and `/`,
regrouping across `let`, constant folding in `AbstractFloat` and the rounding latitude are not
admitted. `FnAdmits` does the same for a function, each `let` bound once to one admitted value.

H1: the tree's value is admitted (`admits_of_evalF32`, `fnAdmits_of_evalF32`).
-/

namespace WgslReassociation

open Evidentc Evidentc.Wgsl

variable {F : Type}

/-- `Combines f vs v`: `v` is the value of a full binary tree, each inner node `f x y`, over
some permutation of `vs`. -/
inductive Combines (f : F → F → F) : List F → F → Prop
  | single (x : F) : Combines f [x] x
  | node {vs as bs : List F} {x y : F} : vs.Perm (as ++ bs) → as ≠ [] → bs ≠ [] →
      Combines f as x → Combines f bs y → Combines f vs (f x y)

/-- The operators whose chains are reassociated: `+` and `*`. -/
def chainOp : BinOp → Bool
  | .add | .mul => true
  | _ => false

/-- The operation of `ops` for a chain operator. -/
def opOf (ops : Binary32Ops F) : BinOp → F → F → F
  | .mul => ops.mul
  | _ => ops.add

/-- `e` continues a chain of `op`: parentheses, or a node of `op`. -/
def isLink (op : BinOp) : Expr → Bool
  | .paren _ => true
  | .bin o _ _ => o == op
  | _ => false

/-- The nodes with no `f32` operand to choose a value for: their value is `evalF32`'s. -/
def atomic : Expr → Bool
  | .var _ | .lit _ | .f32Lit .. | .f32Of _ | .u32Of _ | .bitcastF32 _ | .exponentField _
  | .select .eq .. => true
  | _ => false

mutual
/-- `v` is admitted for `e`. -/
inductive Admits (ops : Binary32Ops F) (env : Env) (fenv : List (String × F)) : Expr → F → Prop
  | leaf {e v} : atomic e = true → e.evalF32 ops env fenv = some v → Admits ops env fenv e v
  | paren {a v} : Admits ops env fenv a v → Admits ops env fenv (.paren a) v
  | sub {a b x y} : (!a.hasVar && !b.hasVar) = false → Admits ops env fenv a x →
      Admits ops env fenv b y → Admits ops env fenv (.bin .sub a b) (ops.sub x y)
  | div {a b x y} : (!a.hasVar && !b.hasVar) = false → Admits ops env fenv a x →
      Admits ops env fenv b y → Admits ops env fenv (.bin .div a b) (ops.div x y)
  | chain {op a b vs v} : chainOp op = true → (!a.hasVar && !b.hasVar) = false →
      Terms ops env fenv op (.bin op a b) vs → Combines (opOf ops op) vs v →
      Admits ops env fenv (.bin op a b) v
  | neg {a x} : Admits ops env fenv a x → Admits ops env fenv (.neg a) (ops.neg x)
  | sqrt {a x} : a.hasVar = true → Admits ops env fenv a x →
      Admits ops env fenv (.sqrt a) (ops.sqrt x)
  | trunc {a x} : a.hasVar = true → Admits ops env fenv a x →
      Admits ops env fenv (.trunc a) (ops.trunc x)
  | floor {a x} : a.hasVar = true → Admits ops env fenv a x →
      Admits ops env fenv (.floor a) (ops.floor x)
  | select {a b t f x y vt vf} : (a.hasVar || b.hasVar) = true → Admits ops env fenv a x →
      Admits ops env fenv b y → Admits ops env fenv t vt → Admits ops env fenv f vf →
      Admits ops env fenv (.select .lt a b t f) (if ops.lt x y then vt else vf)
/-- `Terms op e vs`: `vs` are admitted values of the terms of `e` under `op`, in order. -/
inductive Terms (ops : Binary32Ops F) (env : Env) (fenv : List (String × F)) :
    BinOp → Expr → List F → Prop
  | paren {op a vs} : Terms ops env fenv op a vs → Terms ops env fenv op (.paren a) vs
  | bin {op a b vs ws} : Terms ops env fenv op a vs → Terms ops env fenv op b ws →
      Terms ops env fenv op (.bin op a b) (vs ++ ws)
  | leaf {op e v} : isLink op e = false → Admits ops env fenv e v → Terms ops env fenv op e [v]
end

/-- The `let` declarations bind, in order, one admitted value each. -/
inductive LetsAdmit (ops : Binary32Ops F) (env : Env) :
    List (String × Expr) → List (String × F) → List (String × F) → Prop
  | nil {fenv} : LetsAdmit ops env [] fenv fenv
  | cons {n e ls fenv fenv' v} : Admits ops env fenv e v →
      LetsAdmit ops env ls ((n, v) :: fenv) fenv' → LetsAdmit ops env ((n, e) :: ls) fenv fenv'

/-- `v` is admitted for `f(args)`: parameters and `u32` statements as `F32FnDef.evalF32`,
then each `let` bound to one admitted value, then an admitted value of the result. -/
def FnAdmits (ops : Binary32Ops F) (f : F32FnDef) (args : List (BitVec 32 ⊕ F)) (v : F) :
    Prop :=
  (f.params.map (·.1)).Nodup ∧ ∃ env fenv env' fenv',
    bindParams f.params args = some (env, fenv) ∧ execStmts env f.body = some env' ∧
    LetsAdmit ops env' f.lets fenv fenv' ∧ Admits ops env' fenv' f.result v

variable {ops : Binary32Ops F} {env : Env} {fenv : List (String × F)}

theorem Combines.ne_nil {f : F → F → F} {vs : List F} {v : F} (h : Combines f vs v) :
    vs ≠ [] := by
  cases h with
  | single => simp
  | node hp ha _ _ _ =>
    intro h; subst h
    have := List.nil_perm.mp hp
    simp_all

/-- An admitted value of `e` is the combination of admitted values of its terms. -/
theorem terms_of_admits {op : BinOp} (hop : chainOp op = true) (e : Expr) :
    ∀ {v}, Admits ops env fenv e v →
      ∃ vs, Terms ops env fenv op e vs ∧ Combines (opOf ops op) vs v := by
  induction e with
  | paren a ih =>
    intro v h
    cases h with
    | paren h => obtain ⟨vs, ht, hc⟩ := ih h; exact ⟨vs, .paren ht, hc⟩
    | leaf ha _ => simp [atomic] at ha
  | bin o a b =>
    intro v h
    by_cases ho : o = op
    · subst ho
      cases h
      all_goals first
        | (simp [atomic] at *; done)
        | (simp [chainOp] at hop; done)
        | exact ⟨_, ‹_›, ‹_›⟩
    · exact ⟨[v], .leaf (by simp [isLink, ho]) h, .single v⟩
  | var | lit | f32Lit | neg | f32Of | sqrt | trunc | floor | u32Of | bitcastF32 | exponentField
  | select =>
    intro v h; exact ⟨[v], .leaf rfl h, .single v⟩

/-- H1: the value of the tree, as `evalF32` computes it, is admitted. -/
theorem admits_of_evalF32 (e : Expr) :
    ∀ {v}, e.evalF32 ops env fenv = some v → Admits ops env fenv e v := by
  induction e with
  | var | lit | f32Lit | f32Of | u32Of | bitcastF32 | exponentField => intro v h; exact .leaf rfl h
  | paren a ih => intro v h; exact .paren (ih h)
  | bin op a b iha ihb =>
    intro v h
    simp only [Expr.evalF32] at h
    split at h
    · cases h
    · rename_i hv
      have hv' : (!a.hasVar && !b.hasVar) = false := by simpa using hv
      cases ha : a.evalF32 ops env fenv <;> cases hb : b.evalF32 ops env fenv <;>
        cases op <;> simp [ha, hb] at h
      all_goals subst h
      all_goals first
        | exact .sub hv' (iha ha) (ihb hb)
        | exact .div hv' (iha ha) (ihb hb)
        | obtain ⟨vs, hta, hca⟩ := terms_of_admits (op := BinOp.add) rfl a (iha ha)
          obtain ⟨ws, htb, hcb⟩ := terms_of_admits (op := BinOp.add) rfl b (ihb hb)
          exact .chain rfl hv' (.bin hta htb)
            (.node (List.Perm.refl _) hca.ne_nil hcb.ne_nil hca hcb)
        | obtain ⟨vs, hta, hca⟩ := terms_of_admits (op := BinOp.mul) rfl a (iha ha)
          obtain ⟨ws, htb, hcb⟩ := terms_of_admits (op := BinOp.mul) rfl b (ihb hb)
          exact .chain rfl hv' (.bin hta htb)
            (.node (List.Perm.refl _) hca.ne_nil hcb.ne_nil hca hcb)
  | neg a ih =>
    intro v h
    simp only [Expr.evalF32] at h
    cases ha : a.evalF32 ops env fenv <;> simp [ha] at h
    subst h
    exact .neg (ih ha)
  | sqrt a ih | trunc a ih | floor a ih =>
    intro v h
    simp only [Expr.evalF32] at h
    split at h
    · rename_i hv
      cases ha : a.evalF32 ops env fenv <;> simp [ha] at h
      subst h
      first
        | exact .sqrt hv (ih ha)
        | exact .trunc hv (ih ha)
        | exact .floor hv (ih ha)
    · cases h
  | select op a b t f iha ihb iht ihf =>
    intro v h
    cases op
    · exact .leaf rfl h
    · simp only [Expr.evalF32] at h
      split at h
      · rename_i hv
        cases ha : a.evalF32 ops env fenv <;> cases hb : b.evalF32 ops env fenv <;>
          cases ht : t.evalF32 ops env fenv <;> cases hf : f.evalF32 ops env fenv <;>
          simp [ha, hb, ht, hf] at h
        subst h
        exact .select hv (iha ha) (ihb hb) (iht ht) (ihf hf)
      · cases h

theorem letsAdmit_of_execLets (env : Env) (ls : List (String × Expr)) :
    ∀ {fenv fenv'}, execLets ops env ls fenv = some fenv' → LetsAdmit ops env ls fenv fenv' := by
  induction ls with
  | nil => intro fenv fenv' h; cases h; exact .nil
  | cons p ls ih =>
    intro fenv fenv' h
    obtain ⟨n, e⟩ := p
    cases he : e.evalF32 ops env fenv <;> simp [execLets, he] at h
    exact .cons (admits_of_evalF32 e he) (ih h)

/-- H1 for functions: the value `F32FnDef.evalF32` returns is admitted. -/
theorem fnAdmits_of_evalF32 (f : F32FnDef) (args : List (BitVec 32 ⊕ F)) {v : F}
    (h : f.evalF32 ops args = some v) : FnAdmits ops f args v := by
  unfold F32FnDef.evalF32 at h
  split at h
  · rename_i hnd
    cases hb : bindParams f.params args with
    | none => simp [hb] at h
    | some p =>
      obtain ⟨env, fenv⟩ := p
      cases hs : execStmts env f.body with
      | none => simp [hb, hs] at h
      | some env' =>
        cases hl : execLets ops env' f.lets fenv with
        | none => simp [hb, hs, hl] at h
        | some fenv' =>
          simp [hb, hs, hl] at h
          exact ⟨hnd, env, fenv, env', fenv', hb, hs,
            letsAdmit_of_execLets env' f.lets hl, admits_of_evalF32 _ h⟩
  · cases h

end WgslReassociation
