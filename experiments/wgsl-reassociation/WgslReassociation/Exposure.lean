import WgslReassociation.Admits

/-!
# H2: exposure, and an unexposed expression has one admitted value

`chainLen op e` is the number of terms of `e` under `op` (PREREGISTRATION.md, section 3.1):
parentheses and nodes of `op` are flattened, any other node is one term. `exposed e` holds
when some node `+` or `*` of `e` has a chain of at least 3 terms, searched in every
subexpression; a node with `chainLen ≥ 3` lies in a maximal chain at least as long, so this is
the pre-registered "root of a maximal chain of length at least 3". `fnExposed f` holds when the
result or a `let` initializer of `f` is exposed.

H2: if `ops.add` and `ops.mul` are commutative (`Comm ops`) and `e` is not exposed, the only
admitted value of `e` is the tree's (`admits_iff_evalF32`); the same for functions
(`fnAdmits_iff_evalF32`).
-/

namespace WgslReassociation

open Evidentc Evidentc.Wgsl

variable {F : Type}

/-- The number of terms of `e` under `op`. -/
def chainLen (op : BinOp) : Expr → Nat
  | .paren a => chainLen op a
  | .bin o a b => if o = op then chainLen op a + chainLen op b else 1
  | _ => 1

/-- Some node `+` or `*` of `e` has a chain of at least 3 terms. -/
def exposed : Expr → Bool
  | .paren a => exposed a
  | .bin o a b => (chainOp o && decide (3 ≤ chainLen o (.bin o a b))) || exposed a || exposed b
  | .neg a | .f32Of a | .sqrt a | .trunc a | .floor a | .u32Of a | .bitcastF32 a => exposed a
  | .select _ a b t f => exposed a || exposed b || exposed t || exposed f
  | _ => false

/-- The result or some `let` initializer of `f` is exposed. -/
def fnExposed (f : F32FnDef) : Bool :=
  f.lets.any (fun p => exposed p.2) || exposed f.result

/-- `+` and `*` of `ops` are commutative. -/
structure Comm (ops : Binary32Ops F) : Prop where
  add : ∀ x y, ops.add x y = ops.add y x
  mul : ∀ x y, ops.mul x y = ops.mul y x

theorem chainLen_pos (op : BinOp) (e : Expr) : 1 ≤ chainLen op e := by
  induction e with
  | paren a ih => simpa [chainLen] using ih
  | bin o a b iha ihb => simp only [chainLen]; split <;> omega
  | _ => simp [chainLen]

theorem Combines.singleton {f : F → F → F} {x v : F} (h : Combines f [x] v) : v = x := by
  cases h with
  | single => rfl
  | node hp ha hb _ _ =>
    have := hp.length_eq
    have := List.length_pos_iff.mpr ha; have := List.length_pos_iff.mpr hb
    simp at *; omega

theorem Combines.pair {f : F → F → F} (hf : ∀ x y, f x y = f y x) {x y v : F}
    (h : Combines f [x, y] v) : v = f x y := by
  cases h with
  | node hp ha hb hca hcb =>
    rename_i as bs p q
    match as, bs, ha, hb, hp with
    | [a1], [b1], _, _, hp =>
      rw [hca.singleton, hcb.singleton]
      have hm : a1 ∈ [x, y] := hp.mem_iff.mpr (by simp)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl
      · have := List.singleton_perm.mp ((List.perm_cons _).mp hp)
        simp_all
      · have := List.singleton_perm.mp
          ((List.perm_cons _).mp ((List.Perm.swap x a1 []).trans hp))
        simp_all [hf]
    | [], _, ha, _, _ => exact absurd rfl ha
    | _, [], _, hb, _ => exact absurd rfl hb
    | _ :: _ :: _, _ :: _, _, _, hp => have := hp.length_eq; (simp at this) <;> omega
    | _ :: _, _ :: _ :: _, _, _, hp => have := hp.length_eq; (simp at this) <;> omega

variable {ops : Binary32Ops F} {env : Env} {fenv : List (String × F)}

/-- Terms of a one-term chain: one admitted value of the expression itself. -/
theorem terms_one {op : BinOp} (e : Expr) : ∀ {vs}, Terms ops env fenv op e vs →
    chainLen op e = 1 → ∃ x, vs = [x] ∧ Admits ops env fenv e x := by
  induction e with
  | paren a ih =>
    intro vs h hl
    cases h with
    | paren h => obtain ⟨x, rfl, hx⟩ := ih h (by simpa [chainLen] using hl); exact ⟨x, rfl, .paren hx⟩
    | leaf hl' _ => simp [isLink] at hl'
  | bin o a b =>
    intro vs h hl
    cases h with
    | bin _ _ =>
      have := chainLen_pos op a; have := chainLen_pos op b
      simp [chainLen] at hl; omega
    | leaf _ hx => exact ⟨_, rfl, hx⟩
  | _ => intro vs h _; cases h; exact ⟨_, rfl, ‹_›⟩

theorem opOf_comm (hc : Comm ops) (op : BinOp) : ∀ x y, opOf ops op x y = opOf ops op y x := by
  cases op <;> simp [opOf, hc.add, hc.mul]

/-- An admitted value of an unexposed expression is the tree's value. -/
theorem evalF32_of_admits (hc : Comm ops) (e : Expr) (hx : exposed e = false) :
    ∀ {v}, Admits ops env fenv e v → e.evalF32 ops env fenv = some v := by
  induction e with
  | paren a ih =>
    intro v h
    cases h with
    | paren h => simpa [Expr.evalF32] using ih (by simpa [exposed] using hx) h
    | leaf ha _ => simp [atomic] at ha
  | bin o a b iha ihb =>
    intro v h
    simp only [exposed, Bool.or_eq_false_iff] at hx
    obtain ⟨⟨hroot, hxa⟩, hxb⟩ := hx
    cases h with
    | leaf ha _ => simp [atomic] at ha
    | sub hv h1 h2 => simp [Expr.evalF32, hv, iha hxa h1, ihb hxb h2]
    | div hv h1 h2 => simp [Expr.evalF32, hv, iha hxa h1, ihb hxb h2]
    | chain hop hv ht hcmb =>
      cases ht with
      | leaf hl _ => simp [isLink] at hl
      | bin hta htb =>
        have := chainLen_pos o a; have := chainLen_pos o b
        simp [hop, chainLen] at hroot
        obtain ⟨x, rfl, hax⟩ := terms_one a hta (by omega)
        obtain ⟨y, rfl, hby⟩ := terms_one b htb (by omega)
        rw [Combines.pair (opOf_comm hc o) hcmb]
        have ea := iha hxa hax; have eb := ihb hxb hby
        cases o <;> simp_all [chainOp, Expr.evalF32, opOf]
    | _ => simp_all [atomic]
  | neg a ih =>
    intro v h
    cases h with
    | leaf ha _ => simp [atomic] at ha
    | neg ha => simp [Expr.evalF32, ih (by simpa [exposed] using hx) ha]
  | sqrt a ih | trunc a ih | floor a ih =>
    intro v h
    cases h with
    | leaf ha _ => simp [atomic] at ha
    | _ =>
      rename_i ha
      have := ih (by simpa [exposed] using hx) ha
      simp_all [Expr.evalF32, exposed]
  | select op a b t f iha ihb iht ihf =>
    intro v h
    simp only [exposed, Bool.or_eq_false_iff] at hx
    cases h with
    | leaf _ hv => exact hv
    | select hv h1 h2 h3 h4 =>
      simp [Expr.evalF32, hv, iha hx.1.1.1 h1, ihb hx.1.1.2 h2, iht hx.1.2 h3, ihf hx.2 h4]
  | _ => intro v h; cases h; assumption

/-- H2: an unexposed expression admits exactly the tree's value. -/
theorem admits_iff_evalF32 (hc : Comm ops) (e : Expr) (hx : exposed e = false) {v : F} :
    Admits ops env fenv e v ↔ e.evalF32 ops env fenv = some v :=
  ⟨evalF32_of_admits hc e hx, admits_of_evalF32 e⟩

theorem execLets_of_letsAdmit (hc : Comm ops) {ls : List (String × Expr)}
    {fenv fenv' : List (String × F)} (h : LetsAdmit ops env ls fenv fenv')
    (hx : ∀ p ∈ ls, exposed p.2 = false) : execLets ops env ls fenv = some fenv' := by
  induction h with
  | nil => rfl
  | cons he _ ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at hx
    simp [execLets, evalF32_of_admits hc _ hx.1 he, ih hx.2]

/-- H2 for functions: an unexposed function admits exactly the value `evalF32` returns. -/
theorem fnAdmits_iff_evalF32 (hc : Comm ops) (f : F32FnDef) (hx : fnExposed f = false)
    (args : List (BitVec 32 ⊕ F)) {v : F} :
    FnAdmits ops f args v ↔ f.evalF32 ops args = some v := by
  refine ⟨fun ⟨hnd, env, fenv, env', fenv', hb, hs, hl, hr⟩ => ?_, fnAdmits_of_evalF32 f args⟩
  simp only [fnExposed, Bool.or_eq_false_iff, List.any_eq_false] at hx
  have hl' := execLets_of_letsAdmit hc hl (fun p hp => by simpa using hx.1 p hp)
  simp [F32FnDef.evalF32, hnd, hb, hs, hl', evalF32_of_admits hc _ hx.2 hr]

end WgslReassociation
