import Evidentc.Ir.Indexed

/-!
# Declarations that no later statement assigns, as immutable bindings

The IR declares every variable mutably (`Stmt.decl`). The lowerings print a declaration as
an immutable binding (`let x = e;` in Rust and in WGSL) when no later statement of its block
assigns it (`assigned`, `iAssigned`), and as `let mut x = e;` and `var x = e;` otherwise, so
that rustc's `unused_mut` lint, which `-D warnings` makes an error, has nothing to report.
This module gives that choice a semantics on the IR and proves that it changes no value.

* `execLet` runs statements as `execStmts` does, except that a declaration of `n` followed in
  its block by statements `ss` binds `n` mutably exactly when `assigned n ss`. A loop runs as
  in `Stmt.exec`: within the body the lowerings make the same choice, and the bindings of
  the body are dropped after each iteration, so the loop leaves the same environment either
  way (`execLet_dropScope`).
* `execLet_rel`: from any environment, `execLet` and `execStmts` both have no value, or both
  have one, and the two environments bind the same names to the same values, in the same
  order (`Env.vals`); only the mutability of some bindings differs. So every expression has
  the same value after both (`Expr.eval_vals`).

The proof runs the statements on two environments with the same names and values whose
innermost bindings differ in mutability only for names that the statements do not assign
(`Stmt.exec_vals`, `execStmts_vals`): an assignment to such a name would find a mutable
binding in one and an immutable one in the other. `IStmt` has the same: `execILet`,
`execILet_rel`, `execILet_dropScope`.

The theorems are about runs: an assignment that never runs (in a loop of count 0) cannot
make a run fail. That the printed code compiles, where rustc rejects an assignment to an
immutable binding whether it runs or not (E0384), follows from `assigned` being a syntactic
check that counts every assignment in a loop body regardless of the count; the theorems do
not state it.

This module depends on Lean core only.
-/

namespace Evidentc.Ir

/-- The names and values of the bindings, innermost first, without their mutability. -/
def Env.vals (env : Env) : List (String × BitVec 32) := env.map fun b => (b.1, b.2.2)

/-- Whether the innermost binding of `n` is mutable; `none` if `n` is not bound. -/
def Env.flag (env : Env) (n : String) : Option Bool := (env.lookup n).map (·.1)

theorem Env.vals_cons (m : String) (mu : Bool) (v : BitVec 32) (env : Env) :
    Env.vals ((m, mu, v) :: env) = (m, v) :: env.vals := rfl

theorem Env.length_vals (env : Env) : env.vals.length = env.length := List.length_map ..

/-- Environments with the same names and values give every name the same value. -/
theorem Env.lookup_vals : ∀ {r e : Env}, r.vals = e.vals → ∀ n : String,
    (r.lookup n).map (·.2) = (e.lookup n).map (·.2)
  | [], [], _, _ => rfl
  | (m, mu, v) :: r, (m', mu', v') :: e, h, n => by
    rw [Env.vals_cons, Env.vals_cons, List.cons.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, rfl⟩, h⟩ := h
    by_cases hm : m = n
    · simp [Env.lookup, hm]
    · simp only [Env.lookup, hm, if_false]
      exact Env.lookup_vals h n
  | [], _ :: _, h, _ | _ :: _, [], h, _ => by simp [Env.vals] at h

theorem Env.vals_set : ∀ {r e : Env}, r.vals = e.vals → ∀ (n : String) (w : BitVec 32),
    (r.set n w).vals = (e.set n w).vals
  | [], [], _, _, _ => rfl
  | (m, mu, v) :: r, (m', mu', v') :: e, h, n, w => by
    rw [Env.vals_cons, Env.vals_cons, List.cons.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, rfl⟩, h⟩ := h
    by_cases hm : m = n
    · simp only [Env.set, hm, if_true, Env.vals_cons]
      rw [h]
    · simp only [Env.set, hm, if_false, Env.vals_cons, Env.vals_set h n w]
  | [], _ :: _, h, _, _ | _ :: _, [], h, _, _ => by simp [Env.vals] at h

/-- An expression has the same value on environments with the same names and values. -/
theorem Expr.eval_vals {r e : Env} (h : r.vals = e.vals) : ∀ x : Expr, x.eval r = x.eval e
  | .var n => Env.lookup_vals h n
  | .lit _ => rfl
  | .xor a b | .and a b | .or a b | .add a b | .sub a b | .mul a b | .rem a b | .div a b | .shlBy a b | .shrBy a b => by
    simp only [Expr.eval, a.eval_vals h, b.eval_vals h]
  | .not a | .shl a _ | .shr a _ | .rotl a _ => by simp only [Expr.eval, a.eval_vals h]
  | .select _ a b t f => by
    simp only [Expr.eval, a.eval_vals h, b.eval_vals h, t.eval_vals h, f.eval_vals h]

theorem Env.vals_dropScope {a b r e : Env} (h : r.vals = e.vals) (hl : a.length = b.length) :
    Env.vals (dropScope a r) = Env.vals (dropScope b e) := by
  have hre : r.length = e.length := by rw [← Env.length_vals r, ← Env.length_vals e, h]
  simp only [dropScope, Env.vals, List.map_drop]
  rw [hre, hl]
  exact congrArg _ h

/-- Environments like the same one have the same mutability for every name. -/
theorem Env.Same.flag : ∀ {a b : Env}, Env.Same a b → ∀ n : String, a.flag n = b.flag n
  | [], [], _, _ => rfl
  | (m, mu, v) :: a, (m', mu', v') :: b, ⟨h1, h2, _, h4⟩, n => by
    subst h1 h2
    by_cases hm : m = n
    · simp [Env.flag, Env.lookup, hm]
    · have := Env.Same.flag h4 n
      simp only [Env.flag, Env.lookup, hm, if_false] at this ⊢
      exact this
  | [], (_, _, _) :: _, h, _ | (_, _, _) :: _, [], h, _ => absurd h id

/-- Two environments like the same one, with the same names and values, are equal. -/
theorem Env.eq_of_vals : ∀ {a b c : Env}, a.vals = b.vals → Env.Same a c → Env.Same b c → a = b
  | [], [], _, _, _, _ => rfl
  | (m, mu, v) :: a, (m', mu', v') :: b, (_, _, _) :: c, h, ⟨_, ha, _, ha'⟩, ⟨_, hb, _, hb'⟩ => by
    rw [Env.vals_cons, Env.vals_cons, List.cons.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, rfl⟩, h⟩ := h
    rw [ha, hb, Env.eq_of_vals h ha' hb']
  | [], _ :: _, _, h, _, _ | _ :: _, [], _, h, _, _ => by simp [Env.vals] at h
  | _ :: _, _ :: _, [], _, h, _ => absurd h id

theorem Env.flag_cons (m : String) (mu : Bool) (v : BitVec 32) (env : Env) (n : String) :
    Env.flag ((m, mu, v) :: env) n = if m = n then some mu else env.flag n := by
  by_cases hm : m = n <;> simp [Env.flag, Env.lookup, hm]

/-- Two options of pairs with the same first and the same second components are equal. -/
theorem option_eq_of_map {α β : Type} :
    ∀ {a b : Option (α × β)}, a.map (·.1) = b.map (·.1) → a.map (·.2) = b.map (·.2) → a = b
  | none, none, _, _ => rfl
  | some (x, y), some (x', y'), h1, h2 => by
    simp only [Option.map_some, Option.some.injEq] at h1 h2
    rw [h1, h2]
  | none, some _, h, _ | some _, none, h, _ => by simp at h

/-! ### `Option.Rel` (Lean core), used as "both `none`, or both `some` and related" -/

theorem rel_bind {α β γ δ : Type} {R : α → β → Prop} {S : γ → δ → Prop} {f : α → Option γ}
    {g : β → Option δ} : ∀ {x : Option α} {y : Option β}, Option.Rel R x y →
      (∀ a b, R a b → Option.Rel S (f a) (g b)) → Option.Rel S (x.bind f) (y.bind g)
  | _, _, .none, _ => .none
  | _, _, .some hab, h => h _ _ hab

theorem rel_map {α β γ δ : Type} {R : α → β → Prop} {S : γ → δ → Prop} {f : α → γ}
    {g : β → δ} : ∀ {x : Option α} {y : Option β}, Option.Rel R x y →
      (∀ a b, R a b → S (f a) (g b)) → Option.Rel S (x.map f) (y.map g)
  | _, _, .none, _ => .none
  | _, _, .some hab, h => .some (h _ _ hab)

theorem rel_mono {α β : Type} {R S : α → β → Prop} (h : ∀ a b, R a b → S a b) :
    ∀ {x : Option α} {y : Option β}, Option.Rel R x y → Option.Rel S x y
  | _, _, .none => .none
  | _, _, .some hab => .some (h _ _ hab)

/-- A relation of two options, with what is known about each value. -/
theorem rel_with {α β : Type} {R : α → β → Prop} {P : α → Prop} {Q : β → Prop} :
    ∀ {x : Option α} {y : Option β}, Option.Rel R x y → (∀ a, x = some a → P a) →
      (∀ b, y = some b → Q b) → Option.Rel (fun a b => R a b ∧ P a ∧ Q b) x y
  | _, _, .none, _, _ => .none
  | _, _, .some hab, hp, hq => .some ⟨hab, hp _ rfl, hq _ rfl⟩

theorem rel_bind_eq {α β γ : Type} {R : α → β → Prop} {f : α → Option γ} {g : β → Option γ} :
    ∀ {x : Option α} {y : Option β}, Option.Rel R x y → (∀ a b, R a b → f a = g b) →
      x.bind f = y.bind g
  | _, _, .none, _ => rfl
  | _, _, .some hab, h => h _ _ hab

theorem rel_map_eq {α β γ : Type} {R : α → β → Prop} {f : α → γ} {g : β → γ} :
    ∀ {x : Option α} {y : Option β}, Option.Rel R x y → (∀ a b, R a b → f a = g b) →
      x.map f = y.map g
  | _, _, .none, _ => rfl
  | _, _, .some hab, h => congrArg some (h _ _ hab)

/-- Two loops whose steps keep a relation keep it. -/
theorem forRange_rel {α β : Type} (R : α → β → Prop) (f : Nat → α → Option α)
    (g : Nat → β → Option β) (h : ∀ k a b, R a b → Option.Rel R (f k a) (g k b)) :
    ∀ (n : Nat) (a : α) (b : β), R a b → Option.Rel R (forRange f n a) (forRange g n b)
  | 0, _, _, hab => .some hab
  | n + 1, a, b, hab => by
    rw [forRange_succ, forRange_succ]
    exact rel_bind (forRange_rel R f g h n a b hab) (h n)

/-! ## Statements -/

/-- An assignment keeps the names and mutability of an environment. -/
theorem Stmt.exec_assign_same (n : String) (x : Expr) (env r : Env)
    (h : (Stmt.assign n x).exec env = some r) : Env.Same r env := by
  obtain ⟨d, r', rfl, hs⟩ := Stmt.exec_ext (.assign n x) env r h
  simp only [Stmt.exec, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨mu, old⟩, hl, h⟩ := h
  cases mu with
  | false => simp at h
  | true =>
    simp only [if_true, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨w, -, h⟩ := h
    rw [← h]
    exact Env.Same.set env n w old hl

/-- A loop keeps the names and mutability of an environment: what its body declares is
dropped. -/
theorem Stmt.exec_loop_same (i : String) (c : Nat) (body : List Stmt) (env r : Env)
    (h : (Stmt.loop i c body).exec env = some r) : Env.Same r env := by
  rw [Stmt.exec_loop] at h
  refine forRange_ext _ (fun b a => Env.Same b a) Env.Same.refl
    (by intro _ _ _ h1 h2; exact Env.Same.trans h1 h2) ?_ c env r h
  intro k a b hab
  simp only [loopIter, Option.map_eq_some_iff] at hab
  obtain ⟨r', hr', rfl⟩ := hab
  exact Env.Ext.dropScope (execStmts_ext body _ r' hr')

/-- The second condition of `Stmt.exec_vals` and `execStmts_vals`, for the statements after
a statement that does not declare a name: such a statement keeps the mutability of every
name (`Env.Same`). -/
theorem flags_after {r e r' e' : Env} {P Q : String → Bool} (hr : Env.Same r' r) (he : Env.Same e' e)
    (hs : ∀ n, r.flag n ≠ e.flag n → (P n || Q n) = false) :
    ∀ n, r'.flag n ≠ e'.flag n → Q n = false := by
  intro n hn
  rw [Env.Same.flag hr, Env.Same.flag he] at hn
  have := hs n hn
  simp only [Bool.or_eq_false_iff] at this
  exact this.2

/-- The same condition after a declaration of `m`, bound with the same mutability in both
environments or, when `Q m = false`, mutably in one only. -/
theorem flags_after_decl {r e : Env} {m : String} {mu mu' : Bool} {v : BitVec 32}
    {Q : String → Bool} (hm : mu ≠ mu' → Q m = false)
    (hs : ∀ n, r.flag n ≠ e.flag n → (m != n && Q n) = false) :
    ∀ n, Env.flag ((m, mu, v) :: r) n ≠ Env.flag ((m, mu', v) :: e) n → Q n = false := by
  intro n hn
  rw [Env.flag_cons, Env.flag_cons] at hn
  by_cases hmn : m = n
  · subst hmn
    simp only [if_true, ne_eq, Option.some.injEq] at hn
    exact hm hn
  · simp only [hmn, if_false] at hn
    have := hs n hn
    simp only [Bool.and_eq_false_iff, bne_eq_false_iff_eq] at this
    exact this.resolve_left hmn

mutual
/-- A statement run on two environments with the same names and values, whose innermost
bindings differ in mutability only for names that it does not assign, has a value on both or
on neither, and leaves environments with the same names and values. -/
theorem Stmt.exec_vals : ∀ (s : Stmt) (r e : Env), r.vals = e.vals →
    (∀ n, r.flag n ≠ e.flag n → s.assigns n = false) →
    Option.Rel (fun r' e' => Env.vals r' = Env.vals e') (s.exec r) (s.exec e)
  | .decl n x, r, e, h, _ => by
    simp only [Stmt.exec, x.eval_vals h]
    cases Expr.eval e x with
    | none => exact .none
    | some v => exact .some (by rw [Env.vals_cons, Env.vals_cons, h])
  | .assign n x, r, e, h, hs => by
    have hf : r.flag n = e.flag n := by
      by_cases hne : r.flag n = e.flag n
      · exact hne
      · have := hs n hne
        simp [Stmt.assigns] at this
    have hl : r.lookup n = e.lookup n := option_eq_of_map hf (Env.lookup_vals h n)
    simp only [Stmt.exec, hl, x.eval_vals h]
    cases e.lookup n with
    | none => exact .none
    | some p =>
      obtain ⟨mu, _⟩ := p
      cases mu with
      | false => exact .none
      | true =>
        cases Expr.eval e x with
        | none => exact .none
        | some w => exact .some (Env.vals_set h n w)
  | .loop i c body, r, e, h, hs => by
    rw [Stmt.exec_loop, Stmt.exec_loop]
    refine rel_mono (fun _ _ h' => h'.1) (forRange_rel
      (fun a b => Env.vals a = Env.vals b ∧ Env.Same a r ∧ Env.Same b e) _ _ ?_ c r e
      ⟨h, Env.Same.refl r, Env.Same.refl e⟩)
    intro k a b ⟨hab, har, hbe⟩
    have hl : a.length = b.length := by rw [← Env.length_vals a, ← Env.length_vals b, hab]
    have hbody := execStmts_vals body ((i, false, BitVec.ofNat 32 k) :: a)
      ((i, false, BitVec.ofNat 32 k) :: b) (by rw [Env.vals_cons, Env.vals_cons, hab]) (by
        intro n hn
        rw [Env.flag_cons, Env.flag_cons] at hn
        by_cases hin : i = n
        · simp [hin] at hn
        · simp only [hin, if_false] at hn
          have := hs n (by rw [← Env.Same.flag har n, ← Env.Same.flag hbe n]; exact hn)
          simp only [Stmt.assigns, Bool.and_eq_false_iff, bne_eq_false_iff_eq] at this
          exact this.resolve_left hin)
    simp only [loopIter]
    refine rel_map (rel_with hbody (fun x hx => execStmts_ext body _ x hx)
      (fun y hy => execStmts_ext body _ y hy)) ?_
    intro x y ⟨hxy, hx, hy⟩
    exact ⟨Env.vals_dropScope hxy hl, Env.Same.trans (Env.Ext.dropScope hx) har,
      Env.Same.trans (Env.Ext.dropScope hy) hbe⟩

/-- Statements run on two environments with the same names and values, whose innermost
bindings differ in mutability only for names that the statements do not assign, have a value
on both or on neither, and leave environments with the same names and values. -/
theorem execStmts_vals : ∀ (ss : List Stmt) (r e : Env), r.vals = e.vals →
    (∀ n, r.flag n ≠ e.flag n → assigned n ss = false) →
    Option.Rel (fun r' e' => Env.vals r' = Env.vals e') (execStmts r ss) (execStmts e ss)
  | [], _, _, h, _ => .some h
  | .decl m x :: ss, r, e, h, hs => by
    simp only [execStmts, Stmt.exec, x.eval_vals h, Option.bind_eq_bind]
    cases Expr.eval e x with
    | none => exact .none
    | some v =>
      exact execStmts_vals ss _ _ (by rw [Env.vals_cons, Env.vals_cons, h])
        (flags_after_decl (fun h => absurd rfl h) hs)
  | .assign m x :: ss, r, e, h, hs => by
    simp only [execStmts, Option.bind_eq_bind]
    refine rel_bind (rel_with (Stmt.exec_vals (.assign m x) r e h (fun n hn => by
        have := hs n hn
        simp only [assigned, Bool.or_eq_false_iff] at this
        exact this.1))
      (fun r' hr => Stmt.exec_assign_same m x r r' hr)
      (fun e' he => Stmt.exec_assign_same m x e e' he)) ?_
    intro r' e' ⟨h', hr, he⟩
    exact execStmts_vals ss r' e' h' (flags_after hr he hs)
  | .loop i c body :: ss, r, e, h, hs => by
    simp only [execStmts, Option.bind_eq_bind]
    refine rel_bind (rel_with (Stmt.exec_vals (.loop i c body) r e h (fun n hn => by
        have := hs n hn
        simp only [assigned, Bool.or_eq_false_iff] at this
        exact this.1))
      (fun r' hr => Stmt.exec_loop_same i c body r r' hr)
      (fun e' he => Stmt.exec_loop_same i c body e e' he)) ?_
    intro r' e' ⟨h', hr, he⟩
    exact execStmts_vals ss r' e' h' (flags_after hr he hs)
end

/-- `execStmts`, where a declaration of `n` that no later statement of its block assigns
(`assigned n ss`, `ss` the statements after it) binds `n` immutably: the meaning of the
statements as the lowerings print them (`let` for such a declaration, `let mut` and `var` for
the others). A loop runs as `Stmt.exec` runs it (`execLet_dropScope`). -/
def execLet (env : Env) : List Stmt → Option Env
  | [] => some env
  | .decl n e :: ss => do execLet ((n, assigned n ss, ← e.eval env) :: env) ss
  | .assign n e :: ss => do execLet (← (Stmt.assign n e).exec env) ss
  | .loop i c body :: ss => do execLet (← (Stmt.loop i c body).exec env) ss

/-- `execLet` keeps the outer bindings. -/
theorem execLet_ext : ∀ (ss : List Stmt) (env r : Env), execLet env ss = some r → Env.Ext r env
  | [], env, r, h => by
    simp only [execLet, Option.some.injEq] at h
    exact h ▸ Env.Ext.refl env
  | .decl n x :: ss, env, r, h => by
    simp only [execLet, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨v, -, h⟩ := h
    exact Env.Ext.trans (execLet_ext ss _ r h) (Env.Ext.cons _ (Env.Ext.refl env))
  | .assign n x :: ss, env, r, h | .loop n _ x :: ss, env, r, h => by
    simp only [execLet, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨env', h1, h2⟩ := h
    exact Env.Ext.trans (execLet_ext ss env' r h2) (Stmt.exec_ext _ env env' h1)

/-- `execLet` from `r` and `execStmts` from `e`, environments with the same names and
values whose innermost bindings differ in mutability only for names that the statements do
not assign, both have no value or both have one, with the same names and values. -/
theorem execLet_vals : ∀ (ss : List Stmt) (r e : Env), r.vals = e.vals →
    (∀ n, r.flag n ≠ e.flag n → assigned n ss = false) →
    Option.Rel (fun r' e' => Env.vals r' = Env.vals e') (execLet r ss) (execStmts e ss)
  | [], _, _, h, _ => .some h
  | .decl m x :: ss, r, e, h, hs => by
    simp only [execLet, execStmts, Stmt.exec, x.eval_vals h, Option.bind_eq_bind]
    cases Expr.eval e x with
    | none => exact .none
    | some v =>
      refine execLet_vals ss _ _ (by rw [Env.vals_cons, Env.vals_cons, h])
        (flags_after_decl (fun hne => ?_) hs)
      cases ha : assigned m ss with
      | false => rfl
      | true => simp [ha] at hne
  | .assign m x :: ss, r, e, h, hs => by
    simp only [execLet, execStmts, Option.bind_eq_bind]
    refine rel_bind (rel_with (Stmt.exec_vals (.assign m x) r e h (fun n hn => by
        have := hs n hn
        simp only [assigned, Bool.or_eq_false_iff] at this
        exact this.1))
      (fun r' hr => Stmt.exec_assign_same m x r r' hr)
      (fun e' he => Stmt.exec_assign_same m x e e' he)) ?_
    intro r' e' ⟨h', hr, he⟩
    exact execLet_vals ss r' e' h' (flags_after hr he hs)
  | .loop i c body :: ss, r, e, h, hs => by
    simp only [execLet, execStmts, Option.bind_eq_bind]
    refine rel_bind (rel_with (Stmt.exec_vals (.loop i c body) r e h (fun n hn => by
        have := hs n hn
        simp only [assigned, Bool.or_eq_false_iff] at this
        exact this.1))
      (fun r' hr => Stmt.exec_loop_same i c body r r' hr)
      (fun e' he => Stmt.exec_loop_same i c body e e' he)) ?_
    intro r' e' ⟨h', hr, he⟩
    exact execLet_vals ss r' e' h' (flags_after hr he hs)

/-- From any environment, `execLet` and `execStmts` both have no value or both have one,
with the same names and values. -/
theorem execLet_rel (env : Env) (ss : List Stmt) :
    Option.Rel (fun r' e' => Env.vals r' = Env.vals e') (execLet env ss) (execStmts env ss) :=
  execLet_vals ss env env rfl (fun _ h => absurd rfl h)

/-- After a block, `execLet` and `execStmts` leave the same outer environment: the bindings
whose mutability differs are the block's own, which are dropped. -/
theorem execLet_dropScope (env : Env) (b : String × Bool × BitVec 32) (body : List Stmt) :
    (execLet (b :: env) body).map (dropScope env) = (execStmts (b :: env) body).map (dropScope env) :=
  rel_map_eq (rel_with (execLet_rel (b :: env) body) (fun x hx => execLet_ext body _ x hx)
    (fun y hy => execStmts_ext body _ y hy)) fun _ _ ⟨hxy, hx, hy⟩ =>
      Env.eq_of_vals (Env.vals_dropScope hxy rfl) (Env.Ext.dropScope hx) (Env.Ext.dropScope hy)

/-- After `execLet` and `execStmts` from the same environment, an expression has the same
value. -/
theorem execLet_bind_eval (env : Env) (ss : List Stmt) (x : Expr) :
    (execLet env ss).bind x.eval = (execStmts env ss).bind x.eval :=
  rel_bind_eq (execLet_rel env ss) fun _ _ h => x.eval_vals h

/-- After `execLet` and `execStmts` from the same environment, a list of expressions has the
same values. -/
theorem execLet_bind_mapM (env : Env) (ss : List Stmt) (xs : List Expr) :
    (execLet env ss).bind (fun r => xs.mapM (·.eval r)) =
      (execStmts env ss).bind (fun r => xs.mapM (·.eval r)) :=
  rel_bind_eq (execLet_rel env ss) fun a b h => by
    show xs.mapM (fun x => x.eval a) = xs.mapM (fun x => x.eval b)
    rw [show (fun x : Expr => x.eval a) = (fun x => x.eval b) from funext fun x => x.eval_vals h]

/-- An `f32` expression has the same value on `u32` environments with the same names and
values. -/
theorem FExpr.evalWith_vals {F : Type} (ops : Binary32Ops F) {r e : Env} (h : r.vals = e.vals)
    (fenv : List (String × F)) : ∀ x : FExpr, x.evalWith ops r fenv = x.evalWith ops e fenv
  | .var _ | .lit _ _ | .pow _ _ | .exponentField _ => rfl
  | .add a b | .sub a b | .mul a b | .div a b => by
    simp only [FExpr.evalWith, a.evalWith_vals ops h fenv, b.evalWith_vals ops h fenv]
  | .ofU32 a => by simp only [FExpr.evalWith, a.eval_vals h]
  | .neg a => by simp only [FExpr.evalWith, a.evalWith_vals ops h fenv]
  | .sqrt a => by simp only [FExpr.evalWith, a.evalWith_vals ops h fenv]
  | .trunc a => by simp only [FExpr.evalWith, a.evalWith_vals ops h fenv]
  | .floor a => by simp only [FExpr.evalWith, a.evalWith_vals ops h fenv]
  | .ofBits _ => rfl
  | .selectLt a b t f => by
    simp only [FExpr.evalWith, a.evalWith_vals ops h fenv, b.evalWith_vals ops h fenv,
      t.evalWith_vals ops h fenv, f.evalWith_vals ops h fenv]

/-- The `f32` declarations bind the same values on `u32` environments with the same names
and values. -/
theorem execFDecls_vals {F : Type} (ops : Binary32Ops F) {r e : Env} (h : r.vals = e.vals) :
    ∀ (ds : List (String × FExpr)) (fenv : List (String × F)),
      execFDecls ops r ds fenv = execFDecls ops e ds fenv
  | [], _ => rfl
  | (n, x) :: ds, fenv => by
    simp only [execFDecls, x.evalWith_vals ops h fenv]
    cases FExpr.evalWith ops e fenv x with
    | none => rfl
    | some v => exact execFDecls_vals ops h ds _

/-! ## Indexed statements -/

/-- A store keeps the environment. -/
theorem IStmt.exec_store_same (o : Oob) (x v : Expr) (st r : Env × List (BitVec 32))
    (h : (IStmt.store x v).exec o st = some r) : Env.Same r.1 st.1 := by
  simp only [IStmt.exec, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨_, _, _, _, _, _, rfl⟩ := h
  exact Env.Same.refl _

/-- An indexed loop keeps the names and mutability of the environment. -/
theorem IStmt.exec_loop_same (o : Oob) (i : String) (c : Nat) (body : List IStmt)
    (st r : Env × List (BitVec 32)) (h : (IStmt.loop i c body).exec o st = some r) :
    Env.Same r.1 st.1 := by
  rw [IStmt.exec_loop] at h
  refine forRange_ext _ (fun b a => Env.Same b.1 a.1) (fun a => Env.Same.refl a.1)
    (by intro _ _ _ h1 h2; exact Env.Same.trans h1 h2) ?_ c st r h
  intro k a b hab
  simp only [iLoopIter, Option.map_eq_some_iff] at hab
  obtain ⟨r', hr', rfl⟩ := hab
  exact Env.Ext.dropScope (execIStmts_ext o body _ r' hr')

/-- An assignment as an indexed statement keeps the names and mutability. -/
theorem IStmt.exec_assign_same (o : Oob) (m : String) (x : Expr) (st r : Env × List (BitVec 32))
    (h : (IStmt.stmt (.assign m x)).exec o st = some r) : Env.Same r.1 st.1 := by
  simp only [IStmt.exec, Option.map_eq_some_iff] at h
  obtain ⟨r', hr', rfl⟩ := h
  exact Stmt.exec_assign_same m x _ _ hr'

/-- A scalar loop as an indexed statement keeps the names and mutability. -/
theorem IStmt.exec_stmt_loop_same (o : Oob) (i : String) (c : Nat) (body : List Stmt)
    (st r : Env × List (BitVec 32)) (h : (IStmt.stmt (.loop i c body)).exec o st = some r) :
    Env.Same r.1 st.1 := by
  simp only [IStmt.exec, Option.map_eq_some_iff] at h
  obtain ⟨r', hr', rfl⟩ := h
  exact Stmt.exec_loop_same i c body _ _ hr'

/-- Two states with the same names and values and the same words. -/
def StateVals (a b : Env × List (BitVec 32)) : Prop := a.1.vals = b.1.vals ∧ a.2 = b.2

mutual
/-- `Stmt.exec_vals` for an indexed statement. -/
theorem IStmt.exec_vals (o : Oob) : ∀ (s : IStmt) (r e : Env × List (BitVec 32)), StateVals r e →
    (∀ n, r.1.flag n ≠ e.1.flag n → s.assigns n = false) →
    Option.Rel StateVals (s.exec o r) (s.exec o e)
  | .stmt s, r, e, h, hs => by
    simp only [IStmt.exec]
    exact rel_map (Stmt.exec_vals s r.1 e.1 h.1 hs) fun _ _ h' => ⟨h', h.2⟩
  | .load m x, r, e, h, _ => by
    simp only [IStmt.exec, x.eval_vals h.1, h.2, Option.bind_eq_bind]
    cases Expr.eval e.1 x with
    | none => exact .none
    | some k =>
      simp only [Option.bind_some]
      cases o.load e.2 k with
      | none => exact .none
      | some v => exact .some ⟨by rw [Env.vals_cons, Env.vals_cons, h.1], rfl⟩
  | .store x y, r, e, h, _ => by
    simp only [IStmt.exec, x.eval_vals h.1, y.eval_vals h.1, h.2, Option.bind_eq_bind]
    cases Expr.eval e.1 x with
    | none => exact .none
    | some k =>
      simp only [Option.bind_some]
      cases Expr.eval e.1 y with
      | none => exact .none
      | some v =>
        simp only [Option.bind_some]
        cases o.store e.2 k v with
        | none => exact .none
        | some a => exact .some ⟨h.1, rfl⟩
  | .loop i c body, r, e, h, hs => by
    rw [IStmt.exec_loop, IStmt.exec_loop]
    refine rel_mono (fun _ _ h' => h'.1) (forRange_rel
      (fun a b => StateVals a b ∧ Env.Same a.1 r.1 ∧ Env.Same b.1 e.1) _ _ ?_ c r e
      ⟨h, Env.Same.refl r.1, Env.Same.refl e.1⟩)
    intro k a b ⟨hab, har, hbe⟩
    have hl : a.1.length = b.1.length := by
      rw [← Env.length_vals a.1, ← Env.length_vals b.1, hab.1]
    have hbody := execIStmts_vals o body ((i, false, BitVec.ofNat 32 k) :: a.1, a.2)
      ((i, false, BitVec.ofNat 32 k) :: b.1, b.2) ⟨by rw [Env.vals_cons, Env.vals_cons, hab.1], hab.2⟩
      (by
        intro n hn
        rw [Env.flag_cons, Env.flag_cons] at hn
        by_cases hin : i = n
        · simp [hin] at hn
        · simp only [hin, if_false] at hn
          have := hs n (by rw [← Env.Same.flag har n, ← Env.Same.flag hbe n]; exact hn)
          simp only [IStmt.assigns, Bool.and_eq_false_iff, bne_eq_false_iff_eq] at this
          exact this.resolve_left hin)
    simp only [iLoopIter]
    refine rel_map (rel_with hbody (fun x hx => execIStmts_ext o body _ x hx)
      (fun y hy => execIStmts_ext o body _ y hy)) ?_
    intro x y ⟨hxy, hx, hy⟩
    exact ⟨⟨Env.vals_dropScope hxy.1 hl, hxy.2⟩, Env.Same.trans (Env.Ext.dropScope hx) har,
      Env.Same.trans (Env.Ext.dropScope hy) hbe⟩

/-- `execStmts_vals` for indexed statements. -/
theorem execIStmts_vals (o : Oob) : ∀ (ss : List IStmt) (r e : Env × List (BitVec 32)),
    StateVals r e → (∀ n, r.1.flag n ≠ e.1.flag n → iAssigned n ss = false) →
    Option.Rel StateVals (execIStmts o r ss) (execIStmts o e ss)
  | [], _, _, h, _ => .some h
  | .stmt (.decl m x) :: ss, r, e, h, hs => by
    simp only [execIStmts, IStmt.exec, Stmt.exec, x.eval_vals h.1, Option.bind_eq_bind]
    cases Expr.eval e.1 x with
    | none => exact .none
    | some v =>
      exact execIStmts_vals o ss _ _ ⟨by rw [Env.vals_cons, Env.vals_cons, h.1], h.2⟩
        (flags_after_decl (fun h => absurd rfl h) hs)
  | .load m x :: ss, r, e, h, hs => by
    simp only [execIStmts, IStmt.exec, x.eval_vals h.1, h.2, Option.bind_eq_bind]
    cases Expr.eval e.1 x with
    | none => exact .none
    | some k =>
      simp only [Option.bind_some]
      cases o.load e.2 k with
      | none => exact .none
      | some v =>
        exact execIStmts_vals o ss _ _ ⟨by rw [Env.vals_cons, Env.vals_cons, h.1], rfl⟩
          (flags_after_decl (fun h => absurd rfl h) hs)
  | .stmt (.assign m x) :: ss, r, e, h, hs => by
    simp only [execIStmts, Option.bind_eq_bind]
    refine rel_bind (rel_with (IStmt.exec_vals o (.stmt (.assign m x)) r e h (fun n hn => by
        have := hs n hn
        simp only [iAssigned, Bool.or_eq_false_iff] at this
        simp only [IStmt.assigns, Stmt.assigns, this.1]))
      (fun r' hr => IStmt.exec_assign_same o m x r r' hr)
      (fun e' he => IStmt.exec_assign_same o m x e e' he)) ?_
    intro r' e' ⟨h', hr, he⟩
    exact execIStmts_vals o ss r' e' h' (flags_after hr he hs)
  | .stmt (.loop i c body) :: ss, r, e, h, hs => by
    simp only [execIStmts, Option.bind_eq_bind]
    refine rel_bind (rel_with (IStmt.exec_vals o (.stmt (.loop i c body)) r e h (fun n hn => by
        have := hs n hn
        simp only [iAssigned, Bool.or_eq_false_iff] at this
        exact this.1))
      (fun r' hr => IStmt.exec_stmt_loop_same o i c body r r' hr)
      (fun e' he => IStmt.exec_stmt_loop_same o i c body e e' he)) ?_
    intro r' e' ⟨h', hr, he⟩
    exact execIStmts_vals o ss r' e' h' (flags_after hr he hs)
  | .store x y :: ss, r, e, h, hs => by
    simp only [execIStmts, Option.bind_eq_bind]
    refine rel_bind (rel_with (IStmt.exec_vals o (.store x y) r e h (fun _ _ => rfl))
      (fun r' hr => IStmt.exec_store_same o x y r r' hr)
      (fun e' he => IStmt.exec_store_same o x y e e' he)) ?_
    intro r' e' ⟨h', hr, he⟩
    exact execIStmts_vals o ss r' e' h' (flags_after hr he hs)
  | .loop i c body :: ss, r, e, h, hs => by
    simp only [execIStmts, Option.bind_eq_bind]
    refine rel_bind (rel_with (IStmt.exec_vals o (.loop i c body) r e h (fun n hn => by
        have := hs n hn
        simp only [iAssigned, Bool.or_eq_false_iff] at this
        exact this.1))
      (fun r' hr => IStmt.exec_loop_same o i c body r r' hr)
      (fun e' he => IStmt.exec_loop_same o i c body e e' he)) ?_
    intro r' e' ⟨h', hr, he⟩
    exact execIStmts_vals o ss r' e' h' (flags_after hr he hs)
end

/-- `execIStmts`, where a declaration of `n` that no later statement of its block assigns
(`iAssigned`) binds `n` immutably, as the lowerings print it (as `execLet`). -/
def execILet (o : Oob) (st : Env × List (BitVec 32)) : List IStmt → Option (Env × List (BitVec 32))
  | [] => some st
  | .stmt (.decl n e) :: ss => do execILet o ((n, iAssigned n ss, ← e.eval st.1) :: st.1, st.2) ss
  | .stmt (.assign n e) :: ss => do execILet o (← (IStmt.stmt (.assign n e)).exec o st) ss
  | .stmt (.loop i c body) :: ss => do execILet o (← (IStmt.stmt (.loop i c body)).exec o st) ss
  | .load n e :: ss => do execILet o (← (IStmt.load n e).exec o st) ss
  | .store e v :: ss => do execILet o (← (IStmt.store e v).exec o st) ss
  | .loop i c body :: ss => do execILet o (← (IStmt.loop i c body).exec o st) ss

/-- `execILet` keeps the outer bindings. -/
theorem execILet_ext (o : Oob) : ∀ (ss : List IStmt) (st r : Env × List (BitVec 32)),
    execILet o st ss = some r → Env.Ext r.1 st.1
  | [], st, r, h => by
    simp only [execILet, Option.some.injEq] at h
    exact h ▸ Env.Ext.refl _
  | .stmt (.decl n x) :: ss, st, r, h => by
    simp only [execILet, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨v, -, h⟩ := h
    exact Env.Ext.trans (execILet_ext o ss _ r h) (Env.Ext.cons _ (Env.Ext.refl _))
  | .stmt (.assign _ _) :: ss, st, r, h | .stmt (.loop _ _ _) :: ss, st, r, h
  | .load _ _ :: ss, st, r, h | .store _ _ :: ss, st, r, h | .loop _ _ _ :: ss, st, r, h => by
    simp only [execILet, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨st', h1, h2⟩ := h
    exact Env.Ext.trans (execILet_ext o ss st' r h2) (IStmt.exec_ext o _ st st' h1)

/-- `execLet_vals` for indexed statements. -/
theorem execILet_vals (o : Oob) : ∀ (ss : List IStmt) (r e : Env × List (BitVec 32)),
    StateVals r e → (∀ n, r.1.flag n ≠ e.1.flag n → iAssigned n ss = false) →
    Option.Rel StateVals (execILet o r ss) (execIStmts o e ss)
  | [], _, _, h, _ => .some h
  | .stmt (.decl m x) :: ss, r, e, h, hs => by
    simp only [execILet, execIStmts, IStmt.exec, Stmt.exec, x.eval_vals h.1, Option.bind_eq_bind]
    cases Expr.eval e.1 x with
    | none => exact .none
    | some v =>
      refine execILet_vals o ss _ _ ⟨by rw [Env.vals_cons, Env.vals_cons, h.1], h.2⟩
        (flags_after_decl (fun hne => ?_) hs)
      cases ha : iAssigned m ss with
      | false => rfl
      | true => simp [ha] at hne
  | .load m x :: ss, r, e, h, hs => by
    simp only [execILet, execIStmts, IStmt.exec, x.eval_vals h.1, h.2, Option.bind_eq_bind]
    cases Expr.eval e.1 x with
    | none => exact .none
    | some k =>
      simp only [Option.bind_some]
      cases o.load e.2 k with
      | none => exact .none
      | some v =>
        exact execILet_vals o ss _ _ ⟨by rw [Env.vals_cons, Env.vals_cons, h.1], rfl⟩
          (flags_after_decl (fun h => absurd rfl h) hs)
  | .stmt (.assign m x) :: ss, r, e, h, hs => by
    simp only [execILet, execIStmts, Option.bind_eq_bind]
    refine rel_bind (rel_with (IStmt.exec_vals o (.stmt (.assign m x)) r e h (fun n hn => by
        have := hs n hn
        simp only [iAssigned, Bool.or_eq_false_iff] at this
        simp only [IStmt.assigns, Stmt.assigns, this.1]))
      (fun r' hr => IStmt.exec_assign_same o m x r r' hr)
      (fun e' he => IStmt.exec_assign_same o m x e e' he)) ?_
    intro r' e' ⟨h', hr, he⟩
    exact execILet_vals o ss r' e' h' (flags_after hr he hs)
  | .stmt (.loop i c body) :: ss, r, e, h, hs => by
    simp only [execILet, execIStmts, Option.bind_eq_bind]
    refine rel_bind (rel_with (IStmt.exec_vals o (.stmt (.loop i c body)) r e h (fun n hn => by
        have := hs n hn
        simp only [iAssigned, Bool.or_eq_false_iff] at this
        exact this.1))
      (fun r' hr => IStmt.exec_stmt_loop_same o i c body r r' hr)
      (fun e' he => IStmt.exec_stmt_loop_same o i c body e e' he)) ?_
    intro r' e' ⟨h', hr, he⟩
    exact execILet_vals o ss r' e' h' (flags_after hr he hs)
  | .store x y :: ss, r, e, h, hs => by
    simp only [execILet, execIStmts, Option.bind_eq_bind]
    refine rel_bind (rel_with (IStmt.exec_vals o (.store x y) r e h (fun _ _ => rfl))
      (fun r' hr => IStmt.exec_store_same o x y r r' hr)
      (fun e' he => IStmt.exec_store_same o x y e e' he)) ?_
    intro r' e' ⟨h', hr, he⟩
    exact execILet_vals o ss r' e' h' (flags_after hr he hs)
  | .loop i c body :: ss, r, e, h, hs => by
    simp only [execILet, execIStmts, Option.bind_eq_bind]
    refine rel_bind (rel_with (IStmt.exec_vals o (.loop i c body) r e h (fun n hn => by
        have := hs n hn
        simp only [iAssigned, Bool.or_eq_false_iff] at this
        exact this.1))
      (fun r' hr => IStmt.exec_loop_same o i c body r r' hr)
      (fun e' he => IStmt.exec_loop_same o i c body e e' he)) ?_
    intro r' e' ⟨h', hr, he⟩
    exact execILet_vals o ss r' e' h' (flags_after hr he hs)

/-- From any state, `execILet` and `execIStmts` both have no value or both have one, with the
same names and values and the same words. -/
theorem execILet_rel (o : Oob) (st : Env × List (BitVec 32)) (ss : List IStmt) :
    Option.Rel StateVals (execILet o st ss) (execIStmts o st ss) :=
  execILet_vals o ss st st ⟨rfl, rfl⟩ (fun _ h => absurd rfl h)

/-- After a block, `execILet` and `execIStmts` leave the same outer environment and the same
words. -/
theorem execILet_dropScope (o : Oob) (env : Env) (b : String × Bool × BitVec 32)
    (a : List (BitVec 32)) (body : List IStmt) :
    (execILet o (b :: env, a) body).map (fun r => (dropScope env r.1, r.2)) =
      (execIStmts o (b :: env, a) body).map (fun r => (dropScope env r.1, r.2)) :=
  rel_map_eq (rel_with (execILet_rel o (b :: env, a) body) (fun x hx => execILet_ext o body _ x hx)
    (fun y hy => execIStmts_ext o body _ y hy)) fun _ _ ⟨hxy, hx, hy⟩ => by
      rw [Env.eq_of_vals (Env.vals_dropScope hxy.1 rfl) (Env.Ext.dropScope hx) (Env.Ext.dropScope hy),
        hxy.2]

/-- `execILet` and `execIStmts` leave the same words. -/
theorem execILet_words (o : Oob) (st : Env × List (BitVec 32)) (ss : List IStmt) :
    (execILet o st ss).map (·.2) = (execIStmts o st ss).map (·.2) :=
  rel_map_eq (execILet_rel o st ss) fun _ _ h => h.2

end Evidentc.Ir
