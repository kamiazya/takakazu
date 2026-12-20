import Evidentc.Ir.U64Native.Rust
import Evidentc.Ir.U64
import Evidentc.Ir.RustLower
import Evidentc.Ir.WgslLower

/-!
# The native `u64` printing of a pair program

A program over 64-bit values is written once, as a program of the IR over `u32` words whose
64-bit values are pairs (`Evidentc.Ir.U64.Pair`): each value `n` is two variables `n_hi` and
`n_lo`, and each operation is the pair expression of `Evidentc.Ir.U64`. The library lowers it
to Rust and to WGSL with the pairs (`Evidentc.Ir.ArrayProgram.toRust?`, `toWgsl?`). This
module adds a second Rust lowering of the same program, `toNative?`, to the `u64` subset of
`Evidentc.Ir.U64Native.Rust`: one `u64` value for each pair, and one `u64` operation for each pair
operation (`^`, `>>`, `<<`, `wrapping_add`, `wrapping_mul`). Which of the two the Rust target
prints is a lowering option, `U64Repr`; WGSL has no 64-bit integer and keeps the pairs.

## How the lowering works

`toNative?` reads the program back as a `u64` function (`liftProgram`): each two parameters
`n_hi`, `n_lo` as the parameter `n`, each two declarations `n_hi`, `n_lo` as one binding
`n`, each two results as one `u64` result, and each pair of expressions by its shape: the
shapes of `Pair.xor`, `Pair.add`, `Pair.mul`, of `Pair.shr` and `Pair.shl` by `0 < k < 32`,
of `Pair.var` and of `Pair.lit` (`liftExpr`). The reading is not trusted: the lowering
accepts the function `f` only where the pair program built back from it,
`f.toPairProgram`, is the given program (a decidable equality of ASTs), `f.checked`
holds, and every parameter and binding name of `f` is `Target.validName` (`namesValid`): the
names `n` are the names of the halves without `_hi` and `_lo`, so halves `self_hi` and
`self_lo`, valid names of the IR, would give a Rust parameter `self`, and a half `_hi` the empty
name (`toNative?_namesValid`). `toNative?` does not call `ArrayProgram.checked`, so the names
are checked for every input, including a program that never passed that check (halves such as
`X_hi`, or with a newline or parentheses in the name, were printed verbatim before this check).
Every other program is refused, among them a program with a shift by `32` or more, whose pair
does not keep the half that it shifts out.

## The theorem

`Rust.FnDef.toPairProgram_eval`: for every checked `u64` function `f` and every list of
`u64` arguments, the halves of the values `f` returns are the words its pair program returns
on the halves of the arguments (both `none` included):

```
(f.eval args).map halves = f.toPairProgram.eval (halves args)
```

`toNative?_eval` is the same for the output of the lowering, with the given program in place
of `f.toPairProgram`: the native function computes what the pair program computes, in the
form of `Evidentc.Ir.ArrayProgram.toRust?_eval`, with each `u64` value as its two halves
(`halves`, upper first). The proof composes the theorems of `Evidentc.Ir.U64`
(`Pair.eval_add`, `Pair.eval_mul`, `Pair.eval_shr`, ...), which say that each pair
expression computes the `BitVec 64` operation, over environments in which each `u64` binding
`n` has its halves bound to `n_hi` and `n_lo` (`Corr`). No proof uses `bv_decide`, so none
trusts the compiler (`Lean.ofReduceBool`).
-/

namespace Evidentc.Ir.U64Native

open Evidentc Evidentc.Ir Evidentc.Ir.U64

/-! ## Names of halves -/

theorem append_data (a b : String) : (a ++ b).toList = a.toList ++ b.toList :=
  String.toList_append

/-- `n_hi` names the upper half of `n` only: the names of halves determine `n`. -/
theorem append_suffix_inj {n m s : String} (h : n ++ s = m ++ s) : n = m :=
  (String.append_left_inj s).mp h

/-- The name of an upper half is never the name of a lower half. -/
theorem hi_ne_lo (n m : String) : n ++ "_hi" ≠ m ++ "_lo" := by
  intro h
  have := congrArg (fun s => s.toList.getLast?) h
  simp [append_data] at this

/-! ## The pair program of a `u64` function -/

/-- The pair of a `u64` expression: each operation as the pair expression of
`Evidentc.Ir.U64`. -/
def Rust.Expr.toPair : Rust.Expr → Pair
  | .var n => Pair.var n
  | .lit c => Pair.lit c
  | .xor a b => a.toPair.xor b.toPair
  | .shr a k => a.toPair.shr k
  | .shl a k => a.toPair.shl k
  | .add a b => a.toPair.add b.toPair
  | .mul a b => a.toPair.mul b.toPair

/-- The `u32` words of a list of `u64` values: the halves of each, upper first. -/
def halves (xs : List (BitVec 64)) : List (BitVec 32) := xs.flatMap fun x => [U64.hi x, U64.lo x]

/-- The names of the halves of a list of names: `n_hi`, `n_lo` for each. -/
def halfNames (ns : List String) : List String := ns.flatMap fun n => [n ++ "_hi", n ++ "_lo"]

/-- The pair program of a `u64` function. -/
def Rust.FnDef.toPairProgram (f : Rust.FnDef) : ArrayProgram where
  params := halfNames f.params
  body := f.lets.flatMap fun (n, e) => Pair.decl n e.toPair
  results := f.results.flatMap fun e => [e.toPair.hi, e.toPair.lo]

/-! ## The check -/

/-- Every shift is by less than `64`. -/
def Rust.Expr.shiftsOk : Rust.Expr → Bool
  | .var _ | .lit _ => true
  | .xor a b | .add a b | .mul a b => a.shiftsOk && b.shiftsOk
  | .shr a k | .shl a k => decide (k < 64) && a.shiftsOk

/-- Every variable is in `vs`. -/
def Rust.Expr.within (vs : List String) : Rust.Expr → Bool
  | .var n => vs.contains n
  | .lit _ => true
  | .xor a b | .add a b | .mul a b => a.within vs && b.within vs
  | .shr a _ | .shl a _ => a.within vs

/-- Every binding reads only the parameters and the bindings before it, every result only
the parameters and the bindings. -/
def Rust.scoped (results : List Rust.Expr) : List String → List (String × Rust.Expr) → Bool
  | vs, [] => results.all (·.within vs)
  | vs, (n, e) :: ls => e.within vs && Rust.scoped results (n :: vs) ls

/-- The conditions of `Rust.FnDef.toPairProgram_eval`: the halves of the parameters are
distinct names, every shift is by less than `64`, every name read is bound before, and the
lower half of each binding does not read the upper half of the same name (which
`Evidentc.Ir.U64.execStmts_pairDecl` needs; see `Evidentc.Ir.U64.Pair.decl`). -/
def Rust.FnDef.checked (f : Rust.FnDef) : Bool :=
  decide (halfNames f.params).Nodup &&
    f.lets.all (fun (n, e) => e.shiftsOk && !e.toPair.lo.reads (n ++ "_hi")) &&
    f.results.all (·.shiftsOk) && Rust.scoped f.results f.params f.lets

/-! ## Environments -/

/-- Each `u64` binding `n` of `nenv` has its halves bound to `n_hi` and `n_lo` in `env`. -/
def Corr (nenv : Rust.Env) (env : Ir.Env) : Prop :=
  ∀ n v, nenv.lookup n = some v →
    (∃ m, env.lookup (n ++ "_hi") = some (m, U64.hi v)) ∧
      (∃ m, env.lookup (n ++ "_lo") = some (m, U64.lo v))

/-- `Corr` after a binding `n` of `nenv` and the binding of its halves in `env`, whatever the
order of the halves. -/
theorem Corr.cons {nenv : Rust.Env} {env env' : Ir.Env} {n : String} {v : BitVec 64}
    (hc : Corr nenv env)
    (hh : ∃ m, env'.lookup (n ++ "_hi") = some (m, U64.hi v))
    (hl : ∃ m, env'.lookup (n ++ "_lo") = some (m, U64.lo v))
    (hr : ∀ m, m ≠ n → env'.lookup (m ++ "_hi") = env.lookup (m ++ "_hi") ∧
      env'.lookup (m ++ "_lo") = env.lookup (m ++ "_lo")) :
    Corr ((n, v) :: nenv) env' := by
  intro m w hw
  simp only [Rust.Env.lookup] at hw
  by_cases e : n = m
  · subst e
    simp at hw
    subst hw
    exact ⟨hh, hl⟩
  · rw [if_neg e] at hw
    obtain ⟨h1, h2⟩ := hr m (Ne.symm e)
    rw [h1, h2]
    exact hc m w hw

theorem lookup_ne {env : Ir.Env} {a b : String} {x : Bool × BitVec 32} (h : a ≠ b) :
    Ir.Env.lookup ((a, x) :: env) b = env.lookup b := by
  simp [Ir.Env.lookup, h]

/-- The environment of the parameters. -/
theorem corr_params : ∀ (ps : List String) (args : List (BitVec 64)),
    Corr (ps.zip args) (paramEnv (halfNames ps) (halves args))
  | [], _ => by intro n v h; simp [Rust.Env.lookup] at h
  | _ :: _, [] => by intro n v h; simp [Rust.Env.lookup] at h
  | p :: ps, a :: as => by
    have ih := corr_params ps as
    have e : paramEnv (halfNames (p :: ps)) (halves (a :: as)) =
        (p ++ "_hi", false, U64.hi a) :: (p ++ "_lo", false, U64.lo a) ::
          paramEnv (halfNames ps) (halves as) := rfl
    rw [List.zip_cons_cons, e]
    refine Corr.cons ih ⟨false, by simp [Ir.Env.lookup]⟩
      ⟨false, by rw [lookup_ne (hi_ne_lo p p)]; simp [Ir.Env.lookup]⟩ ?_
    intro m hm
    have h1 : p ++ "_hi" ≠ m ++ "_hi" := fun h => hm (append_suffix_inj h).symm
    have h2 : p ++ "_lo" ≠ m ++ "_lo" := fun h => hm (append_suffix_inj h).symm
    exact ⟨by rw [lookup_ne h1, lookup_ne (Ne.symm (hi_ne_lo m p))],
      by rw [lookup_ne (hi_ne_lo p m), lookup_ne h2]⟩

/-! ## Values -/

/-- The pair of an expression has the value of the expression. -/
theorem Rust.Expr.eval_toPair {nenv : Rust.Env} {env : Ir.Env} (hc : Corr nenv env) :
    ∀ (e : Rust.Expr) (v : BitVec 64), e.eval nenv = some v → e.toPair.eval env = some v
  | .var n, v, h => by
    obtain ⟨⟨mh, hh⟩, ⟨ml, hl⟩⟩ := hc n v h
    rw [toPair, Pair.eval_var hh hl, hi_append_lo]
  | .lit c, v, h => by
    simp only [Rust.Expr.eval, Option.some.injEq] at h
    subst h
    exact Pair.eval_lit env c
  | .xor a b, v, h => by
    simp only [Rust.Expr.eval, Option.pure_def, Option.bind_eq_bind] at h
    cases ha : a.eval nenv <;> cases hb : b.eval nenv <;> simp [ha, hb] at h
    rw [toPair, Pair.eval_xor, eval_toPair hc a _ ha, eval_toPair hc b _ hb, ← h]; rfl
  | .add a b, v, h => by
    simp only [Rust.Expr.eval, Option.pure_def, Option.bind_eq_bind] at h
    cases ha : a.eval nenv <;> cases hb : b.eval nenv <;> simp [ha, hb] at h
    rw [toPair, Pair.eval_add, eval_toPair hc a _ ha, eval_toPair hc b _ hb, ← h]; rfl
  | .mul a b, v, h => by
    simp only [Rust.Expr.eval, Option.pure_def, Option.bind_eq_bind] at h
    cases ha : a.eval nenv <;> cases hb : b.eval nenv <;> simp [ha, hb] at h
    rw [toPair, Pair.eval_mul, eval_toPair hc a _ ha, eval_toPair hc b _ hb, ← h]; rfl
  | .shr a k, v, h => by
    simp only [Rust.Expr.eval] at h
    split at h
    · next hk =>
      cases ha : a.eval nenv <;> simp [ha] at h
      rw [toPair, Pair.eval_shr (eval_toPair hc a _ ha) hk, h]
    · cases h
  | .shl a k, v, h => by
    simp only [Rust.Expr.eval] at h
    split at h
    · next hk =>
      cases ha : a.eval nenv <;> simp [ha] at h
      rw [toPair, Pair.eval_shl (eval_toPair hc a _ ha) hk, h]
    · cases h

/-- The bindings and the declarations of their pairs keep `Corr`. -/
theorem execLets_toPair : ∀ (ls : List (String × Rust.Expr)) {nenv nenv' : Rust.Env} {env : Ir.Env},
    Corr nenv env → ls.all (fun (n, e) => !e.toPair.lo.reads (n ++ "_hi")) = true →
    Rust.execLets nenv ls = some nenv' →
    ∃ env', execStmts env (ls.flatMap fun (n, e) => Pair.decl n e.toPair) = some env' ∧
      Corr nenv' env'
  | [], _, _, env, hc, _, h => by
    simp only [Rust.execLets, Option.some.injEq] at h
    subst h
    exact ⟨env, rfl, hc⟩
  | (n, e) :: ls, nenv, nenv', env, hc, hr, h => by
    simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at hr
    simp only [Rust.execLets, Option.bind_eq_bind] at h
    cases he : e.eval nenv with
    | none => simp [he] at h
    | some v =>
      simp only [he, Option.bind_some] at h
      have hp := Rust.Expr.eval_toPair hc e v he
      rw [List.flatMap_cons, execStmts_append, execStmts_pairDecl hp hr.1, Option.bind_some]
      refine execLets_toPair ls (Corr.cons hc ⟨true, ?_⟩ ⟨true, by simp [Ir.Env.lookup]⟩ ?_) hr.2 h
      · rw [lookup_ne (Ne.symm (hi_ne_lo n n))]; simp [Ir.Env.lookup]
      · intro m hm
        have h1 : n ++ "_hi" ≠ m ++ "_hi" := fun h => hm (append_suffix_inj h).symm
        have h2 : n ++ "_lo" ≠ m ++ "_lo" := fun h => hm (append_suffix_inj h).symm
        exact ⟨by rw [lookup_ne (Ne.symm (hi_ne_lo m n)), lookup_ne h1],
          by rw [lookup_ne h2, lookup_ne (hi_ne_lo n m)]⟩

/-- The results: the halves of each value. -/
theorem mapM_toPair {nenv : Rust.Env} {env : Ir.Env} (hc : Corr nenv env) :
    ∀ (rs : List Rust.Expr) (vs : List (BitVec 64)), rs.mapM (·.eval nenv) = some vs →
      (rs.flatMap fun e => [e.toPair.hi, e.toPair.lo]).mapM (·.eval env) = some (halves vs)
  | [], vs, h => by simp at h; subst h; rfl
  | r :: rs, vs, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def] at h
    cases hr : r.eval nenv with
    | none => simp [hr] at h
    | some v =>
      cases hrs : rs.mapM (·.eval nenv) with
      | none => simp [hr, hrs] at h
      | some ws =>
        simp only [hr, hrs, Option.bind_some, Option.some.injEq] at h
        subst h
        have hp := Rust.Expr.eval_toPair hc r v hr
        simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.mapM_cons,
          Pair.eval_hi hp, Pair.eval_lo hp, mapM_toPair hc rs ws hrs]
        rfl

/-! ## Every checked function has a value -/

theorem Rust.Env.lookup_isSome {env : Rust.Env} {n : String} (h : n ∈ env.map Prod.fst) :
    (env.lookup n).isSome := by
  induction env with
  | nil => simp at h
  | cons p env ih =>
    obtain ⟨m, v⟩ := p
    simp only [List.map_cons, List.mem_cons] at h
    simp only [Rust.Env.lookup]
    by_cases e : m = n
    · simp [e]
    · rw [if_neg e]
      exact ih (h.resolve_left (Ne.symm e))

theorem Rust.Expr.eval_isSome {env : Rust.Env} {vs : List String}
    (henv : ∀ n ∈ vs, n ∈ env.map Prod.fst) :
    ∀ e : Rust.Expr, e.within vs = true → e.shiftsOk = true → ∃ v, e.eval env = some v
  | .var n, hw, _ => by
    simp only [within, List.contains_iff_mem] at hw
    exact Option.isSome_iff_exists.mp (Rust.Env.lookup_isSome (henv n hw))
  | .lit c, _, _ => ⟨c, rfl⟩
  | .xor a b, hw, hs | .add a b, hw, hs | .mul a b, hw, hs => by
    simp only [within, shiftsOk, Bool.and_eq_true] at hw hs
    obtain ⟨x, hx⟩ := eval_isSome henv a hw.1 hs.1
    obtain ⟨y, hy⟩ := eval_isSome henv b hw.2 hs.2
    exact ⟨_, by simp [Rust.Expr.eval, hx, hy]; rfl⟩
  | .shr a k, hw, hs | .shl a k, hw, hs => by
    simp only [within, shiftsOk, Bool.and_eq_true, decide_eq_true_eq] at hw hs
    obtain ⟨x, hx⟩ := eval_isSome henv a hw hs.2
    exact ⟨_, by simp [Rust.Expr.eval, hs.1, hx]; rfl⟩

theorem execLets_isSome : ∀ (results : List Rust.Expr) (ls : List (String × Rust.Expr))
    (vs : List String) (env : Rust.Env), (∀ n ∈ vs, n ∈ env.map Prod.fst) →
    Rust.scoped results vs ls = true → ls.all (fun (_, e) => e.shiftsOk) = true →
    results.all (·.shiftsOk) = true →
    ∃ ws, (Rust.execLets env ls).bind (fun r => results.mapM (·.eval r)) = some ws
  | results, [], vs, env, henv, hs, _, hr => by
    simp only [Rust.scoped, List.all_eq_true] at hs hr
    simp only [Rust.execLets, Option.bind_some]
    suffices ∀ rs : List Rust.Expr, (∀ e ∈ rs, e.within vs = true) →
        (∀ e ∈ rs, e.shiftsOk = true) → ∃ ws, rs.mapM (·.eval env) = some ws from
      this results hs hr
    intro rs
    induction rs with
    | nil => intros; exact ⟨[], rfl⟩
    | cons r rs ih =>
      intro hw hk
      obtain ⟨v, hv⟩ := Rust.Expr.eval_isSome henv r (hw r (by simp)) (hk r (by simp))
      obtain ⟨ws, hws⟩ := ih (fun e he => hw e (by simp [he])) (fun e he => hk e (by simp [he]))
      exact ⟨v :: ws, by simp [hv, hws]⟩
  | results, (n, e) :: ls, vs, env, henv, hs, hk, hr => by
    simp only [Rust.scoped, Bool.and_eq_true] at hs
    simp only [List.all_cons, Bool.and_eq_true] at hk
    obtain ⟨v, hv⟩ := Rust.Expr.eval_isSome henv e hs.1 hk.1
    simp only [Rust.execLets, hv, Option.bind_eq_bind, Option.bind_some]
    apply execLets_isSome results ls (n :: vs) ((n, v) :: env) _ hs.2 hk.2 hr
    intro m hm
    simp only [List.mem_cons, List.map_cons] at hm ⊢
    rcases hm with hm | hm
    · exact Or.inl hm
    · exact Or.inr (henv m hm)

/-! ## The theorem -/

theorem length_halves (xs : List (BitVec 64)) : (halves xs).length = 2 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [halves, List.flatMap_cons] at ih ⊢; omega

theorem length_halfNames (ns : List String) : (halfNames ns).length = 2 * ns.length := by
  induction ns with
  | nil => rfl
  | cons x xs ih => simp [halfNames, List.flatMap_cons] at ih ⊢; omega

theorem nodup_of_halfNames : ∀ {ns : List String}, (halfNames ns).Nodup → ns.Nodup
  | [], _ => List.nodup_nil
  | n :: ns, h => by
    have e : halfNames (n :: ns) = (n ++ "_hi") :: (n ++ "_lo") :: halfNames ns := rfl
    rw [e, List.nodup_cons, List.nodup_cons] at h
    refine List.nodup_cons.mpr ⟨fun hn => h.1 ?_, nodup_of_halfNames h.2.2⟩
    simp only [List.mem_cons]
    refine Or.inr ?_
    simp only [halfNames, List.mem_flatMap, List.mem_cons, List.mem_singleton]
    exact ⟨n, hn, Or.inl rfl⟩

/-- For every checked `u64` function and every list of `u64` arguments, the halves of the
values it returns are the words its pair program returns on the halves of the arguments
(both `none` included). -/
theorem Rust.FnDef.toPairProgram_eval (f : Rust.FnDef) (h : f.checked = true)
    (args : List (BitVec 64)) :
    (f.eval args).map halves = f.toPairProgram.eval (halves args) := by
  simp only [Rust.FnDef.checked, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hnd, hls⟩, hrs⟩, hsc⟩ := h
  simp only [Rust.FnDef.eval, ArrayProgram.eval, Rust.FnDef.toPairProgram]
  by_cases hlen : args.length = f.params.length
  · have hp := nodup_of_halfNames hnd
    rw [if_pos ⟨hp, hlen⟩]
    refine Eq.trans ?_ (if_pos (c := (halfNames f.params).Nodup ∧
      (halves args).length = (halfNames f.params).length)
      ⟨hnd, by rw [length_halves, length_halfNames, hlen]⟩).symm
    have hk : f.lets.all (fun (_, e) => e.shiftsOk) = true := by
      simp only [List.all_eq_true] at hls ⊢
      intro x hx
      have := hls x hx
      simp only [Bool.and_eq_true] at this
      exact this.1
    have hlo : f.lets.all (fun (n, e) => !e.toPair.lo.reads (n ++ "_hi")) = true := by
      simp only [List.all_eq_true] at hls ⊢
      intro x hx
      have := hls x hx
      simp only [Bool.and_eq_true] at this
      exact this.2
    have henv : ∀ n ∈ f.params, n ∈ (f.params.zip args).map Prod.fst := by
      rw [List.map_fst_zip (by omega)]; exact fun _ h => h
    obtain ⟨ws, hws⟩ := execLets_isSome f.results f.lets f.params _ henv hsc hk hrs
    cases hl : Rust.execLets (f.params.zip args) f.lets with
    | none => simp [hl] at hws
    | some nenv =>
      simp only [hl, Option.bind_some] at hws
      obtain ⟨env, he, hc⟩ := execLets_toPair f.lets (corr_params f.params args) hlo hl
      simp only [he, Option.bind_eq_bind, Option.bind_some, hws, mapM_toPair hc f.results ws hws,
        Option.map_some]
  · rw [if_neg (fun h => hlen h.2)]
    exact (if_neg (c := (halfNames f.params).Nodup ∧
      (halves args).length = (halfNames f.params).length) (fun h => hlen (by
      have := h.2; rw [length_halves, length_halfNames] at this; omega))).symm

/-! ## Reading a pair program back as a `u64` function -/

/-- The name `n` of the halves `n_hi` and `n_lo`, from the name of one of them. -/
def baseName (s : String) : String := (s.dropEnd 3).copy

/-- The `u64` expression of a pair of `u32` expressions, by the shape of the pair. The
result is checked by `toNative?`, not trusted. -/
def liftExpr : Ir.Expr → Ir.Expr → Option Rust.Expr
  | .var h, .var _ => some (.var (baseName h))
  | .lit h, .lit l => some (.lit (h ++ l))
  | .xor a b, .xor c d => do pure (.xor (← liftExpr a c) (← liftExpr b d))
  | .shr a k, .xor (.shr c _) _ => do pure (.shr (← liftExpr a c) k)
  | .xor (.shl a k) _, .shl c _ => do pure (.shl (← liftExpr a c) k)
  | .add (.add a b) _, .add c d => do pure (.add (← liftExpr a c) (← liftExpr b d))
  | .add (.add _ (.mul a _)) (.mul _ b), .mul c d => do
    pure (.mul (← liftExpr a c) (← liftExpr b d))
  | _, _ => none

/-- The names of the parameters, two halves each. -/
def liftParams : List String → Option (List String)
  | [] => some []
  | h :: _ :: ps => do pure (baseName h :: (← liftParams ps))
  | [_] => none

/-- The bindings, from the declarations of the two halves of each. -/
def liftBody : List Ir.Stmt → Option (List (String × Rust.Expr))
  | [] => some []
  | .decl h eh :: .decl _ el :: ss => do pure ((baseName h, ← liftExpr eh el) :: (← liftBody ss))
  | _ => none

/-- The results, two words each. -/
def liftResults : List Ir.Expr → Option (List Rust.Expr)
  | [] => some []
  | rh :: rl :: rs => do pure ((← liftExpr rh rl) :: (← liftResults rs))
  | [_] => none

def liftProgram (name : String) (p : ArrayProgram) : Option Rust.FnDef := do
  pure ⟨name, ← liftParams p.params, ← liftBody p.body, ← liftResults p.results⟩

/-- Every parameter and binding name is `Target.validName`, as the function name is: they are
printed verbatim. -/
def Rust.FnDef.namesValid (f : Rust.FnDef) : Bool :=
  f.params.all Target.validName && f.lets.all (fun (n, _) => Target.validName n)

/-- The diagnostic of a program whose `u64` function has a name that `namesValid` refuses. -/
def invalidLiftedNameMessage : String :=
  "a u64 parameter or binding name (the name of the halves without _hi and _lo) is not a " ++
    "lower snake case ASCII name, or is a keyword or reserved word of Rust or WGSL, or a " ++
    "predeclared identifier of WGSL (Evidentc.Target.validName)"

def notNativeMessage : String :=
  "the program is not the pair program of a checked u64 function (Evidentc.Ir.U64.Pair of " ++
    "variables, literals, ^, +, * and shifts by 1 to 31)"

/-- The native lowering: the `u64` function read back from the program, accepted only when
its pair program is the program, it is checked and its parameter and binding names are
`Target.validName` (`Rust.FnDef.namesValid`), and when the function name is
`Target.validName` (`Target.checkName`). -/
def toNative? (name : String) (p : ArrayProgram) : Except String Rust.FnDef :=
  Target.checkName name <|
    match liftProgram name p with
    | some f =>
      if f.toPairProgram = p ∧ f.checked = true then
        if f.namesValid then .ok f else .error invalidLiftedNameMessage
      else .error notNativeMessage
    | none => .error notNativeMessage

/-- What `toNative?` emits has a `Target.validName` function name. -/
theorem toNative?_validName {name : String} {p} {f}
    (h : toNative? name p = .ok f) : Target.validName name = true :=
  Target.checkName_validName (by unfold toNative? at h; exact h)

/-- What `toNative?` emits has `Target.validName` parameter and binding names. -/
theorem toNative?_namesValid {name : String} {p} {f}
    (h : toNative? name p = .ok f) :
    (∀ n ∈ f.params, Target.validName n = true) ∧
      ∀ b ∈ f.lets, Target.validName b.1 = true := by
  unfold toNative? at h
  replace h := (Target.checkName_eq_ok.1 h).2
  split at h
  · split at h
    · split at h
      · next hn =>
        cases h
        simp only [Rust.FnDef.namesValid, Bool.and_eq_true, List.all_eq_true] at hn
        exact ⟨hn.1, fun b hb => hn.2 b hb⟩
      · cases h
    · cases h
  · cases h

/-- Whenever the native lowering succeeds, the halves of the values the `u64` function
returns are the words the program returns on the halves of the arguments, on every list of
`u64` arguments. -/
theorem toNative?_eval (name : String) (p : ArrayProgram) (f : Rust.FnDef)
    (hf : toNative? name p = .ok f) (args : List (BitVec 64)) :
    (f.eval args).map halves = p.eval (halves args) := by
  unfold toNative? at hf
  replace hf := (Target.checkName_eq_ok.1 hf).2
  split at hf
  · split at hf
    · next h =>
      split at hf
      · cases hf
        rw [← h.1]
        exact f.toPairProgram_eval h.2 args
      · cases hf
    · cases hf
  · cases hf

/-- The halves determine the values. -/
theorem halves_inj : ∀ {xs ys : List (BitVec 64)}, halves xs = halves ys → xs = ys
  | [], [], _ => rfl
  | [], _ :: _, h | _ :: _, [], h => by simp [halves] at h
  | x :: xs, y :: ys, h => by
    simp only [halves, List.flatMap_cons, List.cons_append, List.nil_append,
      List.cons.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    rw [← hi_append_lo x, ← hi_append_lo y, h1, h2, halves_inj h3]

/-- From the value of the pair program on the halves of `args` to the value of the native
function on `args`. -/
theorem toNative?_eval_of (name : String) (p : ArrayProgram) (f : Rust.FnDef)
    (hf : toNative? name p = .ok f) {args vs : List (BitVec 64)}
    (h : p.eval (halves args) = some (halves vs)) : f.eval args = some vs := by
  have e := toNative?_eval name p f hf args
  rw [h] at e
  cases hv : f.eval args with
  | none => simp [hv] at e
  | some ws => simp only [hv, Option.map_some, Option.some.injEq] at e; rw [halves_inj e]

/-! ## The lowering option of the Rust target -/

/-- How the Rust target prints the 64-bit values of a pair program: as pairs of `u32` words
(the library's lowering, after its rewrites), or as `u64` values (`toNative?`). WGSL has
pairs only. -/
inductive U64Repr where
  | pairs
  | native
  deriving Repr, DecidableEq

/-- The Rust function of a pair program, printed with the representation `repr`. -/
def rustText (repr : U64Repr) (name : String) (p : ArrayProgram) : Except String String :=
  match repr with
  | .pairs => (p.rewrite.1.toRust? name).map (·.print)
  | .native => (toNative? name p).map (·.print)


/-! ## Refused function names

The function name is printed verbatim, so the checked lowerings refuse a name that is not
`Target.validName` (`Target.checkName`), before they check the program. Each `example` below
is checked by the kernel, on a program that the lowering accepts with a valid name: a name
that would end the function and start another, the empty name, two keywords and a name with
upper case letters are refused with `Target.invalidNameMessage`, and with a valid name the
checked lowering returns the unchecked one. -/

namespace NameTest

/-- The pair program of the identity on one `u64` parameter `x`. -/
private def idPairs : ArrayProgram := (⟨"f", ["x"], [], [.var "x"]⟩ : Rust.FnDef).toPairProgram

example : ["f(x: u32) -> u32 { 0 }\npub fn g", "", "fn", "loop", "CamelCase"].all (fun n =>
    (match toNative? n idPairs with
      | .error m => m == Target.invalidNameMessage
      | .ok _ => false) &&
    (match rustText .pairs n idPairs with
      | .error m => m == Target.invalidNameMessage
      | .ok _ => false) &&
    (match rustText .native n idPairs with
      | .error m => m == Target.invalidNameMessage
      | .ok _ => false)) = true := by
  decide +kernel

/-! The parameter and binding names: halves `self_hi`, `self_lo` and `type_hi`, `type_lo` are
valid names of the IR (the pair program is `ArrayProgram.checked`), but they would give a Rust
parameter `self` and a binding `type`; a parameter of halves `_hi`, `_lo` would be empty, and its
pair program is `ArrayProgram.checked` too. Both programs are refused with
`invalidLiftedNameMessage`, and so is the program with the valid parameter `x` and only the
binding `type`; the same program with `x` and `y` is accepted. -/

/-- `self ^ 1` bound to `type`, as a pair program. -/
private def keywordPairs : ArrayProgram :=
  (⟨"f", ["self"], [("type", .xor (.var "self") (.lit 1))], [.var "type"]⟩ :
    Rust.FnDef).toPairProgram

/-- `type = x ^ 1`: the parameter is valid, the binding is a keyword. -/
private def keywordLetPairs : ArrayProgram :=
  (⟨"f", ["x"], [("type", .xor (.var "x") (.lit 1))], [.var "type"]⟩ :
    Rust.FnDef).toPairProgram

/-- The identity on one `u64` parameter of the empty name, as a pair program. -/
private def emptyPairs : ArrayProgram := (⟨"f", [""], [], [.var ""]⟩ : Rust.FnDef).toPairProgram

/-- `y = x ^ 1`. -/
private def validFn : Rust.FnDef := ⟨"f", ["x"], [("y", .xor (.var "x") (.lit 1))], [.var "y"]⟩

example : keywordPairs.checked = true ∧ emptyPairs.checked = true ∧
    keywordLetPairs.checked = true ∧ idPairs.checked = true := by
  decide +kernel

example : [keywordPairs, emptyPairs, keywordLetPairs].all (fun p =>
    match toNative? "f" p with
    | .error m => m == invalidLiftedNameMessage
    | .ok _ => false) = true := by
  decide +kernel

example : (match toNative? "f" validFn.toPairProgram with
    | .ok f => f == validFn
    | .error _ => false) = true := by
  decide +kernel

end NameTest

end Evidentc.Ir.U64Native
