import DeriveRayleigh.Lower
import Evidentc.Ir.RustLower
import Evidentc.Ir.WgslLower
import Evidentc.Ir.F32Rewrite

/-!
# Lowering the f32 expression through the shared IR to the Rust and WGSL ASTs

The f32 expression becomes an `f32` program of the shared IR (`Evidentc.Ir.F32Program`)
with one `f32` parameter, no `u32` statements, and optionally one `f32` declaration for a
shared subexpression (`irProgramOf`): for the sky model, the binding of `λ`
(`skyShared`), so `wavelength_nm / 1000.0` is computed once and every occurrence reads the
declaration `lambda_um`. The shared checked lowerings (`Evidentc.Ir.F32Program.toRust?`,
`Evidentc.Ir.F32Program.toWgsl?`) turn it into `rayleigh(wavelength_nm: f32) -> f32`, with
`let lambda_um: f32 = ...;` (a `return` in WGSL). The Rust and WGSL ASTs, their semantics and
printers, the IR and the lowering proofs are in the shared library; this file holds only the
translation of this experiment's f32 expression to the IR and the proofs about it. The
shared lowering parenthesizes each operand of `*` and `/`. `x ^ 2` (`square`) becomes
`(x) * (x)`, with `x` evaluated twice unless `x` is the shared subexpression. The square of
a variable is the IR's power `x ^ 2`, and the square of `x ^ k` is `x ^ (2k)` (`squareIr`),
so `λ ^ 4` is the IR's `lambda_um ^ 4`. Its meaning is the product tree
`(lambda_um * lambda_um) * (lambda_um * lambda_um)` (`Evidentc.Ir.FExpr.pow_evalWith_powTree`,
`Evidentc.Ir.FExpr.powTree_four`), the same products as squaring twice. Before lowering, the
program goes through the exact rewrite `Evidentc.Ir.F32Program.rewrite`, which writes the
power as that tree and computes its repeated square once, as the declaration
`cse_0 = lambda_um * lambda_um`, with the result `0.00124062 / (cse_0 * cse_0)`
(`skyProgram_rewrite`): the same products, each rounded once, so the same value over every
binary32 interface (`Evidentc.Ir.F32Program.rewrite_evalWith`), with two multiplications in
the emitted text in place of three.

Every binary32 interface `ops` is a function of its operands, so computing the shared
subexpression once gives the same value as computing it at each occurrence:
`irProgramOf_evalWith` concludes the same value, the expression read over `ops`, with or
without the declaration. (Under an arithmetic that may round two occurrences of one
operation differently, as WGSL may, the declaration removes that freedom; see
`DeriveRayleigh.ErrorBound`.)

The IR's `f32` semantics is stated for every binary32 interface (`Evidentc.Binary32Ops`);
the IR's own semantics is the instance `Evidentc.Binary32.rne`, IEEE 754 binary32 with
round-to-nearest-even. `FExpr.evalF32` reads the f32 expression over the same interface.
`sky_ir_eval` proves that the IR program's value is the f32 expression read in binary32
with round-to-nearest-even; `rustFnOf_evalF32` and `wgslFnOf_evalF32` prove that the ASTs
denote the expression for every interface. `FExpr.evalF32_exact` instantiates the interface
with exact real arithmetic, which connects the ASTs to the real reading `FExpr.evalReal`
and, through `sky_lower_real`, to the derived formula (`sky_ast_exact`).
-/

namespace DeriveRayleigh

open Evidentc

/-- The f32 reading of the expression over a binary32 interface `ops`: each literal is
converted by `ops.ofDecimal`, each operation is the one of `ops`, and `square a` is
`a * a`. -/
def FExpr.evalF32 {F : Type} (ops : Binary32Ops F) (x : F) : FExpr → F
  | .input _ => x
  | .lit m e => ops.ofDecimal m e
  | .mul a b => ops.mul (a.evalF32 ops x) (b.evalF32 ops x)
  | .div a b => ops.div (a.evalF32 ops x) (b.evalF32 ops x)
  | .square a => ops.mul (a.evalF32 ops x) (a.evalF32 ops x)

/-- Exact real arithmetic in place of binary32: a literal is its decimal value, a `u32` is
its value, negation is that of `ℝ`, a square root is `Real.sqrt`, the integer part is `⌊x⌋` for
`x ≥ 0` and `⌈x⌉` otherwise (truncation toward zero), `<` is the order of `ℝ`, and nothing is
rounded; a conversion to `u32`, a bit cast and the reading of an exponent field are given no value. Not a model of `f32`; used to connect the ASTs to the real reading. -/
noncomputable def exactOps : Binary32Ops ℝ :=
  ⟨fun m e => (m : ℝ) / 10 ^ e, (· * ·), (· / ·), (· + ·), (· - ·), (- ·), fun n => (n.toNat : ℝ),
    Real.sqrt, fun x => if 0 ≤ x then (⌊x⌋ : ℝ) else (⌈x⌉ : ℝ), fun x => (⌊x⌋ : ℝ), fun _ => none,
    fun _ => none, fun _ => none,
    fun x y => decide (x < y)⟩

/-- With exact arithmetic, the f32 reading is the real reading. -/
theorem FExpr.evalF32_exact (x : ℝ) (e : FExpr) : e.evalF32 exactOps x = e.evalReal x := by
  induction e <;> simp_all [FExpr.evalF32, FExpr.evalReal, exactOps]

/-- The sky expression read over `ops`: the rounding points of the generated code, one per
literal and one per operation. -/
theorem sky_evalF32 {F : Type} (ops : Binary32Ops F) (x : F) :
    skyFinite.evalF32 ops x =
      let um := ops.div x (ops.ofDecimal 10000 1)
      let sq := ops.mul um um
      ops.div (ops.ofDecimal 124062 8) (ops.mul sq sq) := rfl

/-! ## The shared IR -/

/-- The variable `n` if `sh` chooses the name `n` for `e`, else `r`. -/
def orShared (sh : FExpr → Option String) (e : FExpr) (r : Option Ir.FExpr) : Option Ir.FExpr :=
  match sh e with
  | some n => some (.var n)
  | none => r

/-- The square of a translated operand `r`: the IR's power `x ^ 2` if `r` is the variable
`x`, `x ^ (2k)` if `r` is `x ^ k` with `1 ≤ k` and `2k ≤ 16` (the exponents that
`Evidentc.Ir.FExpr.checked` admits), else `(r) * (r)`. Each is `r * r`, rounded once
(`squareIr_evalWith`). For rayleigh, the printed code is the same as the explicit product
`(r) * (r)` (checked by `skyProgram`'s output; not proven for every `r`). -/
def squareIr : Ir.FExpr → Ir.FExpr
  | .var n => .pow n 2
  | .pow n k => if 1 ≤ k ∧ 2 * k ≤ 16 then .pow n (2 * k) else .mul (.pow n k) (.pow n k)
  | r => .mul r r

theorem squareIr_evalWith {F : Type} (ops : Binary32Ops F) (env : Ir.Env)
    (fenv : List (String × F)) (r : Ir.FExpr) (y : F) (h : r.evalWith ops env fenv = some y) :
    (squareIr r).evalWith ops env fenv = some (ops.mul y y) := by
  unfold squareIr
  split
  · simp only [Ir.FExpr.evalWith] at h ⊢
    rw [h]
    try rfl
  · rename_i n k
    split
    · next hk =>
      simp only [Ir.FExpr.evalWith] at h ⊢
      cases hl : fenv.lookup n with
      | none => rw [hl] at h; cases h
      | some v =>
        rw [hl] at h
        cases h
        obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        show some (Ir.powSq ops.mul (ops.ofDecimal 1 0) v (2 * (j + 1))) = _
        rw [show 2 * (j + 1) = 2 * j + 2 by omega, Ir.powSq_succ_succ, if_pos (by omega),
          show (2 * j + 2) / 2 = j + 1 by omega]
    · rw [Ir.FExpr.evalWith, h]
      rfl
  · rw [Ir.FExpr.evalWith, h]
    rfl

/-- The IR's `f32` expression; fails on an input not named `param`. A subexpression `e` with
`sh e = some n` becomes the variable `n` (a declaration) instead of being translated. -/
def FExpr.toIrWith (param : String) (sh : FExpr → Option String) : FExpr → Option Ir.FExpr
  | .input n => orShared sh (.input n) (if n = param then some (.var n) else none)
  | .lit m k => orShared sh (.lit m k) (some (.lit m k))
  | .mul a b => orShared sh (.mul a b)
      (do pure (.mul (← a.toIrWith param sh) (← b.toIrWith param sh)))
  | .div a b => orShared sh (.div a b)
      (do pure (.div (← a.toIrWith param sh) (← b.toIrWith param sh)))
  | .square a => orShared sh (.square a) (do
      let r ← a.toIrWith param sh
      pure (squareIr r))

/-- The translation reads the expression's value, when the `f32` environment binds `param`
to `x` and every name that `sh` chooses for a subexpression to that subexpression's value. -/
theorem FExpr.toIrWith_evalWith {F : Type} (ops : Binary32Ops F) (param : String)
    (sh : FExpr → Option String) (x : F) (fenv : List (String × F))
    (hp : fenv.lookup param = some x)
    (hsh : ∀ e n, sh e = some n → fenv.lookup n = some (e.evalF32 ops x)) :
    ∀ (e : FExpr) (r : Ir.FExpr), e.toIrWith param sh = some r →
      r.evalWith ops [] fenv = some (e.evalF32 ops x) := by
  have shared : ∀ (e : FExpr) (r : Ir.FExpr) (n : String), sh e = some n →
      some (Ir.FExpr.var n) = some r → r.evalWith ops [] fenv = some (e.evalF32 ops x) := by
    intro e r n hs h
    cases h
    exact hsh e n hs
  intro e
  induction e with
  | input n =>
    intro r h
    cases hs : sh (.input n) with
    | some m => simp only [FExpr.toIrWith, orShared, hs] at h; exact shared _ r m hs h
    | none =>
      simp only [FExpr.toIrWith, orShared, hs] at h
      by_cases hn : n = param
      · subst hn
        simp only [if_true, Option.some.injEq] at h
        subst h
        simp [Ir.FExpr.evalWith, FExpr.evalF32, hp]
      · simp [hn] at h
  | lit m k =>
    intro r h
    cases hs : sh (.lit m k) with
    | some n => simp only [FExpr.toIrWith, orShared, hs] at h; exact shared _ r n hs h
    | none =>
      simp only [FExpr.toIrWith, orShared, hs, Option.some.injEq] at h
      subst h
      rfl
  | mul a b iha ihb =>
    intro r h
    cases hs : sh (.mul a b) with
    | some n => simp only [FExpr.toIrWith, orShared, hs] at h; exact shared _ r n hs h
    | none =>
      simp only [FExpr.toIrWith, orShared, hs] at h
      cases ha : a.toIrWith param sh <;> cases hb : b.toIrWith param sh <;> simp [ha, hb] at h
      subst h
      simp [Ir.FExpr.evalWith, FExpr.evalF32, iha _ ha, ihb _ hb]
  | div a b iha ihb =>
    intro r h
    cases hs : sh (.div a b) with
    | some n => simp only [FExpr.toIrWith, orShared, hs] at h; exact shared _ r n hs h
    | none =>
      simp only [FExpr.toIrWith, orShared, hs] at h
      cases ha : a.toIrWith param sh <;> cases hb : b.toIrWith param sh <;> simp [ha, hb] at h
      subst h
      simp [Ir.FExpr.evalWith, FExpr.evalF32, iha _ ha, ihb _ hb]
  | square a iha =>
    intro r h
    cases hs : sh (.square a) with
    | some n => simp only [FExpr.toIrWith, orShared, hs] at h; exact shared _ r n hs h
    | none =>
      simp only [FExpr.toIrWith, orShared, hs] at h
      cases ha : a.toIrWith param sh <;> simp [ha] at h
      subst h
      exact squareIr_evalWith ops [] fenv _ _ (iha _ ha)

/-- The IR program `fn(param: f32) -> f32 { e }`, or, with `share = some (n, d)`,
`fn(param: f32) -> f32 { let n = d; e }` where every occurrence of `d` in `e` reads `n`, so
`d` is computed once. Fails if `n` is `param`. -/
def irProgramOf (param : String) (share : Option (String × FExpr)) (e : FExpr) :
    Option Ir.F32Program :=
  match share with
  | none => do
    let r ← e.toIrWith param fun _ => none
    pure { params := [(param, .f32)], body := [], decls := [], result := r }
  | some (n, d) =>
    if n = param then none
    else do
      let rd ← d.toIrWith param fun _ => none
      let r ← e.toIrWith param fun e' => if e' = d then some n else none
      pure { params := [(param, .f32)], body := [], decls := [(n, rd)], result := r }

/-- The IR program returns the f32 expression's value over every binary32 interface; with a
shared subexpression too, whose one value every occurrence reads. -/
theorem irProgramOf_evalWith {F : Type} (param : String) (share : Option (String × FExpr))
    (e : FExpr) (p : Ir.F32Program) (hp : irProgramOf param share e = some p)
    (ops : Binary32Ops F) (x : F) :
    p.evalWith ops [.inr x] = some (e.evalF32 ops x) := by
  have hl : [(param, x)].lookup param = some x := by simp [List.lookup]
  cases share with
  | none =>
    cases hr : e.toIrWith param (fun _ => none) <;> simp [irProgramOf, hr] at hp
    subst hp
    simp [Ir.F32Program.evalWith, Ir.bindParams, Ir.execStmts, Ir.execFDecls,
      FExpr.toIrWith_evalWith ops param _ x _ hl (fun _ _ h => by simp at h) e _ hr]
  | some nd =>
    obtain ⟨n, d⟩ := nd
    by_cases hn : n = param
    · simp [irProgramOf, hn] at hp
    · cases hd : d.toIrWith param (fun _ => none) <;>
        cases hr : e.toIrWith param (fun e' => if e' = d then some n else none) <;>
        simp [irProgramOf, hn, hd, hr] at hp
      subst hp
      have hdv := FExpr.toIrWith_evalWith ops param _ x _ hl (fun _ _ h => by simp at h) d _ hd
      have hl2 : ((n, d.evalF32 ops x) :: [(param, x)]).lookup param = some x := by
        have hb : (param == n) = false := by simp [Ne.symm hn]
        simp [List.lookup, hb]
      have hsh : ∀ e' m, (if e' = d then some n else none) = some m →
          ((n, d.evalF32 ops x) :: [(param, x)]).lookup m = some (e'.evalF32 ops x) := by
        intro e' m h
        by_cases he : e' = d
        · subst he
          simp only [if_true, Option.some.injEq] at h
          subst h
          simp [List.lookup]
        · simp [he] at h
      have hrv := FExpr.toIrWith_evalWith ops param _ x _ hl2 hsh e _ hr
      simp [Ir.F32Program.evalWith, Ir.bindParams, Ir.execStmts, Ir.execFDecls, hdv, hrv]

/-- The sky model's IR program. -/
def skyProgram : Option Ir.F32Program := irProgramOf "wavelength_nm" (some skyShared) skyFinite

/-- The sky model's IR program: `lambda_um = wavelength_nm / 1000.0` is declared once, and the
result reads it at each of the four leaves of the IR's power `lambda_um ^ 4`, the tree
`(lambda_um * lambda_um) * (lambda_um * lambda_um)`. -/
theorem skyProgram_eq : skyProgram = some
    { params := [("wavelength_nm", .f32)], body := [],
      decls := [("lambda_um", .div (.var "wavelength_nm") (.lit 10000 1))],
      result := .div (.lit 124062 8) (.pow "lambda_um" 4) } := by
  decide

/-- Claim `ir_denotes_f32_expression_rne`: the shared IR program of the sky expression, and
the program after the exact rewrites (`Evidentc.Ir.F32Program.rewrite`), which the code is
lowered from, return, under the IR's semantics (`Evidentc.Ir.F32Program.eval`, IEEE 754
binary32 with round-to-nearest-even), the f32 expression read in `Evidentc.Binary32.rne`, on
every input bit pattern. -/
theorem sky_ir_eval : ∃ p, skyProgram = some p ∧
    ∀ x : BitVec 32, p.eval [.inr x] = some (skyFinite.evalF32 Binary32.rne x) ∧
      p.rewrite.1.eval [.inr x] = some (skyFinite.evalF32 Binary32.rne x) := by
  refine ⟨_, rfl, fun x => ?_⟩
  have h := irProgramOf_evalWith "wavelength_nm" (some skyShared) skyFinite _ rfl Binary32.rne x
  exact ⟨h, by rw [Ir.F32Program.rewrite_eval]; exact h⟩

/-- The program the code is lowered from: the sky model's IR program after the exact rewrites
(`Evidentc.Ir.F32Program.rewrite`). -/
def skyEmitted : Option Ir.F32Program := skyProgram.map (·.rewrite.1)

/-- **The rewrite of the sky model's IR program**: the power `lambda_um ^ 4` is written as its
tree `(lambda_um * lambda_um) * (lambda_um * lambda_um)`, whose square is computed once, as
the declaration `cse_0`; the result is `0.00124062 / (cse_0 * cse_0)`, two products in place
of three, with the same roundings (`Evidentc.Ir.F32Program.rewrite_evalWith`). The record is
one shared subexpression, bound to `cse_0`. -/
theorem skyProgram_rewrite : skyProgram.map (·.rewrite) = some
    ({ params := [("wavelength_nm", .f32)], body := [],
       decls := [("lambda_um", .div (.var "wavelength_nm") (.lit 10000 1)),
         ("cse_0", .mul (.var "lambda_um") (.var "lambda_um"))],
       result := .div (.lit 124062 8) (.mul (.var "cse_0") (.var "cse_0")) },
      ⟨0, ["cse_0"], 0⟩) := by
  decide

/-! ## Rust -/

/-- The checked lowering through the shared IR to `pub fn name(param: f32) -> f32 { e }`, or
with `share`, `pub fn name(param: f32) -> f32 { let n: f32 = d; e }`, after the exact rewrites
of `Evidentc.Ir.F32Program.rewrite` (which may add declarations `cse_N`). -/
def rustFnOf (name param : String) (share : Option (String × FExpr)) (e : FExpr) :
    Option Rust.F32FnDef := do
  let p ← irProgramOf param share e
  match p.rewrite.1.toRust? name with
  | .ok f => some f
  | .error _ => none

/-- Claim `rust_ast_denotes_f32_expression`: whenever the checked lowering succeeds, the
Rust AST returns the f32 expression's value on every input, for every binary32 interface
`ops`. -/
theorem rustFnOf_evalF32 {F : Type} (name param : String) (share : Option (String × FExpr))
    (e : FExpr) (f : Rust.F32FnDef) (hf : rustFnOf name param share e = some f)
    (ops : Binary32Ops F) (x : F) :
    f.evalF32 ops [.inr x] = some (e.evalF32 ops x) := by
  cases hp : irProgramOf param share e with
  | none => simp [rustFnOf, hp] at hf
  | some p =>
    cases hr : p.rewrite.1.toRust? name with
    | error _ => simp [rustFnOf, hp, hr] at hf
    | ok g =>
      simp only [rustFnOf, hp, hr, Option.bind_eq_bind, Option.some_bind,
        Option.some.injEq] at hf
      subst hf
      rw [Ir.F32Program.rewrite_toRust?_eval ops name p g hr,
        irProgramOf_evalWith param share e p hp]

/-! ## WGSL -/

/-- The checked lowering through the shared IR to `fn name(param: f32) -> f32 { return e; }`,
or with `share`, `fn name(param: f32) -> f32 { let n: f32 = d; return e; }`, after the exact
rewrites of `Evidentc.Ir.F32Program.rewrite`. -/
def wgslFnOf (name param : String) (share : Option (String × FExpr)) (e : FExpr) :
    Option Wgsl.F32FnDef := do
  let p ← irProgramOf param share e
  match p.rewrite.1.toWgsl? name with
  | .ok f => some f
  | .error _ => none

/-- Claim `wgsl_ast_denotes_f32_expression`: whenever the checked lowering succeeds, the
WGSL AST returns the f32 expression's value on every input, for every binary32 interface
`ops`, and no `*` or `/` of it is a const-expression. -/
theorem wgslFnOf_evalF32 {F : Type} (name param : String) (share : Option (String × FExpr))
    (e : FExpr) (f : Wgsl.F32FnDef) (hf : wgslFnOf name param share e = some f)
    (ops : Binary32Ops F) (x : F) :
    f.evalF32 ops [.inr x] = some (e.evalF32 ops x) ∧ f.noConstArith = true := by
  cases hp : irProgramOf param share e with
  | none => simp [wgslFnOf, hp] at hf
  | some p =>
    cases hr : p.rewrite.1.toWgsl? name with
    | error _ => simp [wgslFnOf, hp, hr] at hf
    | ok g =>
      simp only [wgslFnOf, hp, hr, Option.bind_eq_bind, Option.some_bind,
        Option.some.injEq] at hf
      subst hf
      exact ⟨by rw [Ir.F32Program.rewrite_toWgsl?_eval ops name p g hr,
        irProgramOf_evalWith param share e p hp],
        Ir.F32Program.toWgsl?_noConstArith name p.rewrite.1 g hr⟩

/-! ## The sky model -/

/-- Claims `ast_exact_reading_is_derived_formula_rust` and
`ast_exact_reading_is_derived_formula_wesl`: both checked lowerings of the sky expression
succeed, and read with exact real arithmetic in place of binary32, the Rust and WGSL ASTs
return the derived formula `k / λ ^ 4` with `λ = nm / 1000` and `k = 0.00124062`. -/
theorem sky_ast_exact :
    ∃ fr fw, rustFnOf "rayleigh" "wavelength_nm" (some skyShared) skyFinite = some fr ∧
      wgslFnOf "rayleigh" "wavelength_nm" (some skyShared) skyFinite = some fw ∧
      ∀ nm : ℝ, fr.evalF32 exactOps [.inr nm] = some (skySolution.value.eval (skyEnv nm)) ∧
        fw.evalF32 exactOps [.inr nm] = some (skySolution.value.eval (skyEnv nm)) := by
  refine ⟨_, _, rfl, rfl, fun nm => ⟨?_, ?_⟩⟩
  · rw [rustFnOf_evalF32 "rayleigh" "wavelength_nm" (some skyShared) skyFinite _ rfl,
      FExpr.evalF32_exact, sky_lower_real]
  · rw [(wgslFnOf_evalF32 "rayleigh" "wavelength_nm" (some skyShared) skyFinite _ rfl exactOps
      nm).1, FExpr.evalF32_exact, sky_lower_real]

end DeriveRayleigh
