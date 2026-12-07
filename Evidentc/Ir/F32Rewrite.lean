import Evidentc.Ir.Rewrite

/-!
# Rewrites of `f32` programs that keep every bit of the result

A rewrite of an `F32Program` changes what is computed in binary32 unless it keeps every
operation and its operands: reassociating `(a + b) + c` as `a + (b + c)`, or replacing
`x / 3` by `x * (1/3)`, changes the rounding (see the negative controls at the end). The
rewrite here keeps every rounding. It is proven to return the same value over every binary32
interface (`Binary32Ops`) whose operations are functions of their operands
(`F32Program.rewrite_evalWith`), so in the IR's semantics `Binary32.rne` it returns the same
bits on every argument, NaN, infinities and signed zeros included (`F32Program.rewrite_eval`).
A NaN result in `Binary32.rne` is the model's single quiet NaN `0x7FC00000`, so nothing is
claimed about NaN payloads on a target:

* **powers as their trees** (`FExpr.expandPow`): `x ^ n` with `n ≥ 1` already means the
  product tree `FExpr.powTree x n` (`FExpr.pow_evalWith_powTree`), so it is replaced by that
  tree, with the same products, each rounded once; this exposes its repeated factors, as
  `x * x` twice in `x ^ 4 = (x * x) * (x * x)`. (`x ^ 0` is kept.)
* **shared subexpressions** (`F32Program.share`): an expression `e` that occurs in the
  result is computed once, by an `f32` declaration `t = e` appended to the declarations, and
  every occurrence of `e` in the result reads `t`. The IR evaluates a declaration once and
  every read sees that one value (`execFDecls`), and over every interface the operations are
  functions, so a value computed once equals the value computed at each occurrence. It
  applies only when the result does not mention `t` (`FExpr.mentions`, which counts the base
  of every power, `x ^ 0` included, because the semantics looks it up) and contains `e`, so
  that a result that had no value (because `e` has none) still has none
  (`FExpr.evalWith_eq_none_of_contains`). The pass (`F32Program.shareAll`) takes the first,
  outermost first, of the non-leaf subexpressions of the result that occur at least twice (so
  an expression is tried before its own subexpressions), binds it to `shareName k` (`cse_0`,
  `cse_1`, ..., as the `u32` pass does), and repeats. Unlike the `u32` pass, it does not sort
  the candidates by size. Like it, it uses no definition by well-founded recursion (such as
  `List.mergeSort`, with which `decide` did not reduce the pass on a concrete program, Lean
  v4.19.0), so `decide` proves what the pass does to a given program (as
  `skyProgram_rewrite` in `experiments/derive-rayleigh` does).

`F32Program.rewrite` expands the powers of the result, then shares, keeping each sharing only
when the program stays `F32Program.checked`; if nothing is shared, the program is returned
unchanged, so the expansion alone is never applied. It returns the record of what it applied
(`Log`, with no folded operations), which generators write into their manifests
(`F32Program.rewritesMember`). Composed with the checked lowerings, the lowered functions
return the value of the original program over every interface
(`F32Program.rewrite_toRust?_eval`, `F32Program.rewrite_toWgsl?_eval`).

Under an arithmetic that may round two occurrences of one operation differently, as WGSL
may (it fixes no rounding direction), sharing removes that freedom: every read of `t` sees
the one rounded value. Bounds proven for the expression with each occurrence rounded
independently cover the shared program; `Binary32Real.Expr.AllowedLet.subst`
(`experiments/binary32-real`) proves this for the error models used there.

**Division by a power of two** (`F32Program.rewriteDivPow2`) is a separate rewrite, applied
before those of `F32Program.rewrite`: every `x / c` whose divisor is a literal `c` of a power of
two whose reciprocal `r = 1 / c` is normal too, with both literals binary32 values exactly and
the literal of `r` at most 20 digits (`reciprocalLit?`; in a checked program `c` is then from
`2^-28` to `2^28`), becomes `x * r`. With round-to-nearest-even both round the same real number
`x / c = x * r` once, and the model gives the same bits for every `x`, NaN, infinities, signed
zeros, subnormals and results that underflow or overflow included
(`Binary32.div_eq_mul_of_isReciprocal`, from `Binary32.roundMag_mul_right`: rounding depends
only on the value of the fraction). So the rewritten program returns the same bits in
`Binary32.rne` (`F32Program.rewriteDivPow2_eval`). Unlike `F32Program.rewrite`, this is not
proven over every interface, only over those that divide by these literals as they multiply by
their reciprocals (`DivByReciprocalLit`, `F32Program.rewriteDivPow2_evalWith`): an arithmetic
with another rounding of the quotient need not. `F32Program.rewritesDivPow2Member` gives the
record a generator can write of the divisions replaced; no experiment writes it yet.

On WGSL this rewrite changes what an implementation may return, and can only narrow it (W3C
Candidate Recommendation Draft, 28 November 2026, § 15.7.4 and its table in § 15.7.4.1): `x / y`
is only required to be within 2.5 ULP of the quotient for `|y|` in `[2^-126, 2^126]`, which
contains every `c` here, while `x * y` is correctly rounded, the exact result when it is an
`f32` value and otherwise one of its two neighbours (§ 15.7.2, § 15.7.4.1). Since `r` is the exact
reciprocal and its literal is exact, `x * r` is correctly rounded from the same quotient, so it
is exact whenever the quotient is an `f32` value and otherwise within 1 ULP, among the values
that `x / c` may give. In both forms a subnormal may be flushed to zero (§ 15.7.2), an overflow
or infinity gives an indeterminate value (§ 15.7.2, § 15.7.3), and the expression may be
reassociated or fused (§ 15.7.5). This is an argument by hand, not a Lean theorem: the WGSL
semantics of `Evidentc.Target.Wgsl` is stated over an interface, not against these accuracies.

What is not here: rewrites that change the rounding, whose effect has to be stated as a
change in the error bound over ℝ (division by a constant as multiplication by its rounded
reciprocal is `Evidentc.Ir.F32DivRecip`; Horner's form and reassociation are not done); and
constant folding of `f32` (a checked program has no `f32` operation whose operands are all
literals, `FExpr.checked`).

Searched before defining: the `u32` pass (`Evidentc.Ir.Rewrite`) is over `Expr`; its lemmas
on `List.mapM` do not apply to a single `f32` result. Lean core v4.19.0 has no lemma on
`List.lookup` past a binding of another key beyond its definition, which is unfolded below.

This module depends on Lean core only.
-/

namespace Evidentc.Ir

section F32Rewrite

variable {F : Type} (ops : Binary32Ops F)

/-! ## Powers as their trees -/

/-- Every power `x ^ n` with `n ≥ 1` replaced by its product tree `FExpr.powTree x n`. -/
def FExpr.expandPow : FExpr → FExpr
  | .var n => .var n
  | .lit m e => .lit m e
  | .add a b => .add a.expandPow b.expandPow
  | .sub a b => .sub a.expandPow b.expandPow
  | .mul a b => .mul a.expandPow b.expandPow
  | .div a b => .div a.expandPow b.expandPow
  | .neg a => .neg a.expandPow
  | .ofU32 a => .ofU32 a
  | .pow x n => if 1 ≤ n then FExpr.powTree x n else .pow x n
  | .sqrt a => .sqrt a.expandPow
  | .trunc a => .trunc a.expandPow
  | .floor a => .floor a.expandPow
  | .ofBits w => .ofBits w
  | .exponentField x => .exponentField x
  | .selectLt a b t f => .selectLt a.expandPow b.expandPow t.expandPow f.expandPow

/-- Expanding the powers keeps the value over every interface, in every environment. -/
theorem FExpr.evalWith_expandPow (env : Env) (fenv : List (String × F)) :
    ∀ e : FExpr, e.expandPow.evalWith ops env fenv = e.evalWith ops env fenv
  | .var _ | .lit _ _ | .ofU32 _ | .ofBits _ | .exponentField _ => rfl
  | .add a b | .sub a b | .mul a b | .div a b => by
    simp only [FExpr.expandPow, FExpr.evalWith, FExpr.evalWith_expandPow env fenv a,
      FExpr.evalWith_expandPow env fenv b]
  | .neg a => by
    simp only [FExpr.expandPow, FExpr.evalWith, FExpr.evalWith_expandPow env fenv a]
  | .pow x n => by
    simp only [FExpr.expandPow]
    split
    · next h => exact (FExpr.pow_evalWith_powTree ops env fenv x n h).symm
    · rfl
  | .sqrt a => by
    simp only [FExpr.expandPow, FExpr.evalWith, FExpr.evalWith_expandPow env fenv a]
  | .trunc a => by
    simp only [FExpr.expandPow, FExpr.evalWith, FExpr.evalWith_expandPow env fenv a]
  | .floor a => by
    simp only [FExpr.expandPow, FExpr.evalWith, FExpr.evalWith_expandPow env fenv a]
  | .selectLt a b t f => by
    simp only [FExpr.expandPow, FExpr.evalWith, FExpr.evalWith_expandPow env fenv a,
      FExpr.evalWith_expandPow env fenv b, FExpr.evalWith_expandPow env fenv t,
      FExpr.evalWith_expandPow env fenv f]

/-! ## Occurrences and replacement -/

/-- The expression reads the `f32` name `n`: as a variable, as the base of a power (also
`x ^ 0`, whose value the semantics gives only when `x` is bound), or in a word. -/
def FExpr.mentions (n : String) : FExpr → Bool
  | .var m | .pow m _ | .exponentField m => m == n
  | .lit _ _ | .ofU32 _ => false
  | .add a b | .sub a b | .mul a b | .div a b => a.mentions n || b.mentions n
  | .neg a | .sqrt a | .trunc a | .floor a => a.mentions n
  | .ofBits w => w.reads n
  | .selectLt a b t f => a.mentions n || b.mentions n || t.mentions n || f.mentions n

/-- `r` is `e` or has `e` as a subexpression. -/
def FExpr.contains (r e : FExpr) : Bool :=
  match r with
  | .add a b => .add a b == e || a.contains e || b.contains e
  | .sub a b => .sub a b == e || a.contains e || b.contains e
  | .mul a b => .mul a b == e || a.contains e || b.contains e
  | .div a b => .div a b == e || a.contains e || b.contains e
  | .neg a => .neg a == e || a.contains e
  | .sqrt a => .sqrt a == e || a.contains e
  | .trunc a => .trunc a == e || a.contains e
  | .floor a => .floor a == e || a.contains e
  | .selectLt a b t f =>
    .selectLt a b t f == e || a.contains e || b.contains e || t.contains e || f.contains e
  | r => r == e

/-- Every occurrence of `e` in an expression, outermost first, replaced by `x`. -/
def FExpr.replace (r e x : FExpr) : FExpr :=
  if r = e then x
  else match r with
    | .add a b => .add (a.replace e x) (b.replace e x)
    | .sub a b => .sub (a.replace e x) (b.replace e x)
    | .mul a b => .mul (a.replace e x) (b.replace e x)
    | .div a b => .div (a.replace e x) (b.replace e x)
    | .neg a => .neg (a.replace e x)
    | .sqrt a => .sqrt (a.replace e x)
    | .trunc a => .trunc (a.replace e x)
    | .floor a => .floor (a.replace e x)
    | .selectLt a b t f => .selectLt (a.replace e x) (b.replace e x) (t.replace e x) (f.replace e x)
    | r => r

/-- The non-leaf subexpressions of an expression (the expression itself included), outermost
first: operations, square roots, truncations, conversions, powers, bit casts and choices. -/
def FExpr.subterms : FExpr → List FExpr
  | .var _ | .lit _ _ => []
  | .ofU32 a => [.ofU32 a]
  | .ofBits w => [.ofBits w]
  | .exponentField x => [.exponentField x]
  | .pow x n => [.pow x n]
  | .add a b => .add a b :: (a.subterms ++ b.subterms)
  | .sub a b => .sub a b :: (a.subterms ++ b.subterms)
  | .mul a b => .mul a b :: (a.subterms ++ b.subterms)
  | .div a b => .div a b :: (a.subterms ++ b.subterms)
  | .neg a => .neg a :: a.subterms
  | .sqrt a => .sqrt a :: a.subterms
  | .trunc a => .trunc a :: a.subterms
  | .floor a => .floor a :: a.subterms
  | .selectLt a b t f => .selectLt a b t f :: (a.subterms ++ b.subterms ++ t.subterms ++ f.subterms)

theorem fenvLookup_cons_ne {α : Type} {n t : String} {v : α} {l : List (String × α)} (h : n ≠ t) :
    ((t, v) :: l).lookup n = l.lookup n := by
  have : (n == t) = false := by simp [h]
  simp [List.lookup, this]

/-- A binding of a name that the word does not read changes nothing. -/
theorem FWord.evalWith_cons_of_not_reads {t : String} {v : F} (fenv : List (String × F)) :
    ∀ w : FWord, w.reads t = false → w.evalWith ops ((t, v) :: fenv) = w.evalWith ops fenv
  | .ofF32 n, h => by
    have hne : n ≠ t := fun h' => by simp [FWord.reads, h'] at h
    simp only [FWord.evalWith, fenvLookup_cons_ne hne]
  | .shl w _, h => by
    simp only [FWord.reads] at h
    simp only [FWord.evalWith, FWord.evalWith_cons_of_not_reads fenv w h]

/-- A binding of a name that the expression does not mention changes nothing. -/
theorem FExpr.evalWith_cons_of_not_mentions {t : String} {v : F} (env : Env)
    (fenv : List (String × F)) :
    ∀ r : FExpr, r.mentions t = false → r.evalWith ops env ((t, v) :: fenv) = r.evalWith ops env fenv
  | .var n, h | .pow n _, h | .exponentField n, h => by
    have hne : n ≠ t := fun h' => by simp [FExpr.mentions, h'] at h
    simp only [FExpr.evalWith, fenvLookup_cons_ne hne]
  | .lit _ _, _ | .ofU32 _, _ => rfl
  | .add a b, h | .sub a b, h | .mul a b, h | .div a b, h => by
    simp only [FExpr.mentions, Bool.or_eq_false_iff] at h
    simp only [FExpr.evalWith, FExpr.evalWith_cons_of_not_mentions env fenv a h.1,
      FExpr.evalWith_cons_of_not_mentions env fenv b h.2]
  | .neg a, h | .sqrt a, h | .trunc a, h | .floor a, h => by
    simp only [FExpr.mentions] at h
    simp only [FExpr.evalWith, FExpr.evalWith_cons_of_not_mentions env fenv a h]
  | .ofBits w, h => by
    simp only [FExpr.mentions] at h
    simp only [FExpr.evalWith, FWord.evalWith_cons_of_not_reads ops fenv w h]
  | .selectLt a b t' f, h => by
    simp only [FExpr.mentions, Bool.or_eq_false_iff] at h
    simp only [FExpr.evalWith, FExpr.evalWith_cons_of_not_mentions env fenv a h.1.1.1,
      FExpr.evalWith_cons_of_not_mentions env fenv b h.1.1.2,
      FExpr.evalWith_cons_of_not_mentions env fenv t' h.1.2,
      FExpr.evalWith_cons_of_not_mentions env fenv f h.2]

/-- Where `e` has the value `v`, replacing `e` by a variable `t` bound to `v` keeps the value
of an expression that does not mention `t`. -/
theorem FExpr.evalWith_replace {e : FExpr} {t : String} {v : F} (env : Env)
    (fenv : List (String × F)) (he : e.evalWith ops env fenv = some v) :
    ∀ r : FExpr, r.mentions t = false →
      (r.replace e (.var t)).evalWith ops env ((t, v) :: fenv) = r.evalWith ops env fenv := by
  intro r
  induction r with
  | add a b iha ihb | sub a b iha ihb | mul a b iha ihb | div a b iha ihb =>
    intro hr
    unfold FExpr.replace
    split
    · next h => rw [h, he]; simp [FExpr.evalWith, List.lookup]
    · simp only [FExpr.mentions, Bool.or_eq_false_iff] at hr
      simp only [FExpr.evalWith, iha hr.1, ihb hr.2]
  | neg a iha | sqrt a iha | trunc a iha | floor a iha =>
    intro hr
    unfold FExpr.replace
    split
    · next h => rw [h, he]; simp [FExpr.evalWith, List.lookup]
    · simp only [FExpr.mentions] at hr
      simp only [FExpr.evalWith, iha hr]
  | selectLt a b t' f iha ihb iht ihf =>
    intro hr
    unfold FExpr.replace
    split
    · next h => rw [h, he]; simp [FExpr.evalWith, List.lookup]
    · simp only [FExpr.mentions, Bool.or_eq_false_iff] at hr
      simp only [FExpr.evalWith, iha hr.1.1.1, ihb hr.1.1.2, iht hr.1.2, ihf hr.2]
  | var n | lit n _ | ofU32 n | pow n _ | ofBits n | exponentField n =>
    intro hr
    unfold FExpr.replace
    split
    · next h => rw [h, he]; simp [FExpr.evalWith, List.lookup]
    · exact FExpr.evalWith_cons_of_not_mentions ops env fenv _ hr

/-- Where `e` has no value, neither has an expression that contains it: every operand of
every operation is evaluated. -/
theorem FExpr.evalWith_eq_none_of_contains {e : FExpr} {env : Env} {fenv : List (String × F)}
    (he : e.evalWith ops env fenv = none) :
    ∀ r : FExpr, r.contains e = true → r.evalWith ops env fenv = none := by
  intro r
  induction r with
  | add a b iha ihb | sub a b iha ihb | mul a b iha ihb | div a b iha ihb =>
    intro hr
    simp only [FExpr.contains, Bool.or_eq_true, beq_iff_eq] at hr
    rcases hr with (h | h) | h
    · rw [h, he]
    · simp [FExpr.evalWith, iha h]
    · cases a.evalWith ops env fenv <;> simp [FExpr.evalWith, ihb h, *]
  | neg a iha | sqrt a iha | trunc a iha | floor a iha =>
    intro hr
    simp only [FExpr.contains, Bool.or_eq_true, beq_iff_eq] at hr
    rcases hr with h | h
    · rw [h, he]
    · simp [FExpr.evalWith, iha h]
  | selectLt a b t' f iha ihb iht ihf =>
    intro hr
    simp only [FExpr.contains, Bool.or_eq_true, beq_iff_eq] at hr
    rcases hr with (((h | h) | h) | h) | h
    · rw [h, he]
    · simp [FExpr.evalWith, iha h]
    · cases a.evalWith ops env fenv <;> simp [FExpr.evalWith, ihb h, *]
    · cases a.evalWith ops env fenv <;> cases b.evalWith ops env fenv <;>
        simp [FExpr.evalWith, iht h, *]
    · cases a.evalWith ops env fenv <;> cases b.evalWith ops env fenv <;>
        cases t'.evalWith ops env fenv <;> simp [FExpr.evalWith, ihf h, *]
  | var n | lit n _ | ofU32 n | pow n _ | ofBits n | exponentField n =>
    intro hr
    simp only [FExpr.contains, beq_iff_eq] at hr
    rw [hr, he]

/-! ## Sharing a subexpression of the result -/

/-- Running the declarations followed by one more. -/
theorem execFDecls_append_one (env : Env) (t : String) (e : FExpr) :
    ∀ (ds : List (String × FExpr)) (fenv : List (String × F)),
      execFDecls ops env (ds ++ [(t, e)]) fenv =
        (execFDecls ops env ds fenv).bind fun f => (e.evalWith ops env f).map fun v => (t, v) :: f
  | [], fenv => by
    simp only [List.nil_append, execFDecls, Option.some_bind]
    cases e.evalWith ops env fenv <;> rfl
  | (n, d) :: ds, fenv => by
    simp only [List.cons_append, execFDecls]
    cases d.evalWith ops env fenv with
    | none => rfl
    | some y => exact execFDecls_append_one env t e ds _

/-- Declaring `t = e` after the declarations, then evaluating the result with `e` replaced by
`t`, gives the value of the result, provided that it does not mention `t` and contains `e`. -/
theorem execFDecls_share (env : Env) (e r : FExpr) (t : String) (ds : List (String × FExpr))
    (fenv : List (String × F)) (hm : r.mentions t = false) (hc : r.contains e = true) :
    (execFDecls ops env (ds ++ [(t, e)]) fenv).bind
        (fun f => (r.replace e (.var t)).evalWith ops env f) =
      (execFDecls ops env ds fenv).bind fun f => r.evalWith ops env f := by
  rw [execFDecls_append_one]
  cases execFDecls ops env ds fenv with
  | none => rfl
  | some f =>
    simp only [Option.some_bind]
    cases hv : e.evalWith ops env f with
    | none => simp [FExpr.evalWith_eq_none_of_contains ops hv r hc]
    | some v => simpa using FExpr.evalWith_replace ops env f hv r hm

/-- `e` computed once, by an `f32` declaration `t = e` after the declarations, and read by
the result in place of `e`, if the result does not mention `t` and contains `e`; the program
unchanged otherwise. -/
def F32Program.share (p : F32Program) (e : FExpr) (t : String) : F32Program :=
  if !p.result.mentions t && p.result.contains e then
    { p with decls := p.decls ++ [(t, e)], result := p.result.replace e (.var t) }
  else p

/-- The value of a program depends on its declarations and result only through
`execFDecls` followed by the result. -/
theorem F32Program.evalWith_congr (p q : F32Program) (hp : q.params = p.params)
    (hb : q.body = p.body)
    (h : ∀ env fenv, (execFDecls ops env q.decls fenv).bind (q.result.evalWith ops env) =
      (execFDecls ops env p.decls fenv).bind (p.result.evalWith ops env))
    (args : List (BitVec 32 ⊕ F)) : q.evalWith ops args = p.evalWith ops args := by
  simp only [F32Program.evalWith, hp, hb]
  split
  · cases bindParams p.params args with
    | none => rfl
    | some ef =>
      obtain ⟨env, fenv⟩ := ef
      simp only [Option.bind_eq_bind, Option.some_bind]
      cases execStmts env p.body with
      | none => rfl
      | some env' => exact h env' fenv
  · rfl

theorem F32Program.evalWith_share (p : F32Program) (e : FExpr) (t : String)
    (args : List (BitVec 32 ⊕ F)) : (p.share e t).evalWith ops args = p.evalWith ops args := by
  unfold F32Program.share
  split
  · next h =>
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    exact F32Program.evalWith_congr ops p
      { p with decls := p.decls ++ [(t, e)], result := p.result.replace e (.var t) } rfl rfl
      (fun env fenv => execFDecls_share ops env e p.result t p.decls fenv h.1 h.2) args
  · rfl

/-- The non-leaf subexpressions of `r` that occur at least twice in it, outermost first (with
repeats; the pass takes the first that it can share). -/
def f32ShareCandidates (r : FExpr) : List FExpr :=
  let all := r.subterms
  all.filter fun e => 2 ≤ all.count e

/-- Repeatedly share the first candidate whose sharing gives a checked program, binding the
names `shareName k`, `shareName (k + 1)`, ...; at most `fuel` times. Returns the program and
the names bound, in order. -/
def F32Program.shareAll (p : F32Program) (k : Nat) : Nat → F32Program × List String
  | 0 => (p, [])
  | fuel + 1 =>
    let t := shareName k
    match (f32ShareCandidates p.result).find? (fun e => (p.share e t).checked && p.share e t != p) with
    | some e =>
      let r := (p.share e t).shareAll (k + 1) fuel
      (r.1, t :: r.2)
    | none => (p, [])

theorem F32Program.evalWith_shareAll (args : List (BitVec 32 ⊕ F)) :
    ∀ (fuel : Nat) (p : F32Program) (k : Nat),
      (p.shareAll k fuel).1.evalWith ops args = p.evalWith ops args
  | 0, _, _ => rfl
  | fuel + 1, p, k => by
    simp only [F32Program.shareAll]
    split
    · next e _ => rw [F32Program.evalWith_shareAll args fuel, F32Program.evalWith_share]
    · rfl

/-- When a sharing was applied, the program is checked: each one is kept only then. -/
theorem F32Program.checked_shareAll :
    ∀ (fuel : Nat) (p : F32Program) (k : Nat),
      (p.shareAll k fuel).2 ≠ [] → (p.shareAll k fuel).1.checked = true
  | 0, _, _, h => absurd rfl h
  | fuel + 1, p, k, _ => by
    simp only [F32Program.shareAll]
    split
    · next e he =>
      have hc := List.find?_some he
      simp only [Bool.and_eq_true] at hc
      by_cases hn : ((p.share e (shareName k)).shareAll (k + 1) fuel).2 = []
      · cases fuel with
        | zero => exact hc.1
        | succ fuel' =>
          simp only [F32Program.shareAll] at hn ⊢
          split
          · next e' he' => simp [F32Program.shareAll, he'] at hn
          · exact hc.1
      · exact F32Program.checked_shareAll fuel _ _ hn
    · next h => simp_all [F32Program.shareAll]

/-! ## The rewrite and its record -/

/-- The rewrite and its record, computed together: the powers of the result expanded, then
shared subexpressions (`shareAll`, bounded by the number of non-leaf subexpressions of the
result, which each sharing decreases). If nothing is shared, the program unchanged and an
empty record. Use `F32Program.rewrite`. -/
def F32Program.rewriteCore (p : F32Program) : F32Program × Log :=
  let q := { p with result := p.result.expandPow }
  let r := q.shareAll 0 q.result.subterms.length
  if r.2 = [] then (p, {}) else (r.1, ⟨0, r.2, 0⟩)

/-- The rewritten program (`rewriteCore`), as a definition of its own: see `rewrite`. -/
def F32Program.rewritten (p : F32Program) : F32Program := p.rewriteCore.1

/-- The rewrite (`rewriteCore`): the rewritten program and the record of what it applied. As
for `ArrayProgram.rewrite`, the first component is the constant `p.rewritten`, so that a
program named by `def q := p.rewrite.1` unfolds to `p.rewrite.1` in a few steps, and the
kernel checks a theorem about `q` proven by `rewrite_checked` or `rewrite_evalWith` without
evaluating the rewrite (`sumOfPowersRewritten_checked`). -/
def F32Program.rewrite (p : F32Program) : F32Program × Log :=
  (p.rewritten, p.rewriteCore.2)

/-- **The rewritten program returns what the program returns**, over every binary32
interface and on every list of arguments. -/
theorem F32Program.rewrite_evalWith (p : F32Program) (args : List (BitVec 32 ⊕ F)) :
    p.rewrite.1.evalWith ops args = p.evalWith ops args := by
  simp only [F32Program.rewrite, F32Program.rewritten, F32Program.rewriteCore]
  split
  · rfl
  · rw [F32Program.evalWith_shareAll]
    exact F32Program.evalWith_congr ops p { p with result := p.result.expandPow } rfl rfl
      (fun env fenv => by
        cases execFDecls ops env p.decls fenv with
        | none => rfl
        | some f => exact FExpr.evalWith_expandPow ops env f p.result) args

/-- **The rewrite keeps every bit**: in the IR's semantics, IEEE 754 binary32 with
round-to-nearest-even (`Binary32.rne`), the rewritten program returns the same bits on every
list of arguments, including NaN, infinities and signed zeros. NaN results are the model's
single quiet NaN, so this says nothing about NaN payloads on a target. -/
theorem F32Program.rewrite_eval (p : F32Program) (args : List (BitVec 32 ⊕ BitVec 32)) :
    p.rewrite.1.eval args = p.eval args :=
  F32Program.rewrite_evalWith Binary32.rne p args

/-- A checked program stays checked. -/
theorem F32Program.rewrite_checked (p : F32Program) (h : p.checked = true) :
    p.rewrite.1.checked = true := by
  simp only [F32Program.rewrite, F32Program.rewritten, F32Program.rewriteCore]
  split
  · exact h
  · next hn => exact F32Program.checked_shareAll _ _ _ hn

/-- Composed with the checked lowering: the Rust function lowered from the rewritten program
returns what the original program returns, over every binary32 interface. -/
theorem F32Program.rewrite_toRust?_eval (name : String) (p : F32Program) (f : Rust.F32FnDef)
    (hf : p.rewrite.1.toRust? name = .ok f) (args : List (BitVec 32 ⊕ F)) :
    f.evalF32 ops args = p.evalWith ops args := by
  rw [Ir.F32Program.toRust?_eval ops name _ f hf, F32Program.rewrite_evalWith]

/-- Composed with the checked lowering: the WGSL function lowered from the rewritten program
returns what the original program returns, over every binary32 interface. -/
theorem F32Program.rewrite_toWgsl?_eval (name : String) (p : F32Program) (f : Wgsl.F32FnDef)
    (hf : p.rewrite.1.toWgsl? name = .ok f) (args : List (BitVec 32 ⊕ F)) :
    f.evalF32 ops args = p.evalWith ops args := by
  rw [Ir.F32Program.toWgsl?_eval ops name _ f hf, F32Program.rewrite_evalWith]

end F32Rewrite

/-! ## Division by a power of two as multiplication by its reciprocal

Unlike the rewrites above, this one is not proven over every interface: an interface may round
`x / c` and `x * (1 / c)` differently. It is proven over every interface on which dividing by
the literals that it rewrites is multiplying by their reciprocal literals
(`DivByReciprocalLit`), and `Binary32.rne` is one (`rne_divByReciprocalLit`,
from `Binary32.div_eq_mul_of_isReciprocal`). -/

/-- A decimal literal for the reciprocal of the value of `m / 10 ^ e` in `Binary32.rne`, if
that value is a power of two `2^k` (biased exponent `k + 127`): `5^k / 10^k` for `k ≥ 0`,
`2^-k` for `k < 0`. Only a candidate: `reciprocalLit?` checks it. -/
def reciprocalCandidate (m e : Nat) : Nat × Nat :=
  let E := Binary32.expField (Binary32.ofDecimal m e)
  if 127 ≤ E then (5 ^ (E - 127), E - 127) else (2 ^ (127 - E), 0)

/-- The literal `reciprocalCandidate m e`, kept only when both literals are binary32 values
exactly (`Binary32.ofDecimalExact`), the reciprocal literal is `Binary32.literalOk` (at most 20
digits, so from `2^-28` to `2^66`), and the two values are reciprocals
(`Binary32.isReciprocal`, which asks both to be normal). The proofs rest on this check only,
not on how the candidate is computed. -/
def reciprocalLit? (m e : Nat) : Option (Nat × Nat) :=
  let r := reciprocalCandidate m e
  if Binary32.ofDecimalExact m e && Binary32.ofDecimalExact r.1 r.2 &&
      Binary32.literalOk r.1 r.2 &&
      Binary32.isReciprocal (Binary32.ofDecimal m e) (Binary32.ofDecimal r.1 r.2) then some r
  else none

#guard reciprocalLit? 8 0 = some (125, 3)
#guard reciprocalLit? 5 1 = some (2, 0)
#guard reciprocalLit? 25 2 = some (4, 0)
#guard reciprocalLit? 1 0 = some (1, 0)
#guard reciprocalLit? 3 0 = none
#guard reciprocalLit? 10000 1 = none
-- `2^29` has the reciprocal `5^29 / 10^29`, whose 21 digits are more than a literal may have.
#guard reciprocalLit? (2 ^ 28) 0 = some (5 ^ 28, 28)
#guard reciprocalLit? (2 ^ 29) 0 = none

/-- The interface divides by every literal that `reciprocalLit?` rewrites as it multiplies by
the reciprocal literal. -/
def DivByReciprocalLit {F : Type} (ops : Binary32Ops F) : Prop :=
  ∀ m e m' e', reciprocalLit? m e = some (m', e') →
    ∀ x, ops.div x (ops.ofDecimal m e) = ops.mul x (ops.ofDecimal m' e')

/-- IEEE 754 binary32 with round-to-nearest-even divides by a power of two as it multiplies by
the reciprocal (`Binary32.div_eq_mul_of_isReciprocal`). -/
theorem rne_divByReciprocalLit : DivByReciprocalLit Binary32.rne := by
  intro m e m' e' h x
  simp only [reciprocalLit?] at h
  generalize reciprocalCandidate m e = r at h
  by_cases hc : Binary32.isReciprocal (Binary32.ofDecimal m e) (Binary32.ofDecimal r.1 r.2) = true
  · have hx := Binary32.div_eq_mul_of_isReciprocal hc x
    split at h
    · cases h; exact hx
    · cases h
  · simp [hc] at h

/-- The reciprocal literal of an expression that is a literal `reciprocalLit?` rewrites. -/
def FExpr.reciprocalLit? : FExpr → Option (Nat × Nat)
  | .lit m e => Ir.reciprocalLit? m e
  | _ => none

theorem FExpr.reciprocalLit?_some {b : FExpr} {r : Nat × Nat} (h : b.reciprocalLit? = some r) :
    ∃ m e, b = .lit m e ∧ Ir.reciprocalLit? m e = some r := by
  cases b with
  | lit m e => exact ⟨m, e, rfl, h⟩
  | _ => cases h

/-- Every `a / c` whose divisor `c` is a literal of a power of two with a reciprocal literal
(`reciprocalLit?`) replaced by `a * r`, `r` the reciprocal literal. -/
def FExpr.divPow2 : FExpr → FExpr
  | .var n => .var n
  | .lit m e => .lit m e
  | .add a b => .add a.divPow2 b.divPow2
  | .sub a b => .sub a.divPow2 b.divPow2
  | .mul a b => .mul a.divPow2 b.divPow2
  | .div a b => match b.reciprocalLit? with
    | some (m, e) => .mul a.divPow2 (.lit m e)
    | none => .div a.divPow2 b.divPow2
  | .neg a => .neg a.divPow2
  | .ofU32 a => .ofU32 a
  | .pow x n => .pow x n
  | .sqrt a => .sqrt a.divPow2
  | .trunc a => .trunc a.divPow2
  | .floor a => .floor a.divPow2
  | .ofBits w => .ofBits w
  | .exponentField x => .exponentField x
  | .selectLt a b t f => .selectLt a.divPow2 b.divPow2 t.divPow2 f.divPow2

/-- The number of divisions that `divPow2` replaces. -/
def FExpr.divPow2Count : FExpr → Nat
  | .add a b | .sub a b | .mul a b => a.divPow2Count + b.divPow2Count
  | .div a b => a.divPow2Count + (match b.reciprocalLit? with
    | some _ => 1
    | none => b.divPow2Count)
  | .neg a | .sqrt a | .trunc a | .floor a => a.divPow2Count
  | .selectLt a b t f => a.divPow2Count + b.divPow2Count + t.divPow2Count + f.divPow2Count
  | _ => 0

section DivPow2

variable {F : Type} (ops : Binary32Ops F)

/-- Replacing the divisions keeps the value, in every environment, over every interface that
divides by these literals as it multiplies by their reciprocals. -/
theorem FExpr.evalWith_divPow2 (h : DivByReciprocalLit ops) (env : Env)
    (fenv : List (String × F)) : ∀ e : FExpr, e.divPow2.evalWith ops env fenv = e.evalWith ops env fenv
  | .var _ | .lit _ _ | .ofU32 _ | .ofBits _ | .pow _ _ | .exponentField _ => rfl
  | .add a b | .sub a b | .mul a b => by
    simp only [FExpr.divPow2, FExpr.evalWith, FExpr.evalWith_divPow2 h env fenv a,
      FExpr.evalWith_divPow2 h env fenv b]
  | .div a b => by
    simp only [FExpr.divPow2]
    split
    · next m e hb =>
      obtain ⟨m₀, e₀, rfl, hr⟩ := FExpr.reciprocalLit?_some hb
      simp only [FExpr.evalWith, FExpr.evalWith_divPow2 h env fenv a]
      cases a.evalWith ops env fenv <;> simp [h m₀ e₀ m e hr]
    · simp only [FExpr.evalWith, FExpr.evalWith_divPow2 h env fenv a,
        FExpr.evalWith_divPow2 h env fenv b]
  | .neg a => by
    simp only [FExpr.divPow2, FExpr.evalWith, FExpr.evalWith_divPow2 h env fenv a]
  | .sqrt a => by
    simp only [FExpr.divPow2, FExpr.evalWith, FExpr.evalWith_divPow2 h env fenv a]
  | .trunc a => by
    simp only [FExpr.divPow2, FExpr.evalWith, FExpr.evalWith_divPow2 h env fenv a]
  | .floor a => by
    simp only [FExpr.divPow2, FExpr.evalWith, FExpr.evalWith_divPow2 h env fenv a]
  | .selectLt a b t f => by
    simp only [FExpr.divPow2, FExpr.evalWith, FExpr.evalWith_divPow2 h env fenv a,
      FExpr.evalWith_divPow2 h env fenv b, FExpr.evalWith_divPow2 h env fenv t,
      FExpr.evalWith_divPow2 h env fenv f]

/-- The declarations with their divisions replaced. -/
def divPow2Decls : List (String × FExpr) → List (String × FExpr)
  | [] => []
  | (n, e) :: ds => (n, e.divPow2) :: divPow2Decls ds

theorem execFDecls_divPow2Decls (h : DivByReciprocalLit ops) (env : Env) :
    ∀ (ds : List (String × FExpr)) (fenv : List (String × F)),
      execFDecls ops env (divPow2Decls ds) fenv = execFDecls ops env ds fenv
  | [], _ => rfl
  | (n, e) :: ds, fenv => by
    simp only [divPow2Decls, execFDecls, FExpr.evalWith_divPow2 ops h env fenv e]
    cases e.evalWith ops env fenv with
    | none => rfl
    | some v => exact execFDecls_divPow2Decls h env ds _

end DivPow2

/-- The program with the divisions of its declarations and result replaced (`FExpr.divPow2`). -/
def F32Program.divPow2 (p : F32Program) : F32Program :=
  { p with decls := divPow2Decls p.decls, result := p.result.divPow2 }

/-- The number of divisions that `F32Program.divPow2` replaces. -/
def F32Program.divPow2Count (p : F32Program) : Nat :=
  (p.decls.map (·.2.divPow2Count)).sum + p.result.divPow2Count

theorem F32Program.evalWith_divPow2 {F : Type} (ops : Binary32Ops F) (h : DivByReciprocalLit ops)
    (p : F32Program) (args : List (BitVec 32 ⊕ F)) :
    p.divPow2.evalWith ops args = p.evalWith ops args :=
  F32Program.evalWith_congr ops p p.divPow2 rfl rfl (fun env fenv => by
    simp only [F32Program.divPow2, execFDecls_divPow2Decls ops h env]
    cases execFDecls ops env p.decls fenv with
    | none => rfl
    | some f => exact FExpr.evalWith_divPow2 ops h env f p.result) args

/-! ## The rewrite with division by powers of two -/

/-- `F32Program.rewriteCore` after the division by powers of two, which is applied when it
replaces a division and the program it gives is checked. Returns the rewritten program, the
record of `rewriteCore`, and the number of divisions replaced. Use
`F32Program.rewriteDivPow2`. -/
def F32Program.rewriteDivPow2Core (p : F32Program) : F32Program × Log × Nat :=
  let apply := 0 < p.divPow2Count && p.divPow2.checked
  let q := if apply then p.divPow2 else p
  let r := q.rewriteCore
  (r.1, r.2, if apply then p.divPow2Count else 0)

/-- The rewritten program (`rewriteDivPow2Core`), as a definition of its own (see
`F32Program.rewrite`). -/
def F32Program.rewrittenDivPow2 (p : F32Program) : F32Program := p.rewriteDivPow2Core.1

/-- The rewrite of `F32Program.rewrite` preceded by the division by powers of two
(`rewriteDivPow2Core`): the rewritten program, a constant applied to `p`, the record of the
sharing, and the number of divisions replaced. -/
def F32Program.rewriteDivPow2 (p : F32Program) : F32Program × Log × Nat :=
  (p.rewrittenDivPow2, p.rewriteDivPow2Core.2)

/-- The rewritten program returns what the program returns, on every list of arguments, over
every binary32 interface that divides by the rewritten literals as it multiplies by their
reciprocals. -/
theorem F32Program.rewriteDivPow2_evalWith {F : Type} (ops : Binary32Ops F)
    (h : DivByReciprocalLit ops) (p : F32Program) (args : List (BitVec 32 ⊕ F)) :
    p.rewriteDivPow2.1.evalWith ops args = p.evalWith ops args := by
  simp only [F32Program.rewriteDivPow2, F32Program.rewrittenDivPow2,
    F32Program.rewriteDivPow2Core]
  have hr : ∀ q : F32Program, q.rewriteCore.1.evalWith ops args = q.evalWith ops args :=
    fun q => F32Program.rewrite_evalWith ops q args
  split
  · rw [hr, F32Program.evalWith_divPow2 ops h]
  · rw [hr]

/-- **Division by a power of two keeps every bit**: in the IR's semantics, IEEE 754 binary32
with round-to-nearest-even (`Binary32.rne`), the rewritten program returns the same bits on
every list of arguments, NaN, infinities, signed zeros, subnormals and results that underflow or
overflow included. NaN results are the model's single quiet NaN. -/
theorem F32Program.rewriteDivPow2_eval (p : F32Program) (args : List (BitVec 32 ⊕ BitVec 32)) :
    p.rewriteDivPow2.1.eval args = p.eval args :=
  F32Program.rewriteDivPow2_evalWith Binary32.rne rne_divByReciprocalLit p args

/-- A checked program stays checked. -/
theorem F32Program.rewriteDivPow2_checked (p : F32Program) (h : p.checked = true) :
    p.rewriteDivPow2.1.checked = true := by
  simp only [F32Program.rewriteDivPow2, F32Program.rewrittenDivPow2,
    F32Program.rewriteDivPow2Core]
  have hr : ∀ q : F32Program, q.checked = true → q.rewriteCore.1.checked = true :=
    fun q hq => F32Program.rewrite_checked q hq
  split
  · next ha =>
    simp only [Bool.and_eq_true] at ha
    exact hr _ ha.2
  · exact hr _ h

/-- Composed with the checked lowering: the Rust function lowered from the rewritten program
returns what the original program returns, over every interface of `rewriteDivPow2_evalWith`. -/
theorem F32Program.rewriteDivPow2_toRust?_eval {F : Type} (ops : Binary32Ops F)
    (h : DivByReciprocalLit ops) (name : String) (p : F32Program) (f : Rust.F32FnDef)
    (hf : p.rewriteDivPow2.1.toRust? name = .ok f) (args : List (BitVec 32 ⊕ F)) :
    f.evalF32 ops args = p.evalWith ops args := by
  rw [Ir.F32Program.toRust?_eval ops name _ f hf, F32Program.rewriteDivPow2_evalWith ops h]

/-- Composed with the checked lowering: the WGSL function lowered from the rewritten program
returns what the original program returns, over every interface of `rewriteDivPow2_evalWith`
(of which `Binary32.rne` is one; a WGSL implementation is not: see the module documentation). -/
theorem F32Program.rewriteDivPow2_toWgsl?_eval {F : Type} (ops : Binary32Ops F)
    (h : DivByReciprocalLit ops) (name : String) (p : F32Program) (f : Wgsl.F32FnDef)
    (hf : p.rewriteDivPow2.1.toWgsl? name = .ok f) (args : List (BitVec 32 ⊕ F)) :
    f.evalF32 ops args = p.evalWith ops args := by
  rw [Ir.F32Program.toWgsl?_eval ops name _ f hf, F32Program.rewriteDivPow2_evalWith ops h]

/-- The record of one `f32` function as an inline object: as for `u32` (`Log.json`), and
`rounding`, which is `unchanged` for every rewrite of this module. -/
def F32Program.logJson (l : Log) : String :=
  Json.inlineObject [("fold_constants", toString l.folded),
    ("share_subexpression", toString l.shared.length),
    ("bound", "[" ++ ", ".intercalate (l.shared.map Json.str) ++ "]"),
    ("rounding", Json.str "unchanged")]

/-- What the record of `f32` rewrites means, written into it. -/
def F32Program.rewriteNote : String :=
  "rewrites of f32 programs applied before lowering (Evidentc.Ir.F32Rewrite), proven to return the same value over every binary32 interface whose operations are functions of their operands, and so the same bits in IEEE 754 binary32 with round-to-nearest-even on every argument (Evidentc.Ir.F32Program.rewrite_evalWith, Evidentc.Ir.F32Program.rewrite_eval): rounding unchanged. share_subexpression: the subexpressions that occur more than once in the result, powers written as their product trees, computed once, by an f32 declaration of the names in bound; fold_constants is 0 (no f32 folding)"

/-- The manifest member `rewrites` at nesting depth `depth` for `f32` functions: the note, then
one line per function, in the order given. -/
def F32Program.rewritesMember (depth : Nat) (fns : List (String × Log)) : String :=
  Json.objectLines depth (("note", Json.str F32Program.rewriteNote) ::
    fns.map fun (n, l) => (n, F32Program.logJson l))

/-- The record of one `f32` function rewritten by `F32Program.rewriteDivPow2`: the number of
divisions by a power of two replaced by multiplications (`div_by_power_of_two`), then the
members of `F32Program.logJson`. -/
def F32Program.logJsonDivPow2 (l : Log) (k : Nat) : String :=
  Json.inlineObject [("div_by_power_of_two", toString k), ("fold_constants", toString l.folded),
    ("share_subexpression", toString l.shared.length),
    ("bound", "[" ++ ", ".intercalate (l.shared.map Json.str) ++ "]"),
    ("rounding", Json.str "unchanged in binary32 with round-to-nearest-even")]

/-- What the record of `F32Program.rewriteDivPow2` means, written into it. -/
def F32Program.rewriteDivPow2Note : String :=
  "rewrites of f32 programs applied before lowering (Evidentc.Ir.F32Rewrite): div_by_power_of_two: divisions x / c by a literal c that is a power of two (in a checked program, from 2^-28 to 2^28: both literals have at most 20 digits) replaced by x * r with r the literal of 1 / c, both literals binary32 values exactly and both values normal; proven to return the same bits in IEEE 754 binary32 with round-to-nearest-even on every argument, NaN, infinities, signed zeros, subnormals, underflow and overflow included (Evidentc.Ir.F32Program.rewriteDivPow2_eval, from Evidentc.Binary32.div_eq_mul_of_isReciprocal), not over every binary32 interface; on WGSL, where x / y is within 2.5 ULP for |y| in [2^-126, 2^126] and x * y is correctly rounded (WGSL 15.7.4.1), each replaced division can only narrow the results an implementation may return (never less accurate), an argument by hand that is not a Lean theorem. Then the rewrites of F32Program.rewrite: share_subexpression, the subexpressions that occur more than once in the result, powers written as their product trees, computed once, by an f32 declaration of the names in bound; fold_constants is 0 (no f32 folding)"

/-- The manifest member `rewrites` for `f32` functions rewritten by
`F32Program.rewriteDivPow2`, as `F32Program.rewritesMember`. -/
def F32Program.rewritesDivPow2Member (depth : Nat) (fns : List (String × Log × Nat)) : String :=
  Json.objectLines depth (("note", Json.str F32Program.rewriteDivPow2Note) ::
    fns.map fun (n, l, k) => (n, F32Program.logJsonDivPow2 l k))

/-! ## Checks on small programs -/

-- `w ^ 4` is `(w * w) * (w * w)`: the square is computed once, by `cse_0`.
private def fourth : F32Program := ⟨[("w", .f32)], [], [], .div (.lit 1 0) (.pow "w" 4)⟩

#guard fourth.rewrite =
  (⟨[("w", .f32)], [], [("cse_0", .mul (.var "w") (.var "w"))],
    .div (.lit 1 0) (.mul (.var "cse_0") (.var "cse_0"))⟩, ⟨0, ["cse_0"], 0⟩)
#guard fourth.checked && fourth.rewrite.1.checked

-- Nothing repeats in `w ^ 3 = (w * w) * w`: the program is left as it was, power included.
private def cube : F32Program := ⟨[("w", .f32)], [], [], .pow "w" 3⟩

#guard cube.rewrite = (cube, {})

-- A repeated sum and a repeated conversion from `u32`: the sum, outermost, is shared.
private def sums : F32Program :=
  ⟨[("a", .u32), ("x", .f32), ("y", .f32)], [], [],
    .mul (.add (.var "x") (.ofU32 (.var "a"))) (.sub (.add (.var "x") (.ofU32 (.var "a"))) (.var "y"))⟩

#guard sums.rewrite.2 = ⟨0, ["cse_0"], 0⟩
#guard sums.rewrite.1.decls = [("cse_0", .add (.var "x") (.ofU32 (.var "a")))]

/-- Sample `f32` arguments: zeros of both signs, one, the smallest subnormal, the largest
finite value, infinities, a NaN and a few ordinary values. -/
private def sampleF32 : List (BitVec 32) :=
  [0x00000000, 0x80000000, 0x3F800000, 0x00000001, 0x7F7FFFFF, 0x7F800000, 0xFF800000,
    0x7FC00000, 0x3F8CCCCD, 0xC0490FDB, 0x1E3CE508]

-- Same bits on the samples (a test of `rewrite_eval`, which is the proof for every argument).
#guard sampleF32.all fun w => fourth.rewrite.1.eval [.inr w] = fourth.eval [.inr w]
#guard [0, 1, 0xFFFFFFFF].all fun a => sampleF32.all fun x => sampleF32.all fun y =>
  sums.rewrite.1.eval [.inl a, .inr x, .inr y] = sums.eval [.inl a, .inr x, .inr y]

/-! ## A named rewritten program

`sumOfPowers` is `1 + Σ (k / 10) * (x ^ k + y ^ k)` for `k` from 2 to 16; the rewrite writes
each power as its product tree and shares 20 subexpressions. The theorems about the name
`sumOfPowersRewritten` follow from `F32Program.rewrite_checked` and `F32Program.rewrite_eval`,
and the check of `sumOfPowers` is decided on the program before the rewrite, so the kernel does
not evaluate the rewrite (`F32Program.rewrite`). With the rewrite as the pair it computes,
checking these two theorems took 85 s and a peak of 5.7 GB of resident memory (Lean v4.19.0 on
x86_64 Linux, a run by hand); experiments/derive-rayleigh elaborates this module under a bound
of 4 GiB of virtual memory, with the negative control that `decide +kernel` on
`sumOfPowersRewritten.checked` exceeds it. -/

def sumOfPowers : F32Program :=
  ⟨[("x", .f32), ("y", .f32)], [], [],
    (List.range 15).foldl (fun acc k =>
      .add acc (.mul (.lit (k + 2) 1) (.add (.pow "x" (k + 2)) (.pow "y" (k + 2))))) (.lit 1 0)⟩

#guard sumOfPowers.rewrite.2.shared.length = 20

def sumOfPowersRewritten : F32Program := sumOfPowers.rewrite.1

theorem sumOfPowersRewritten_checked : sumOfPowersRewritten.checked = true :=
  F32Program.rewrite_checked _ (by decide)

theorem sumOfPowersRewritten_eval (args : List (BitVec 32 ⊕ BitVec 32)) :
    sumOfPowersRewritten.eval args = sumOfPowers.eval args :=
  F32Program.rewrite_eval _ _

/-! ## Negative controls

Rewrites that are not exact in binary32 change the bits on concrete arguments, so a sample
of arguments tells them apart from the rewrite above. A test on samples is not a proof; the
proofs are the theorems above. -/

/-- On every sample, the rule returns the same bits as the program. -/
def f32AgreesOn (rule : F32Program → F32Program) (p : F32Program)
    (args : List (List (BitVec 32 ⊕ BitVec 32))) : Bool :=
  args.all fun a => (rule p).eval a == p.eval a

/-- Wrong: `(a + b) + c` reassociated to `a + (b + c)`. -/
private def reassociate (p : F32Program) : F32Program :=
  match p.result with
  | .add (.add a b) c => { p with result := .add a (.add b c) }
  | _ => p

private def sum3 : F32Program :=
  ⟨[("a", .f32), ("b", .f32), ("c", .f32)], [], [], .add (.add (.var "a") (.var "b")) (.var "c")⟩

-- `(1 + 2^-24) + 2^-24 = 1` (each sum is a tie, rounded to the even `1`), but
-- `1 + (2^-24 + 2^-24) = 1 + 2^-23`.
#guard sum3.eval [.inr 0x3F800000, .inr 0x33800000, .inr 0x33800000] = some 0x3F800000
#guard (reassociate sum3).eval [.inr 0x3F800000, .inr 0x33800000, .inr 0x33800000] =
  some 0x3F800001
#guard !f32AgreesOn reassociate sum3 [[.inr 0x3F800000, .inr 0x33800000, .inr 0x33800000]]
#guard f32AgreesOn (·.rewrite.1) sum3 [[.inr 0x3F800000, .inr 0x33800000, .inr 0x33800000]]

/-- Wrong: `x / 3` replaced by `x * 0.33333334`, the binary32 value nearest to `1/3`
(`0x3EAAAAAB`), as if the reciprocal were exact. -/
private def byReciprocal (p : F32Program) : F32Program :=
  match p.result with
  | .div a (.lit 3 0) => { p with result := .mul a (.lit 33333334 8) }
  | _ => p

private def third : F32Program := ⟨[("x", .f32)], [], [], .div (.var "x") (.lit 3 0)⟩

#guard Binary32.ofDecimal 33333334 8 = 0x3EAAAAAB
-- `5 / 3` rounds to `0x3FD55555`; `5 * 0x3EAAAAAB` rounds to `0x3FD55556`.
#guard third.eval [.inr 0x40A00000] = some 0x3FD55555
#guard (byReciprocal third).eval [.inr 0x40A00000] = some 0x3FD55556
#guard !f32AgreesOn byReciprocal third [[.inr 0x40A00000]]
#guard f32AgreesOn (·.rewrite.1) third [[.inr 0x40A00000]]

/-- Wrong: sharing under a name that the result already reads. -/
private def shareUnchecked (p : F32Program) (e : FExpr) (t : String) : F32Program :=
  { p with decls := p.decls ++ [(t, e)], result := p.result.replace e (.var t) }

private def taken : F32Program :=
  ⟨[("w", .f32), ("cse_0", .f32)], [], [],
    .add (.mul (.mul (.var "w") (.var "w")) (.var "cse_0")) (.mul (.var "w") (.var "w"))⟩

#guard (shareUnchecked taken (.mul (.var "w") (.var "w")) "cse_0").eval [.inr 0x40000000, .inr 0x3F800000]
  ≠ taken.eval [.inr 0x40000000, .inr 0x3F800000]
#guard (taken.share (.mul (.var "w") (.var "w")) "cse_0") = taken

/-! ## Division by a power of two

No experiment divides an `f32` value by a power of two, so the rewrite is shown on these
programs. -/

-- `(x + y) / 2` becomes `(x + y) * 0.5`.
private def halfSum : F32Program :=
  ⟨[("x", .f32), ("y", .f32)], [], [], .div (.add (.var "x") (.var "y")) (.lit 2 0)⟩

#guard halfSum.rewriteDivPow2 =
  (⟨[("x", .f32), ("y", .f32)], [], [], .mul (.add (.var "x") (.var "y")) (.lit 5 1)⟩, {}, 1)
#guard halfSum.checked && halfSum.rewriteDivPow2.1.checked
#guard sampleF32.all fun x => sampleF32.all fun y =>
  halfSum.rewriteDivPow2.1.eval [.inr x, .inr y] = halfSum.eval [.inr x, .inr y]

-- `(w / 8) * (w / 8)` and a declaration `v = w / 0.25`: the divisions become `w * 0.125` and
-- `w * 4`, and the repeated product is then shared.
private def eighths : F32Program :=
  ⟨[("w", .f32)], [], [("v", .div (.var "w") (.lit 25 2))],
    .add (.mul (.div (.var "w") (.lit 8 0)) (.div (.var "w") (.lit 8 0))) (.var "v")⟩

#guard eighths.rewriteDivPow2 =
  (⟨[("w", .f32)], [], [("v", .mul (.var "w") (.lit 4 0)), ("cse_0", .mul (.var "w") (.lit 125 3))],
    .add (.mul (.var "cse_0") (.var "cse_0")) (.var "v")⟩, ⟨0, ["cse_0"], 0⟩, 3)
#guard sampleF32.all fun w => eighths.rewriteDivPow2.1.eval [.inr w] = eighths.eval [.inr w]

-- Underflow and overflow: `2^-149 / 2` is a tie between `0` and `2^-149`, rounded to the even
-- `+0`; `-2^-149 / 2` gives `-0`; `2^127 / 0.5` overflows to `+∞`; the same in both forms.
#guard halfSum.eval [.inr 0x00000001, .inr 0x00000000] = some 0x00000000
#guard halfSum.rewriteDivPow2.1.eval [.inr 0x00000001, .inr 0x00000000] = some 0x00000000
#guard halfSum.rewriteDivPow2.1.eval [.inr 0x80000001, .inr 0x80000000] = some 0x80000000
#guard (F32Program.mk [("w", .f32)] [] [] (.div (.var "w") (.lit 5 1))).rewriteDivPow2.1.eval
  [.inr 0x7F000000] = some 0x7F800000

-- The theorems about a named rewritten program follow without evaluating the rewrite.
private def halfSumRewritten : F32Program := halfSum.rewriteDivPow2.1

example : halfSumRewritten.checked = true := F32Program.rewriteDivPow2_checked _ (by decide)
example (args : List (BitVec 32 ⊕ BitVec 32)) : halfSumRewritten.eval args = halfSum.eval args :=
  F32Program.rewriteDivPow2_eval _ _

-- Not rewritten: a divisor that is not a power of two (see `byReciprocal` above), a power of
-- two whose reciprocal literal has more than 20 digits, a literal that is not a binary32 value
-- exactly (`0.1250000001` rounds to `2^-3`), and a divisor that is not a literal.
#guard third.rewriteDivPow2 = (third, {}, 0)
#guard (F32Program.mk [("w", .f32)] [] [] (.div (.var "w") (.lit (2 ^ 29) 0))).rewriteDivPow2.2.2 = 0
#guard Binary32.ofDecimal 1250000001 10 = 0x3E000000
#guard (F32Program.mk [("w", .f32)] [] [] (.div (.var "w") (.lit 1250000001 10))).rewriteDivPow2.2.2 = 0
#guard (F32Program.mk [("w", .f32), ("c", .f32)] [] [] (.div (.var "w") (.var "c"))).rewriteDivPow2.2.2 = 0

end Evidentc.Ir
