import Evidentc.Ir.F32Rewrite

/-!
# Division by a constant as multiplication by its rounded reciprocal

`F32Program.rewriteDivRecip` replaces every `x / c` whose divisor is a literal `c` with
`2^-126 ≤ c < 2^126` (normal, so that `1 / c` is normal too) by `x * r`, where the literal `r`
denotes `rne(1 / c)`, the reciprocal rounded once to binary32 (`Binary32.recip`). Unlike the
rewrites of `Evidentc.Ir.F32Rewrite`, this one **changes the rounding**: `x * rne(1/c)` rounds
twice where `x / c` rounds once, and differs from it on some arguments (`x = 5`, `c = 3` below).
So the pass is a separate, opt-in rewrite, and its effect is stated in two parts:

* **What the rewritten program computes, exactly** (Lean core, here): it returns what the
  original program returns when each replaced `x / c` is computed as `x * (1 / c)`, with
  `1 / c` rounded once (`F32Program.divRecipRef`), over every binary32 interface that
  converts the literal `r` to the value of `1 / c` in that interface (`RecipLitOk`), of which
  IEEE 754 binary32 with round-to-nearest-even is one (`rne_recipLitOk`, checked for each
  literal by `recipLit?`). In the IR's semantics: `F32Program.rewriteDivRecip_eval`.
* **The change in the error bound, over ℝ** (in the package `Binary32Real`,
  `experiments/binary32-real`, which depends on mathlib; this module refers to its theorems by
  name). For finite `x` and `2^-126 ≤ |c| ≤ 2^126`, with `q = x / c` exact and `u = 2^-24`:
  `Binary32Real.mul_recip_rel` proves `x * rne(1/c) = q · (1 + δ)` with `|δ| ≤ 2u + u^2` when
  `2^-126 ≤ |q| < 2^127`, where `x / c` itself has `|δ| ≤ u` (`Binary32Real.div_rel`);
  `Binary32Real.mul_recip_err` proves `|x * rne(1/c) − q| ≤ (2u + u^2)·|q| + 2^-150` whenever
  `|q| · (1 + u) < 2^128 − 2^103` (no overflow), subnormal and zero results included; and
  `Binary32Real.mul_recip_sub_div` proves `|x * rne(1/c) − rne(x / c)| ≤ (3u + u^2)·|q|` on the
  normal range. For a whole expression, `Binary32Real.recipAllowed_within` shows that an
  arithmetic which may answer each division by a normal `c` either way meets the error model
  `Binary32Real.recipModel` (`u` for literals and `*`, `2u + u^2` for `/`), and
  `Binary32Real.Expr.ofIr_divRecip_allowed` that the rewritten expression's value is one of
  its results (`Binary32Real.rewriteDivRecip_allowed_decls` for a whole program, with its
  declarations inlined), so `Binary32Real.Expr.allowed_rel` composes the bound of a model's error budget
  with each replaced division carrying `2u + u^2` instead of `u`.

`2u + u^2` is a bound on the relative error, from the two roundings; it is not in units in the
last place, and it is not claimed to be the least bound. The error exceeds `u` on an example:
for `c = 1000` and `x = 0x3FFA005C` (about `1.9531360`) it is about `1.79·u` relative, above
the `u` of the division (`Binary32Real.Example.perMille_rewritten_exceeds_u`, and checked below
on the units).

When `r` happens to be the exact reciprocal (`c` a power of two), the division keeps every bit
in round-to-nearest-even (`Binary32.div_eq_mul_of_isReciprocal`); the record marks such
divisions (`RecipSite.exact`). For powers of two whose reciprocal literal is exact,
`F32Program.rewriteDivPow2` is the bit-exact pass; this pass reuses its literal
(`reciprocalLit?`) for them.

The literal of `r` is the decimal `m' / 10^e'` with the fewest digits after the point, up to
47, that rounds to `rne(1/c)` (`recipCandidate`); the proofs rest only on the check in
`recipLit?` (`Binary32.ofDecimal m' e' = Binary32.recip c`, `Binary32.literalOk m' e'`), not on
how the candidate was found. A reciprocal whose literal would need more than 20 digits (`1 / c`
from `10^20` up, as for `c = 10^-20`) is not rewritten.

## On WGSL

The statements over ℝ are about binary32 with round-to-nearest-even, the IR's semantics, which
Rust's `f32` is assumed to follow. WGSL does not fix the rounding (W3C Candidate Recommendation
Draft, 28 November 2026): `x * y` is correctly rounded, the exact result or one of its two
neighbours (§ 15.7.4, § 15.7.4.1), while `x / y` is only within 2.5 ULP for `|y|` in
`[2^-126, 2^126]` (§ 15.7.4.1); and a literal without suffix is an `AbstractFloat`, whose
decimal value (20 significant digits, § 3.5.2) converts to `f32` as one of the two values next
to it when it is not exact (§ 15.7.6). So in WGSL the literal `r` may give the neighbour of
`rne(1/c)`, and the product rounds again in either direction; nothing here relates the results
that WGSL allows for `x * r` to those it allows for `x / c`, and the bounds above do not carry
over. A WGSL error budget bounds the rewritten program
as it is, a product by a literal, under its own model of WGSL (as `wgslAllowed` in
`experiments/derive-rayleigh`), which this module does not do. In both forms a subnormal may be
flushed to zero (§ 15.7.2), and the expression may be reassociated or fused (§ 15.7.5).

What is not here: the same rewrite for `F32IndexedProgram`, and divisors that are not literals.

This module depends on Lean core only.
-/

namespace Evidentc

namespace Binary32

/-- The reciprocal `1 / c` rounded once: `rne(1 / c)`. -/
def recip (c : BitVec 32) : BitVec 32 := div (ofDecimal 1 0) c

end Binary32

namespace Ir

/-! ## The literal of the rounded reciprocal -/

/-- A candidate literal `m' / 10^e'` for `rne(1 / c)`, `c` the value of the literal `m / 10^e`:
the exact reciprocal literal of a power of two (`reciprocalLit?`), and otherwise the decimal
with the fewest digits after the point, below 48, that rounds to `rne(1 / c)` and is
`Binary32.literalOk`. Only a candidate: `recipLit?` checks it. -/
def recipCandidate (m e : Nat) : Option (Nat × Nat) :=
  match reciprocalLit? m e with
  | some r => some r
  | none =>
    let r := Binary32.recip (Binary32.ofDecimal m e)
    let ur := Binary32.units r
    (List.range 48).findSome? fun k =>
      let m' := (ur * 10 ^ k + 2 ^ 148) / 2 ^ 149
      if Binary32.literalOk m' k && Binary32.ofDecimal m' k == r then some (m', k) else none

/-- The check of a candidate literal `m' / 10^e'` for `rne(1 / c)`, `c` the value of the divisor
literal `m / 10^e`: kept only when `c` is normal and below `2^126` (biased exponent at most
252), so that `1 / c` is in `(2^-126, 2^126]`, the literal is `Binary32.literalOk`, and it
denotes `Binary32.recip c` in round-to-nearest-even. -/
def recipLitOf (m e : Nat) : Option (Nat × Nat) → Option (Nat × Nat)
  | some (m', e') =>
    let c := Binary32.ofDecimal m e
    if Binary32.isNormal c && decide (Binary32.expField c ≤ 252) && Binary32.literalOk m' e' &&
        Binary32.ofDecimal m' e' == Binary32.recip c then some (m', e') else none
  | none => none

/-- The literal of `rne(1 / c)` for the divisor literal `m / 10^e`: the candidate of
`recipCandidate`, checked by `recipLitOf`. The proofs rest on the check only. -/
def recipLit? (m e : Nat) : Option (Nat × Nat) := recipLitOf m e (recipCandidate m e)

theorem recipLitOf_spec {m e m' e' : Nat} :
    ∀ {r : Option (Nat × Nat)}, recipLitOf m e r = some (m', e') →
      Binary32.literalOk m' e' = true ∧
        Binary32.ofDecimal m' e' = Binary32.recip (Binary32.ofDecimal m e)
  | none, h => by cases h
  | some (m₁, e₁), h => by
    simp only [recipLitOf] at h
    split at h
    · next hc =>
      cases h
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      exact ⟨hc.1.2, hc.2⟩
    · cases h

theorem recipLit?_spec {m e m' e' : Nat} (h : recipLit? m e = some (m', e')) :
    Binary32.literalOk m' e' = true ∧
      Binary32.ofDecimal m' e' = Binary32.recip (Binary32.ofDecimal m e) :=
  recipLitOf_spec h

#guard recipLit? 3 0 = some (33333334, 8)
#guard recipLit? 1000 0 = some (1, 3)
#guard recipLit? 1 1 = some (10, 0)
#guard recipLit? 7 0 = some (14285715, 8)
-- Powers of two take the exact literal of `reciprocalLit?`; `2^29`, whose exact reciprocal
-- literal has 21 digits, takes the shortest literal that rounds to `2^-29`.
#guard recipLit? 8 0 = some (125, 3)
#guard recipLit? (2 ^ 29) 0 = some (18626451, 16)
#guard Binary32.ofDecimal 18626451 16 = Binary32.ofDecimal (5 ^ 29) 29
-- Not rewritten: zero, a subnormal divisor, a divisor from `2^126` up, and a divisor whose
-- reciprocal needs more than 20 digits.
#guard recipLit? 0 0 = none
#guard recipLit? 1 40 = none
#guard recipLit? (2 ^ 126) 0 = none
#guard recipLit? 1 20 = none

/-- The interface converts every reciprocal literal of `recipLit?` to the value of `1 / c` in
that interface: `r` is `1 / c` rounded as the interface rounds a quotient. -/
def RecipLitOk {F : Type} (ops : Binary32Ops F) : Prop :=
  ∀ m e m' e', recipLit? m e = some (m', e') →
    ops.ofDecimal m' e' = ops.div (ops.ofDecimal 1 0) (ops.ofDecimal m e)

/-- IEEE 754 binary32 with round-to-nearest-even: by the check of `recipLit?`. -/
theorem rne_recipLitOk : RecipLitOk Binary32.rne := by
  intro m e m' e' h
  -- Rewritten rather than unfolded: unfolding lets the elaborator evaluate `ofDecimal 1 0`.
  have hd : Binary32.rne.div = Binary32.div := rfl
  have ho : Binary32.rne.ofDecimal = Binary32.ofDecimal := rfl
  rw [hd, ho]
  exact (recipLit?_spec h).2

/-! ## The rewrite of an expression -/

/-- The reciprocal literal of an expression that is a literal `recipLit?` rewrites. -/
def FExpr.recipLit? : FExpr → Option (Nat × Nat)
  | .lit m e => Ir.recipLit? m e
  | _ => none

theorem FExpr.recipLit?_some {b : FExpr} {r : Nat × Nat} (h : b.recipLit? = some r) :
    ∃ m e, b = .lit m e ∧ Ir.recipLit? m e = some r := by
  cases b with
  | lit m e => exact ⟨m, e, rfl, h⟩
  | _ => cases h

/-- Every `a / c` whose divisor is a literal with a reciprocal literal (`recipLit?`) replaced
by `a * r`, `r` the reciprocal literal. -/
def FExpr.divRecip : FExpr → FExpr
  | .var n => .var n
  | .lit m e => .lit m e
  | .add a b => .add a.divRecip b.divRecip
  | .sub a b => .sub a.divRecip b.divRecip
  | .mul a b => .mul a.divRecip b.divRecip
  | .div a b => match b.recipLit? with
    | some (m, e) => .mul a.divRecip (.lit m e)
    | none => .div a.divRecip b.divRecip
  | .neg a => .neg a.divRecip
  | .ofU32 a => .ofU32 a
  | .pow x n => .pow x n
  | .sqrt a => .sqrt a.divRecip
  | .trunc a => .trunc a.divRecip
  | .floor a => .floor a.divRecip
  | .ofBits w => .ofBits w
  | .exponentField x => .exponentField x
  | .selectLt a b t f => .selectLt a.divRecip b.divRecip t.divRecip f.divRecip

/-- The reference: the same divisions as `divRecip` replaced by `a * (1 / c)`, the reciprocal
computed by a division of literals. This is what the rewritten expression computes; it is not
a checked expression (`1 / c` has no variable) and is not lowered. -/
def FExpr.divRecipRef : FExpr → FExpr
  | .var n => .var n
  | .lit m e => .lit m e
  | .add a b => .add a.divRecipRef b.divRecipRef
  | .sub a b => .sub a.divRecipRef b.divRecipRef
  | .mul a b => .mul a.divRecipRef b.divRecipRef
  | .div a b => match b.recipLit? with
    | some _ => .mul a.divRecipRef (.div (.lit 1 0) b)
    | none => .div a.divRecipRef b.divRecipRef
  | .neg a => .neg a.divRecipRef
  | .ofU32 a => .ofU32 a
  | .pow x n => .pow x n
  | .sqrt a => .sqrt a.divRecipRef
  | .trunc a => .trunc a.divRecipRef
  | .floor a => .floor a.divRecipRef
  | .ofBits w => .ofBits w
  | .exponentField x => .exponentField x
  | .selectLt a b t f => .selectLt a.divRecipRef b.divRecipRef t.divRecipRef f.divRecipRef

/-- A replaced division: the divisor literal `m / 10^e`, the reciprocal literal `m' / 10^e'`,
and whether the reciprocal is exact (`Binary32.isReciprocal`), in which case the replaced
division keeps every bit in round-to-nearest-even (`Binary32.div_eq_mul_of_isReciprocal`). -/
structure RecipSite where
  divisor : Nat × Nat
  reciprocal : Nat × Nat
  exact : Bool
  deriving Repr, DecidableEq

/-- The record of a replaced division by the literal `m / 10^e`. -/
def RecipSite.of (m e m' e' : Nat) : RecipSite :=
  ⟨(m, e), (m', e'),
    Binary32.isReciprocal (Binary32.ofDecimal m e) (Binary32.ofDecimal m' e')⟩

/-- The divisions that `divRecip` replaces, in the order of a left-to-right walk. -/
def FExpr.divRecipSites : FExpr → List RecipSite
  | .add a b | .sub a b | .mul a b => a.divRecipSites ++ b.divRecipSites
  | .div a b => a.divRecipSites ++ (match b with
    | .lit m e => match Ir.recipLit? m e with
      | some (m', e') => [RecipSite.of m e m' e']
      | none => []
    | _ => b.divRecipSites)
  | .neg a | .sqrt a | .trunc a | .floor a => a.divRecipSites
  | .selectLt a b t f => a.divRecipSites ++ b.divRecipSites ++ t.divRecipSites ++ f.divRecipSites
  | _ => []

section DivRecip

variable {F : Type} (ops : Binary32Ops F)

/-- The rewritten expression computes the reference, in every environment, over every
interface that converts the reciprocal literals as `RecipLitOk` says. -/
theorem FExpr.evalWith_divRecip (h : RecipLitOk ops) (env : Env)
    (fenv : List (String × F)) :
    ∀ e : FExpr, e.divRecip.evalWith ops env fenv = e.divRecipRef.evalWith ops env fenv
  | .var _ | .lit _ _ | .ofU32 _ | .ofBits _ | .pow _ _ | .exponentField _ => rfl
  | .add a b | .sub a b | .mul a b => by
    simp only [FExpr.divRecip, FExpr.divRecipRef, FExpr.evalWith,
      FExpr.evalWith_divRecip h env fenv a, FExpr.evalWith_divRecip h env fenv b]
  | .div a b => by
    -- The matches are eliminated on `b.recipLit?` before `b` is known to be a literal: with
    -- `b` a literal, the kernel would try to reduce `recipLit?` on its digits.
    simp only [FExpr.divRecip, FExpr.divRecipRef]
    cases hb : b.recipLit? with
    | some r =>
      obtain ⟨m₀, e₀, hbl, hr⟩ := FExpr.recipLit?_some hb
      clear hb
      subst hbl
      simp only [FExpr.evalWith, FExpr.evalWith_divRecip h env fenv a]
      cases a.divRecipRef.evalWith ops env fenv <;> simp [h m₀ e₀ r.1 r.2 hr]
    | none =>
      simp only [FExpr.evalWith, FExpr.evalWith_divRecip h env fenv a,
        FExpr.evalWith_divRecip h env fenv b]
  | .neg a => by
    simp only [FExpr.divRecip, FExpr.divRecipRef, FExpr.evalWith,
      FExpr.evalWith_divRecip h env fenv a]
  | .sqrt a => by
    simp only [FExpr.divRecip, FExpr.divRecipRef, FExpr.evalWith,
      FExpr.evalWith_divRecip h env fenv a]
  | .trunc a => by
    simp only [FExpr.divRecip, FExpr.divRecipRef, FExpr.evalWith,
      FExpr.evalWith_divRecip h env fenv a]
  | .floor a => by
    simp only [FExpr.divRecip, FExpr.divRecipRef, FExpr.evalWith,
      FExpr.evalWith_divRecip h env fenv a]
  | .selectLt a b t f => by
    simp only [FExpr.divRecip, FExpr.divRecipRef, FExpr.evalWith,
      FExpr.evalWith_divRecip h env fenv a, FExpr.evalWith_divRecip h env fenv b,
      FExpr.evalWith_divRecip h env fenv t, FExpr.evalWith_divRecip h env fenv f]

/-- The declarations with their divisions replaced. -/
def divRecipDecls : List (String × FExpr) → List (String × FExpr)
  | [] => []
  | (n, e) :: ds => (n, e.divRecip) :: divRecipDecls ds

/-- The declarations with their divisions replaced by the reference. -/
def divRecipRefDecls : List (String × FExpr) → List (String × FExpr)
  | [] => []
  | (n, e) :: ds => (n, e.divRecipRef) :: divRecipRefDecls ds

theorem execFDecls_divRecipDecls (h : RecipLitOk ops) (env : Env) :
    ∀ (ds : List (String × FExpr)) (fenv : List (String × F)),
      execFDecls ops env (divRecipDecls ds) fenv = execFDecls ops env (divRecipRefDecls ds) fenv
  | [], _ => rfl
  | (n, e) :: ds, fenv => by
    simp only [divRecipDecls, divRecipRefDecls, execFDecls,
      FExpr.evalWith_divRecip ops h env fenv e]
    cases e.divRecipRef.evalWith ops env fenv with
    | none => rfl
    | some v => exact execFDecls_divRecipDecls h env ds _

end DivRecip

/-! ## The rewrite of a program -/

/-- The program with the divisions of its declarations and result replaced. -/
def F32Program.divRecip (p : F32Program) : F32Program :=
  { p with decls := divRecipDecls p.decls, result := p.result.divRecip }

/-- The reference program: what `F32Program.divRecip` computes. -/
def F32Program.divRecipRef (p : F32Program) : F32Program :=
  { p with decls := divRecipRefDecls p.decls, result := p.result.divRecipRef }

/-- The divisions that `F32Program.divRecip` replaces: in the declarations, in order, then in
the result. -/
def F32Program.divRecipSites (p : F32Program) : List RecipSite :=
  (p.decls.map (·.2.divRecipSites)).flatten ++ p.result.divRecipSites

theorem F32Program.evalWith_divRecip {F : Type} (ops : Binary32Ops F) (h : RecipLitOk ops)
    (p : F32Program) (args : List (BitVec 32 ⊕ F)) :
    p.divRecip.evalWith ops args = p.divRecipRef.evalWith ops args :=
  F32Program.evalWith_congr ops p.divRecipRef p.divRecip rfl rfl (fun env fenv => by
    simp only [F32Program.divRecip, F32Program.divRecipRef, execFDecls_divRecipDecls ops h env]
    cases execFDecls ops env (divRecipRefDecls p.decls) fenv with
    | none => rfl
    | some f => exact FExpr.evalWith_divRecip ops h env f p.result) args

/-- The divisions are replaced when there is one and the program they give is checked (it is
whenever the program is: the replacement keeps every name read, and the reciprocal literal is
`Binary32.literalOk`; the check is computed instead of proven, as for
`F32Program.rewriteDivPow2`). -/
def F32Program.divRecipApplies (p : F32Program) : Bool :=
  !p.divRecipSites.isEmpty && p.divRecip.checked

/-- What the rewrite computes: the reference program `divRecipRef` when the divisions are
replaced, and the program itself otherwise. -/
def F32Program.divRecipResult (p : F32Program) : F32Program :=
  if p.divRecipApplies then p.divRecipRef else p

/-- The rewrite: the divisions replaced (`F32Program.divRecip`) when `divRecipApplies`, then the
exact rewrites of `F32Program.rewrite` (powers as their trees, shared subexpressions). Returns
the rewritten program, the record of the sharing, and the replaced divisions. Use
`F32Program.rewriteDivRecip`. -/
def F32Program.rewriteDivRecipCore (p : F32Program) : F32Program × Log × List RecipSite :=
  let apply := p.divRecipApplies
  let r := (if apply then p.divRecip else p).rewriteCore
  (r.1, r.2, if apply then p.divRecipSites else [])

/-- The rewritten program, as a definition of its own (see `F32Program.rewrite`). -/
def F32Program.rewrittenDivRecip (p : F32Program) : F32Program := p.rewriteDivRecipCore.1

/-- **The division by a constant as multiplication by its rounded reciprocal**, opt-in and
separate from the exact rewrites: the rewritten program (a constant applied to `p`), the record
of the sharing, and every replaced division with its divisor and reciprocal literals. -/
def F32Program.rewriteDivRecip (p : F32Program) : F32Program × Log × List RecipSite :=
  (p.rewrittenDivRecip, p.rewriteDivRecipCore.2)

/-- The rewritten program returns what `divRecipResult` returns (each replaced `x / c`
computed as `x * (1 / c)`, `1 / c` rounded once), on every list of arguments, over every
binary32 interface with `RecipLitOk`. -/
theorem F32Program.rewriteDivRecip_evalWith {F : Type} (ops : Binary32Ops F)
    (h : RecipLitOk ops) (p : F32Program) (args : List (BitVec 32 ⊕ F)) :
    p.rewriteDivRecip.1.evalWith ops args = p.divRecipResult.evalWith ops args := by
  simp only [F32Program.rewriteDivRecip, F32Program.rewrittenDivRecip,
    F32Program.rewriteDivRecipCore, F32Program.divRecipResult]
  rw [show ∀ q : F32Program, q.rewriteCore.1.evalWith ops args = q.evalWith ops args from
    fun q => F32Program.rewrite_evalWith ops q args]
  split
  · exact F32Program.evalWith_divRecip ops h p args
  · rfl

/-- **What the rewritten program computes in the IR's semantics**: in IEEE 754 binary32 with
round-to-nearest-even, the bits of `divRecipResult`, in which each replaced `x / c` is
`x * rne(1 / c)`. The change against `x / c` is bounded over ℝ in `Binary32Real`. -/
theorem F32Program.rewriteDivRecip_eval (p : F32Program) (args : List (BitVec 32 ⊕ BitVec 32)) :
    p.rewriteDivRecip.1.eval args = p.divRecipResult.eval args :=
  F32Program.rewriteDivRecip_evalWith Binary32.rne rne_recipLitOk p args

/-- A checked program stays checked. -/
theorem F32Program.rewriteDivRecip_checked (p : F32Program) (h : p.checked = true) :
    p.rewriteDivRecip.1.checked = true := by
  simp only [F32Program.rewriteDivRecip, F32Program.rewrittenDivRecip,
    F32Program.rewriteDivRecipCore]
  apply F32Program.rewrite_checked
  split
  · next ha =>
    simp only [F32Program.divRecipApplies, Bool.and_eq_true] at ha
    exact ha.2
  · exact h

/-- Composed with the checked lowering: the Rust function lowered from the rewritten program
returns what the reference returns, over every interface with `RecipLitOk`. -/
theorem F32Program.rewriteDivRecip_toRust?_eval {F : Type} (ops : Binary32Ops F)
    (h : RecipLitOk ops) (name : String) (p : F32Program) (f : Rust.F32FnDef)
    (hf : p.rewriteDivRecip.1.toRust? name = .ok f) (args : List (BitVec 32 ⊕ F)) :
    f.evalF32 ops args = p.divRecipResult.evalWith ops args := by
  rw [Ir.F32Program.toRust?_eval ops name _ f hf, F32Program.rewriteDivRecip_evalWith ops h]

/-- Composed with the checked lowering: the WGSL function lowered from the rewritten program
returns what the reference returns, over every interface with `RecipLitOk` (a WGSL
implementation need not be one: see the module documentation). -/
theorem F32Program.rewriteDivRecip_toWgsl?_eval {F : Type} (ops : Binary32Ops F)
    (h : RecipLitOk ops) (name : String) (p : F32Program) (f : Wgsl.F32FnDef)
    (hf : p.rewriteDivRecip.1.toWgsl? name = .ok f) (args : List (BitVec 32 ⊕ F)) :
    f.evalF32 ops args = p.divRecipResult.evalWith ops args := by
  rw [Ir.F32Program.toWgsl?_eval ops name _ f hf, F32Program.rewriteDivRecip_evalWith ops h]

/-! ## The record -/

/-- The text of the decimal literal `m / 10^e` as the lowerings print it (`decimalParts`). -/
def litText (m e : Nat) : String :=
  let (i, f) := decimalParts m e
  i ++ "." ++ f

/-- What a replaced division carries: for an exact reciprocal, the same bits in
round-to-nearest-even; otherwise the proven change of the error. -/
def RecipSite.errorNote (s : RecipSite) : String :=
  if s.exact then
    "unchanged in binary32 with round-to-nearest-even: c * r = 1 exactly " ++
      "(Evidentc.Binary32.div_eq_mul_of_isReciprocal)"
  else
    "changed: with q = x / c exact and u = 2^-24, x * r = q * (1 + d) with |d| <= 2u + u^2 " ++
      "for 2^-126 <= |q| < 2^127, where x / c has |d| <= u " ++
      "(Binary32Real.mul_recip_rel, Binary32Real.div_rel); " ++
      "|x * r - q| <= (2u + u^2) |q| + 2^-150 when |q| (1 + u) < 2^128 - 2^103, " ++
      "subnormal and zero results included (Binary32Real.mul_recip_err)"

/-- The record of one replaced division as an inline object. -/
def RecipSite.json (s : RecipSite) : String :=
  Json.inlineObject [("divisor", Json.str (litText s.divisor.1 s.divisor.2)),
    ("reciprocal", Json.str (litText s.reciprocal.1 s.reciprocal.2)),
    ("rounding", Json.str s.errorNote)]

/-- The record of one `f32` function rewritten by `F32Program.rewriteDivRecip`: every replaced
division (`div_by_constant`), then the members of `F32Program.logJson` but `rounding`, which is
given per division. -/
def F32Program.logJsonDivRecip (l : Log) (sites : List RecipSite) : String :=
  Json.inlineObject [("div_by_constant", "[" ++ ", ".intercalate (sites.map RecipSite.json) ++ "]"),
    ("fold_constants", toString l.folded),
    ("share_subexpression", toString l.shared.length),
    ("bound", "[" ++ ", ".intercalate (l.shared.map Json.str) ++ "]")]

/-- What the record of `F32Program.rewriteDivRecip` means, written into it. -/
def F32Program.rewriteDivRecipNote : String :=
  "opt-in rewrite of f32 programs that changes the rounding, applied before lowering (Evidentc.Ir.F32DivRecip): div_by_constant: each division x / c by a literal c with 2^-126 <= c < 2^126 replaced by x * r with r the literal of rne(1 / c), the reciprocal rounded once to binary32 (at most 20 digits); proven to return, in IEEE 754 binary32 with round-to-nearest-even, the bits of the program in which each such x / c is computed as x * rne(1 / c) (Evidentc.Ir.F32Program.rewriteDivRecip_eval); each division lists its own change of the error, over the reals, from the package experiments/binary32-real; an error bound composed with the error model Binary32Real.recipModel (u for literals and products, 2u + u^2 for quotients, Binary32Real.recipAllowed_within) covers the rewritten program, proven for a program with any parameters whose declarations and result translate to Binary32Real.Expr (variables, literals, *, / and powers), with the declarations inlined (Binary32Real.rewriteDivRecip_allowed_decls), and for each expression (Binary32Real.Expr.ofIr_divRecip_allowed). Not claimed for WGSL, where x / y is within 2.5 ULP, x * y is correctly rounded in either direction and the literal r may convert to a neighbour of rne(1 / c) (WGSL 3.5.2, 15.7.4.1, 15.7.6). Then the exact rewrites of F32Program.rewrite: share_subexpression, the subexpressions that occur more than once in the result, powers written as their product trees, computed once, by an f32 declaration of the names in bound; fold_constants is 0 (no f32 folding)"

/-- The manifest member `rewrites` for `f32` functions rewritten by
`F32Program.rewriteDivRecip`, as `F32Program.rewritesMember`. -/
def F32Program.rewritesDivRecipMember (depth : Nat)
    (fns : List (String × Log × List RecipSite)) : String :=
  Json.objectLines depth (("note", Json.str F32Program.rewriteDivRecipNote) ::
    fns.map fun (n, l, s) => (n, F32Program.logJsonDivRecip l s))

/-! ## Checks on small programs

No experiment applies this rewrite, so it is shown on these programs. -/

private def samples : List (BitVec 32) :=
  [0x00000000, 0x80000000, 0x00000001, 0x00800000, 0x3F800000, 0x40A00000, 0x3FFA005C,
    0x447A0000, 0x7F7FFFFF, 0xC2F60000, 0x7F800000, 0xFF800000, 0x7FC00000, 0x33800000]

-- `x / 3` becomes `x * 0.33333334`; the reciprocal is not exact.
private def third : F32Program := ⟨[("x", .f32)], [], [], .div (.var "x") (.lit 3 0)⟩

#guard third.rewriteDivRecip =
  (⟨[("x", .f32)], [], [], .mul (.var "x") (.lit 33333334 8)⟩, {},
    [⟨(3, 0), (33333334, 8), false⟩])
#guard third.checked && third.rewriteDivRecip.1.checked
-- The rounding changes: `5 / 3` rounds to `0x3FD55555`, `5 * 0.33333334` to `0x3FD55556`.
#guard third.eval [.inr 0x40A00000] = some 0x3FD55555
#guard third.rewriteDivRecip.1.eval [.inr 0x40A00000] = some 0x3FD55556
-- `rewriteDivRecip_eval` on the samples (a test of the theorem, which is the proof).
#guard samples.all fun x =>
  third.rewriteDivRecip.1.eval [.inr x] = third.divRecipResult.eval [.inr x]

-- `(w / 1000) * (w / 8) + v` with `v = w / 0.1`: three divisions replaced, `w / 8` by the exact
-- reciprocal `0.125`; the record of the program.
private def mixed : F32Program :=
  ⟨[("w", .f32)], [], [("v", .div (.var "w") (.lit 1 1))],
    .add (.mul (.div (.var "w") (.lit 1000 0)) (.div (.var "w") (.lit 8 0))) (.var "v")⟩

#guard mixed.rewriteDivRecip =
  (⟨[("w", .f32)], [], [("v", .mul (.var "w") (.lit 10 0))],
    .add (.mul (.mul (.var "w") (.lit 1 3)) (.mul (.var "w") (.lit 125 3))) (.var "v")⟩, {},
    [⟨(1, 1), (10, 0), false⟩, ⟨(1000, 0), (1, 3), false⟩, ⟨(8, 0), (125, 3), true⟩])
#guard samples.all fun w =>
  mixed.rewriteDivRecip.1.eval [.inr w] = mixed.divRecipResult.eval [.inr w]
#guard F32Program.rewritesDivRecipMember 1 [("mixed", mixed.rewriteDivRecip.2)] =
  "{\n    \"note\": " ++ Json.str F32Program.rewriteDivRecipNote ++ ",\n" ++
  "    \"mixed\": " ++ F32Program.logJsonDivRecip {} mixed.rewriteDivRecip.2.2 ++ "\n  }"

-- The relative error of `x * rne(1/1000)` can exceed `u`, the bound of `x / 1000`, so the
-- larger bound is needed: for `x = 0x3FFA005C` (about `1.9531360`) the result `0x3B000030`
-- has `|1000·z − x| · 2^24 > x` in units, a relative error of about `1.79·u`, within
-- `2u + u^2`; `x / 1000` gives the neighbour `0x3B00002F`.
private def perMille : F32Program := ⟨[("x", .f32)], [], [], .div (.var "x") (.lit 1000 0)⟩

#guard perMille.rewriteDivRecip.1.eval [.inr 0x3FFA005C] = some 0x3B000030
#guard perMille.eval [.inr 0x3FFA005C] = some 0x3B00002F
#guard
  let x : Int := Binary32.units 0x3FFA005C
  let z : Int := Binary32.units 0x3B000030
  (1000 * z - x).natAbs * 2 ^ 24 > x.natAbs &&
    (1000 * z - x).natAbs * 2 ^ 48 ≤ (2 * 2 ^ 24 + 1) * x.natAbs

-- Not rewritten: a divisor that is not a literal, zero, and a divisor from `2^126` up.
#guard (F32Program.mk [("w", .f32), ("c", .f32)] [] [] (.div (.var "w") (.var "c"))).rewriteDivRecip.2.2 = []
#guard (F32Program.mk [("w", .f32)] [] [] (.div (.var "w") (.lit 0 0))).rewriteDivRecip.2.2 = []

-- The theorems about a named rewritten program follow without evaluating the rewrite.
private def thirdRewritten : F32Program := third.rewriteDivRecip.1

example : thirdRewritten.checked = true := F32Program.rewriteDivRecip_checked _ (by decide)
example (args : List (BitVec 32 ⊕ BitVec 32)) :
    thirdRewritten.eval args = third.divRecipResult.eval args :=
  F32Program.rewriteDivRecip_eval _ _

end Ir

end Evidentc
