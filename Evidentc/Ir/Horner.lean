import Evidentc.Ir

/-!
# Polynomials in one `u32` variable, evaluated in Horner's form

An expression of the IR built from one variable `x`, literals, wrapping `+` and wrapping `*`
(and nothing else) computes a polynomial in `x` with coefficients in `BitVec 32`: `+` and `*`
of `BitVec 32` form a commutative ring (the integers modulo `2^32`), so expanding and
collecting terms keeps the value exactly. `Expr.polyIn x` recognizes that shape and computes
the coefficients (`Poly`, lowest degree first); `hornerExpr x` writes a polynomial in
Horner's form, `c₀ + x·(c₁ + x·(c₂ + ...))`, printed with `x` on the left of each product
and each sum's literal on the right, as `Ir.Expr.checked` requires (`x * (...) + c₀`), with
the zero terms and the factors `1` left out.

`Expr.horner` replaces, top-down, the outermost subexpressions of that shape (in their first
variable) whose polynomial has degree at least `1` and whose Horner form has no more products
and no more sums than the subexpression and fewer operations in all (`Expr.hornerOf?`), by
that form; the operands of other subexpressions are rewritten in the same way. It is proven to
keep the value in every environment, including where there is none (`Expr.eval_horner`):

* where `x` is bound to `v`, both evaluate the same polynomial at `v` (`Expr.eval_polyIn`,
  `eval_hornerExpr`, `Poly.eval_trim`);
* where `x` is unbound, both have no value: the subexpression reads `x`, since `x` is its first
  variable (`Expr.reads_of_firstVar`, `Expr.eval_polyIn_none`), and the Horner form of a
  polynomial of degree at least `1` reads `x` too (`eval_hornerExpr_none`).

Statements are rewritten in the same way, loop bodies included (`execStmts_hornerStmts`).
The pass that applies it to programs, and keeps it only where it lowers the static cost of
the lowered functions, is `ArrayProgram.rewrite` (`Evidentc.Ir.Rewrite`).

The cost of a polynomial of degree `n` written as a sum of terms `c·x·x·...·x` is up to
`n(n+1)/2` products; Horner's form has at most `n` products and `n` sums. Shared
subexpressions (`ArrayProgram.share`) can already compute the powers once, and the Horner form
does not contain the powers, so it can stop them from being shared with other expressions;
this is why the pass compares whole programs after sharing.

Only `u32` (wrapping) arithmetic is rewritten. In binary32, `+` and `*` are not associative
and do not distribute, so Horner's form rounds differently from the expression as written;
see `Evidentc.Ir.Rewrite` for what an `f32` rewrite would need.

Searched before defining: Lean core v4.19.0 (`Init/Data/BitVec/Lemmas.lean`) has the ring
laws of `BitVec` used below (`BitVec.add_assoc`, `BitVec.add_comm`, `BitVec.mul_comm`,
`BitVec.mul_assoc`, `BitVec.mul_add`, `BitVec.mul_zero`), and no polynomials. mathlib has
`Polynomial` and `Polynomial.eval`, which this library cannot use (it depends on Lean core
only); a code search of mathlib4 for `horner` lists files about `Polynomial` (such as
`Mathlib/Algebra/Polynomial/Inductions.lean`), and nothing found evaluates a list of
coefficients. `Poly` is such a list, lowest degree first, and `Poly.eval` evaluates it in
Horner's form.

This module depends on Lean core only.
-/

namespace Evidentc.Ir

/-! ## Polynomials over `BitVec 32` -/

/-- A polynomial with coefficients in `BitVec 32`, lowest degree first. -/
abbrev Poly := List (BitVec 32)

/-- Its value at `x`, computed in Horner's form. -/
def Poly.eval (x : BitVec 32) : Poly → BitVec 32
  | [] => 0
  | c :: cs => c + x * Poly.eval x cs

/-- The sum of two polynomials. -/
def Poly.add : Poly → Poly → Poly
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => (a + b) :: Poly.add p q

/-- The polynomial times the constant `c`. -/
def Poly.scale (c : BitVec 32) (p : Poly) : Poly := p.map (c * ·)

/-- The product of two polynomials. -/
def Poly.mul : Poly → Poly → Poly
  | [], _ => []
  | a :: p, q => Poly.add (Poly.scale a q) (0 :: Poly.mul p q)

/-- The polynomial without its zero coefficients of highest degree. -/
def Poly.trim : Poly → Poly
  | [] => []
  | c :: cs =>
    match Poly.trim cs with
    | [] => if c = 0 then [] else [c]
    | t => c :: t

theorem Poly.eval_add (x : BitVec 32) : ∀ p q : Poly, (p.add q).eval x = p.eval x + q.eval x
  | [], q => by simp [Poly.add, Poly.eval]
  | a :: p, [] => by simp [Poly.add, Poly.eval]
  | a :: p, b :: q => by
    simp only [Poly.add, Poly.eval, Poly.eval_add x p q, BitVec.mul_add]
    ac_rfl

theorem Poly.eval_scale (x c : BitVec 32) : ∀ p : Poly, (p.scale c).eval x = c * p.eval x
  | [] => by simp [Poly.scale, Poly.eval, BitVec.mul_zero]
  | a :: p => by
    have h := Poly.eval_scale x c p
    simp only [Poly.scale, List.map_cons] at h ⊢
    simp only [Poly.eval, h, BitVec.mul_add]
    rw [← BitVec.mul_assoc, BitVec.mul_comm x c, BitVec.mul_assoc]

theorem Poly.eval_mul (x : BitVec 32) : ∀ p q : Poly, (p.mul q).eval x = p.eval x * q.eval x
  | [], q => by simp [Poly.mul, Poly.eval, BitVec.zero_mul]
  | a :: p, q => by
    simp only [Poly.mul, Poly.eval_add, Poly.eval_scale, Poly.eval, Poly.eval_mul x p q]
    rw [show (0 : BitVec 32) + x * (Poly.eval x p * Poly.eval x q) =
      x * (Poly.eval x p * Poly.eval x q) from BitVec.zero_add _]
    rw [BitVec.mul_comm (a + _), BitVec.mul_add, BitVec.mul_comm (q.eval x) a,
      BitVec.mul_comm (q.eval x), BitVec.mul_assoc]

theorem Poly.eval_trim (x : BitVec 32) : ∀ p : Poly, p.trim.eval x = p.eval x
  | [] => rfl
  | c :: cs => by
    have ih := Poly.eval_trim x cs
    simp only [Poly.trim]
    split
    · next h =>
      rw [h] at ih
      simp only [Poly.eval] at ih
      show _ = c + x * Poly.eval x cs
      have hz : x * (0 : BitVec 32) = 0 := BitVec.mul_zero
      have hc : c + (0 : BitVec 32) = c := BitVec.add_zero c
      rw [← ih, hz, hc]
      split
      · next hc => subst hc; rfl
      · simp [Poly.eval, BitVec.mul_zero]
    · next t h =>
      simp only [Poly.eval, ← ih]

/-! ## The shape: one variable, literals, `+` and `*` -/

/-- The coefficients of the polynomial in `x` that the expression computes, if it is built
from the variable `x`, literals, `+` and `*` only. -/
def Expr.polyIn (x : String) : Expr → Option Poly
  | .var n => if n = x then some [0, 1] else none
  | .lit c => some [c]
  | .add a b => match a.polyIn x, b.polyIn x with
    | some p, some q => some (p.add q)
    | _, _ => none
  | .mul a b => match a.polyIn x, b.polyIn x with
    | some p, some q => some (p.mul q)
    | _, _ => none
  | _ => none

/-- The first variable that an expression of `+`, `*`, variables and literals reads, from the
left. -/
def Expr.firstVar : Expr → Option String
  | .var n => some n
  | .add a b | .mul a b => match a.firstVar with
    | some n => some n
    | none => b.firstVar
  | _ => none

theorem Expr.reads_of_firstVar {x : String} : ∀ {e : Expr}, e.firstVar = some x → e.reads x = true
  | .var n, h => by simp_all [Expr.firstVar, Expr.reads]
  | .add a b, h | .mul a b, h => by
    simp only [Expr.firstVar] at h
    split at h
    · next n hn =>
      cases h
      simp [Expr.reads, Expr.reads_of_firstVar hn]
    · simp [Expr.reads, Expr.reads_of_firstVar h]
  | .lit _, h | .xor .., h | .and .., h | .or .., h | .not _, h | .shl .., h | .shr .., h
  | .rotl .., h | .rem .., h | .div .., h | .shlBy .., h | .shrBy .., h | .select .., h => by
    simp [Expr.firstVar] at h

/-- Where `x` is bound to `v`, the expression computes its polynomial at `v`. -/
theorem Expr.eval_polyIn {x : String} {env : Env} {mu : Bool} {v : BitVec 32}
    (hx : env.lookup x = some (mu, v)) : ∀ {e : Expr} {p : Poly}, e.polyIn x = some p →
      e.eval env = some (p.eval v)
  | .var n, p, h => by
    simp only [Expr.polyIn] at h
    split at h
    · next hn =>
      cases h
      subst hn
      simp [Expr.eval, hx, Poly.eval, BitVec.mul_zero]
    · cases h
  | .lit c, p, h => by
    simp only [Expr.polyIn, Option.some.injEq] at h
    subst h
    simp [Expr.eval, Poly.eval, BitVec.mul_zero]
  | .add a b, p, h => by
    simp only [Expr.polyIn] at h
    split at h
    · next pa pb ha hb =>
      cases h
      simp [Expr.eval, Expr.eval_polyIn hx ha, Expr.eval_polyIn hx hb, Poly.eval_add]
    · cases h
  | .mul a b, p, h => by
    simp only [Expr.polyIn] at h
    split at h
    · next pa pb ha hb =>
      cases h
      simp [Expr.eval, Expr.eval_polyIn hx ha, Expr.eval_polyIn hx hb, Poly.eval_mul]
    · cases h
  | .xor .., _, h | .and .., _, h | .or .., _, h | .not _, _, h | .shl .., _, h | .shr .., _, h
  | .rotl .., _, h | .rem .., _, h | .div .., _, h | .shlBy .., _, h | .shrBy .., _, h
  | .select .., _, h => by simp [Expr.polyIn] at h

/-- Where `x` is unbound, an expression of the shape that reads `x` has no value. -/
theorem Expr.eval_polyIn_none {x : String} {env : Env} (hx : env.lookup x = none) :
    ∀ {e : Expr} {p : Poly}, e.polyIn x = some p → e.reads x = true → e.eval env = none
  | .var n, p, h, hr => by
    simp only [Expr.reads, beq_iff_eq] at hr
    subst hr
    simp [Expr.eval, hx]
  | .lit c, _, _, hr => by simp [Expr.reads] at hr
  | .add a b, p, h, hr => by
    simp only [Expr.polyIn] at h
    split at h
    · next pa pb ha hb =>
      simp only [Expr.reads, Bool.or_eq_true] at hr
      rcases hr with hr | hr
      · simp [Expr.eval, Expr.eval_polyIn_none hx ha hr]
      · cases a.eval env <;> simp [Expr.eval, Expr.eval_polyIn_none hx hb hr, *]
    · cases h
  | .mul a b, p, h, hr => by
    simp only [Expr.polyIn] at h
    split at h
    · next pa pb ha hb =>
      simp only [Expr.reads, Bool.or_eq_true] at hr
      rcases hr with hr | hr
      · simp [Expr.eval, Expr.eval_polyIn_none hx ha hr]
      · cases a.eval env <;> simp [Expr.eval, Expr.eval_polyIn_none hx hb hr, *]
    · cases h
  | .xor .., _, h, _ | .and .., _, h, _ | .or .., _, h, _ | .not _, _, h, _ | .shl .., _, h, _
  | .shr .., _, h, _ | .rotl .., _, h, _ | .rem .., _, h, _ | .div .., _, h, _
  | .shlBy .., _, h, _ | .shrBy .., _, h, _ | .select .., _, h, _ => by simp [Expr.polyIn] at h

/-! ## Horner's form -/

/-- `x * e`, or `x` itself when `e` is the literal `1`. -/
def mulVar (x : String) : Expr → Expr
  | .lit c => if c = 1 then .var x else .mul (.var x) (.lit c)
  | e => .mul (.var x) e

/-- `e + c`, or `e` itself when `c` is `0`. -/
def addLit (e : Expr) (c : BitVec 32) : Expr := if c = 0 then e else .add e (.lit c)

/-- The polynomial in Horner's form, `x * (...) + c₀`, with `x` on the left of every product
and the literal on the right of every sum. -/
def hornerExpr (x : String) : Poly → Expr
  | [] => .lit 0
  | [c] => .lit c
  | c :: d :: ds => addLit (mulVar x (hornerExpr x (d :: ds))) c

theorem eval_mulVar {x : String} {env : Env} {mu : Bool} {v : BitVec 32}
    (hx : env.lookup x = some (mu, v)) {e : Expr} {w : BitVec 32} (he : e.eval env = some w) :
    (mulVar x e).eval env = some (v * w) := by
  unfold mulVar
  split
  · next c =>
    simp only [Expr.eval, Option.some.injEq] at he
    subst he
    split
    · next h => simp [Expr.eval, hx, h]
    · simp [Expr.eval, hx]
  · simp [Expr.eval, hx, he]

theorem eval_mulVar_none {x : String} {env : Env} (hx : env.lookup x = none) (e : Expr) :
    (mulVar x e).eval env = none := by
  unfold mulVar
  split
  · split <;> simp [Expr.eval, hx]
  · simp [Expr.eval, hx]

theorem eval_addLit {env : Env} {e : Expr} (c : BitVec 32) :
    (addLit e c).eval env = (e.eval env).map (· + c) := by
  unfold addLit
  split
  · next h => cases e.eval env <;> simp [h]
  · simp only [Expr.eval]
    cases e.eval env <;> rfl

/-- Where `x` is bound to `v`, the Horner form computes the polynomial at `v`. -/
theorem eval_hornerExpr {x : String} {env : Env} {mu : Bool} {v : BitVec 32}
    (hx : env.lookup x = some (mu, v)) : ∀ p : Poly, (hornerExpr x p).eval env = some (p.eval v)
  | [] => rfl
  | [c] => by simp [hornerExpr, Expr.eval, Poly.eval, BitVec.mul_zero]
  | c :: d :: ds => by
    rw [hornerExpr, eval_addLit, eval_mulVar hx (eval_hornerExpr hx (d :: ds))]
    simp only [Option.map_some', Poly.eval]
    rw [BitVec.add_comm]

/-- Where `x` is unbound, the Horner form of a polynomial of degree at least `1` has no value. -/
theorem eval_hornerExpr_none {x : String} {env : Env} (hx : env.lookup x = none)
    (c d : BitVec 32) (ds : Poly) : (hornerExpr x (c :: d :: ds)).eval env = none := by
  rw [hornerExpr, eval_addLit, eval_mulVar_none hx]
  rfl

/-! ## The rewrite of an expression -/

/-- The numbers of products and of sums in an expression. -/
def Expr.mulAdd : Expr → Nat × Nat
  | .var _ | .lit _ => (0, 0)
  | .add a b => (a.mulAdd.1 + b.mulAdd.1, a.mulAdd.2 + b.mulAdd.2 + 1)
  | .mul a b => (a.mulAdd.1 + b.mulAdd.1 + 1, a.mulAdd.2 + b.mulAdd.2)
  | _ => (0, 0)

/-- `h` has no more products and no more sums than `e`, and fewer of both together. -/
def fewerMulAdd (h e : Expr) : Bool :=
  h.mulAdd.1 ≤ e.mulAdd.1 && h.mulAdd.2 ≤ e.mulAdd.2 &&
    h.mulAdd.1 + h.mulAdd.2 < e.mulAdd.1 + e.mulAdd.2

/-- The Horner form of `e`, if `e` is a polynomial in its first variable (`Expr.polyIn`) of
degree at least `1` whose Horner form has fewer operations (`fewerMulAdd`). -/
def Expr.hornerOf? (e : Expr) : Option Expr :=
  match e.firstVar with
  | none => none
  | some x =>
    match e.polyIn x with
    | none => none
    | some p =>
      match p.trim with
      | c :: d :: ds =>
        if fewerMulAdd (hornerExpr x (c :: d :: ds)) e then some (hornerExpr x (c :: d :: ds))
        else none
      | _ => none

theorem Expr.eval_hornerOf? {e h : Expr} (hh : e.hornerOf? = some h) (env : Env) :
    h.eval env = e.eval env := by
  unfold Expr.hornerOf? at hh
  split at hh
  · cases hh
  · next x hfx =>
    split at hh
    · cases hh
    · next p hp =>
      split at hh
      · next c d ds ht =>
        split at hh
        · cases hh
          cases hl : env.lookup x with
          | none =>
            rw [eval_hornerExpr_none hl, Expr.eval_polyIn_none hl hp (Expr.reads_of_firstVar hfx)]
          | some b =>
            rw [eval_hornerExpr hl, ← ht, Poly.eval_trim, Expr.eval_polyIn hl hp]
        · cases hh
      · cases hh

/-- Horner's form, top-down: each maximal subexpression that `hornerOf?` rewrites is
replaced, and the others are rewritten inside. -/
def Expr.horner : Expr → Expr
  | .var n => .var n
  | .lit v => .lit v
  | .add a b => match (Expr.add a b).hornerOf? with
    | some h => h
    | none => .add a.horner b.horner
  | .mul a b => match (Expr.mul a b).hornerOf? with
    | some h => h
    | none => .mul a.horner b.horner
  | .sub a b => .sub a.horner b.horner
  | .xor a b => .xor a.horner b.horner
  | .and a b => .and a.horner b.horner
  | .or a b => .or a.horner b.horner
  | .not a => .not a.horner
  | .shl a k => .shl a.horner k
  | .shr a k => .shr a.horner k
  | .rotl a k => .rotl a.horner k
  | .rem a b => .rem a.horner b.horner
  | .div a b => .div a.horner b.horner
  | .shlBy a b => .shlBy a.horner b.horner
  | .shrBy a b => .shrBy a.horner b.horner
  | .select op a b t f => .select op a.horner b.horner t.horner f.horner

/-- The number of subexpressions that `Expr.horner` replaces by their Horner form. -/
def Expr.hornerCount : Expr → Nat
  | .var _ | .lit _ => 0
  | .add a b => match (Expr.add a b).hornerOf? with
    | some _ => 1
    | none => a.hornerCount + b.hornerCount
  | .mul a b => match (Expr.mul a b).hornerOf? with
    | some _ => 1
    | none => a.hornerCount + b.hornerCount
  | .sub a b | .xor a b | .and a b | .or a b | .rem a b | .div a b | .shlBy a b | .shrBy a b =>
    a.hornerCount + b.hornerCount
  | .not a | .shl a _ | .shr a _ | .rotl a _ => a.hornerCount
  | .select _ a b t f => a.hornerCount + b.hornerCount + t.hornerCount + f.hornerCount

/-- Horner's form keeps the value in every environment, including where there is none. -/
theorem Expr.eval_horner (env : Env) : ∀ e : Expr, e.horner.eval env = e.eval env
  | .var _ | .lit _ => rfl
  | .add a b => by
    simp only [Expr.horner]
    split
    · next h hh => exact Expr.eval_hornerOf? hh env
    · simp only [Expr.eval, Expr.eval_horner env a, Expr.eval_horner env b]
  | .mul a b => by
    simp only [Expr.horner]
    split
    · next h hh => exact Expr.eval_hornerOf? hh env
    · simp only [Expr.eval, Expr.eval_horner env a, Expr.eval_horner env b]
  | .sub a b | .xor a b | .and a b | .or a b | .rem a b | .div a b | .shlBy a b | .shrBy a b => by
    simp only [Expr.horner, Expr.eval, Expr.eval_horner env a, Expr.eval_horner env b]
  | .not a | .shl a _ | .shr a _ | .rotl a _ => by
    simp only [Expr.horner, Expr.eval, Expr.eval_horner env a]
  | .select op a b t f => by
    simp only [Expr.horner, Expr.eval, Expr.eval_horner env a, Expr.eval_horner env b,
      Expr.eval_horner env t, Expr.eval_horner env f]

/-! ## Statements -/

mutual
/-- Horner's form in the expressions of a statement, and in the statements of a loop body. -/
def Stmt.horner : Stmt → Stmt
  | .decl n e => .decl n e.horner
  | .assign n e => .assign n e.horner
  | .loop i c body => .loop i c (hornerStmts body)

def hornerStmts : List Stmt → List Stmt
  | [] => []
  | s :: ss => s.horner :: hornerStmts ss
end

mutual
/-- The number of subexpressions of a statement that `Stmt.horner` replaces. -/
def Stmt.hornerCount : Stmt → Nat
  | .decl _ e | .assign _ e => e.hornerCount
  | .loop _ _ body => hornerStmtsCount body

def hornerStmtsCount : List Stmt → Nat
  | [] => 0
  | s :: ss => s.hornerCount + hornerStmtsCount ss
end

mutual
theorem Stmt.exec_horner : ∀ (s : Stmt) (env : Env), s.horner.exec env = s.exec env
  | .decl n e, env => by simp only [Stmt.horner, Stmt.exec, Expr.eval_horner]
  | .assign n e, env => by simp only [Stmt.horner, Stmt.exec, Expr.eval_horner]
  | .loop i c body, env => by
    have h : ∀ k env', loopIter i (hornerStmts body) k env' = loopIter i body k env' := by
      intro k env'
      simp only [loopIter, execStmts_hornerStmts body]
    simp only [Stmt.horner, Stmt.exec_loop]
    exact congrArg (fun step => forRange step c env) (funext fun k => funext fun env' => h k env')

/-- Horner's form in the statements keeps every run, in every environment. -/
theorem execStmts_hornerStmts : ∀ (ss : List Stmt) (env : Env),
    execStmts env (hornerStmts ss) = execStmts env ss
  | [], _ => rfl
  | s :: ss, env => by
    simp only [hornerStmts, execStmts, Stmt.exec_horner s env]
    cases s.exec env with
    | none => rfl
    | some env' => exact execStmts_hornerStmts ss env'
end

/-! ## Checks on small expressions -/

private def x : Expr := .var "x"

-- `3x³ + 5x² + 7x + 11`, written as a sum of terms: 6 products and 3 sums. Horner's form
-- has 3 products and 3 sums.
private def cubic : Expr :=
  .add (.add (.add (.mul (.mul (.mul x x) x) (.lit 3)) (.mul (.mul x x) (.lit 5))) (.mul x (.lit 7)))
    (.lit 11)

#guard cubic.polyIn "x" = some [11, 7, 5, 3]
#guard cubic.horner =
  .add (.mul x (.add (.mul x (.add (.mul x (.lit 3)) (.lit 5))) (.lit 7))) (.lit 11)
#guard cubic.mulAdd = (6, 3) && cubic.horner.mulAdd = (3, 3) && cubic.hornerCount = 1
#guard [0, 1, 2, 0x10000, 0xFFFFFFFF].all fun v : BitVec 32 =>
  cubic.horner.eval [("x", false, v)] = cubic.eval [("x", false, v)]

-- Terms that cancel modulo `2^32`: `x·x·2^31 + x·x·2^31 + x` is `x`; the zero coefficients of
-- highest degree are dropped (`Poly.trim`), and the Horner form is the variable itself.
private def cancels : Expr :=
  .add (.add (.mul (.mul x x) (.lit 0x80000000)) (.mul (.mul x x) (.lit 0x80000000))) x

#guard cancels.horner = x
#guard [0, 3, 0xFFFFFFFF].all fun v : BitVec 32 =>
  cancels.horner.eval [("x", false, v)] = cancels.eval [("x", false, v)]

-- Not rewritten: a polynomial already in Horner's form, a product of sums whose expansion has
-- more operations (`(x + 1) * (x + 1)`: 1 product and 2 sums; `x * (x + 2) + 1`: 1 and 2, not
-- fewer), `x + x + x` (as `x * 3` it would trade two sums for a product), two variables, and
-- a polynomial without a variable (constant folding's case).
#guard cubic.horner.horner = cubic.horner
#guard (Expr.mul (.add x (.lit 1)) (.add x (.lit 1))).hornerCount = 0
#guard (Expr.add (.add x x) x).hornerCount = 0
#guard (Expr.add (.mul x x) (.mul (.var "y") (.var "y"))).hornerCount = 0
#guard (Expr.add (.mul (.lit 2) (.lit 3)) (.lit 1)).hornerCount = 0

-- Where `x` is unbound, neither has a value.
#guard cubic.horner.eval [] = none && cubic.eval [] = none

-- Inside another operation: the polynomial operand of a `^` is rewritten, the `^` is kept.
#guard (Expr.xor cubic (.var "y")).horner = .xor cubic.horner (.var "y")

/-! ## Negative controls

A wrong recognizer: reading `x * x` as `2x` (adding exponents as coefficients) gives other
values, and the sample above tells it apart. A test on samples is not a proof; the proof is
`Expr.eval_horner`. -/

/-- Wrong: the product of two polynomials as their sum. -/
private def wrongMul : Expr → Option Poly
  | .var n => if n = "x" then some [0, 1] else none
  | .lit c => some [c]
  | .add a b => do pure ((← wrongMul a).add (← wrongMul b))
  | .mul a b => do pure ((← wrongMul a).add (← wrongMul b))
  | _ => none

#guard !([0, 1, 2, 0x10000, 0xFFFFFFFF].all fun v : BitVec 32 =>
  ((wrongMul cubic).map fun p => (hornerExpr "x" p.trim).eval [("x", false, v)]) =
    some (cubic.eval [("x", false, v)]))

end Evidentc.Ir
