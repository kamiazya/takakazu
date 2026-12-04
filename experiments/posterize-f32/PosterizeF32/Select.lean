import Evidentc.Ir
import PosterizeF32.Compare

/-!
# A sibling of the `f32` IR with a comparison and a choice

The `f32` expressions of the evidentc library (`Evidentc.Ir.FExpr`) have no comparison. This
module adds one without changing the library: an `SExpr` is an `FExpr` (`SExpr.leaf`) or the
choice `selectLt a b t f` of one of two `SExpr`s, which is `t` if `a < b` and `f` otherwise. An
`SProgram` has typed parameters, `SExpr` declarations and an `SExpr` result; it has no `u32`
statements. Leaves are evaluated, checked and lowered by the library itself (`FExpr.evalWith`,
`FExpr.checked`, `FExpr.toRust`, `FExpr.toWgsl`). This sibling IR is incubating in this
experiment; it would move into the library only through `docs/placement-policy.md`.

## Comparison

The one `f32` comparison is `a < b`, and its one use is the choice `selectLt a b t f` of one of
two `f32` values, which evaluates all four operands, as the `u32` `select` of the library does.
Over every interface it is `CmpOps.lt`; in `CmpOps.rne` it is IEEE 754 compareQuietLess
(`F32Cmp.lt`): false when either operand is a NaN (`F32Cmp.lt_of_isNaN_left`,
`F32Cmp.lt_of_isNaN_right`), false on two zeros of either sign (`F32Cmp.lt_zero_zero`), and
otherwise the order of the values, with `-∞` below and `+∞` above every finite value
(`F32Cmp.neg_inf_lt_of_isFinite`, `F32Cmp.lt_inf_of_isFinite`). The chosen value is returned
unchanged, NaN, infinity or signed zero, so nothing is rounded. `a ≤ b`, `a > b` and `a ≥ b`
are written by exchanging the operands or the two values; this changes the result only where
an operand is a NaN, which `<` keeps apart from every other value. `min`, `max` and `clamp` are
not primitives: they are `selectLt` (`SExpr.min`, `SExpr.max`, `SExpr.clamp`, whose values are
`SExpr.min_evalWith`, `SExpr.max_evalWith`, `SExpr.clamp_evalWith`), with `min` and `max` as
WGSL defines them through `<`, and both lowerings print that comparison and choice, not a
built-in function of the target. The built-ins differ from each other and from these on a
NaN, on two zeros of different signs and, for WGSL's `clamp`, when `lo > hi` (see
`SExpr.min`).

## Check

`SExpr.checked`: every leaf is `FExpr.checked`, and one operand of the comparison of every
`selectLt` reads a variable (`SExpr.hasVar`). The second rule keeps every comparison out of
WGSL's const-expressions, where it would compare `AbstractFloat` values, and gives the literal
it compares the type `f32` in Rust, where a comparison of two literals would default to `f64`.
The target semantics of this experiment (`PosterizeF32.RustSel`, `PosterizeF32.WgslSel`) give no
value to a comparison without a variable, so the lowering theorems need the rule; it is enforced
by `SProgram.checked`, which the checked lowerings run, not only stated here. A `selectLt` reads a
variable when one of its two values does, which in Rust is what gives it the type `f32` by itself.

This module depends on Lean core and evidentc only.
-/

namespace PosterizeF32

open Evidentc Evidentc.Ir

/-- An `f32` expression of the library, or a choice on the comparison `<`. -/
inductive SExpr where
  /-- An `f32` expression of the library. -/
  | leaf (e : FExpr)
  /-- `t` if `a < b`, otherwise `f` (`CmpOps.lt`; in `CmpOps.rne`, `F32Cmp.lt`, IEEE 754
  compareQuietLess: false when `a` or `b` is a NaN, and false on two zeros of either sign). All
  four operands are evaluated, and the value is one of `t` and `f`, unchanged: nothing is
  rounded. -/
  | selectLt (a b t f : SExpr)
  deriving Repr, DecidableEq

/-- A program with `f32` result: typed parameters, `SExpr` declarations `(name, init)` in order,
and a result. Unlike `Evidentc.Ir.F32Program`, it has no `u32` statements. -/
structure SProgram where
  params : List (String × Ty)
  decls : List (String × SExpr)
  result : SExpr
  deriving Repr, DecidableEq

/-- `min a b`: `b` if `b < a`, otherwise `a`, a `selectLt` (`SExpr.min_evalWith`). It is the
definition of `min(a, b)` in WGSL (W3C Candidate Recommendation Draft, 28 November 2026,
§ 17.5.42) with `<` read as `CmpOps.lt`. In `CmpOps.rne` it is `a` when either operand is a NaN
(`F32Cmp.lt_of_isNaN_left`, `F32Cmp.lt_of_isNaN_right`) and on two zeros, whose signs it keeps
(`F32Cmp.lt_zero_zero`: `min (-0) (+0)` is `-0`, `min (+0) (-0)` is `+0`). This is neither IEEE
754 minimum nor minimumNumber, and not Rust's `f32::min`, which returns the operand that is not a
NaN: both lowerings print the comparison and the choice, `if b < a { b } else { a }` and
`select(a, b, b < a)`, never a built-in `min`. `a` and `b` are each printed twice, so an operand
that is not a variable or a literal is better bound by a declaration first. -/
def SExpr.min (a b : SExpr) : SExpr := .selectLt b a b a

/-- `max a b`: `b` if `a < b`, otherwise `a`, a `selectLt` (`SExpr.max_evalWith`); the definition
of `max(a, b)` in WGSL (§ 17.5.41) with `<` read as `CmpOps.lt`. As for `SExpr.min`, in
`CmpOps.rne` it is `a` when either operand is a NaN and on two zeros, and it is printed as the
comparison and the choice. -/
def SExpr.max (a b : SExpr) : SExpr := .selectLt a b b a

/-- `clamp x lo hi`: `hi` if `hi < x`, otherwise `lo` if `x < lo`, otherwise `x`
(`SExpr.clamp_evalWith`). In `CmpOps.rne` this is `min (max x lo) hi` unless `hi < lo`
(`SExpr.clamp_eval_min_max`), which is one of the two values that WGSL allows its `clamp` on
floating-point types (§ 17.5.10: `min(max(e, low), high)` or the median of the three values).
Rust's `f32::clamp` panics when `lo > hi` or when `lo` or `hi` is a NaN, and computes the same
value otherwise; this `clamp` never panics: a NaN `x` gives `x`, and a NaN bound is never chosen.
`x` is printed three times and `lo` and `hi` twice, so an operand that is not a variable or a
literal is better bound by a declaration first. -/
def SExpr.clamp (x lo hi : SExpr) : SExpr := .selectLt hi x hi (SExpr.max x lo)

section F32

variable {F : Type} (ops : CmpOps F)

/-- The value of an expression: `env` holds the `u32` variables, `fenv` the `f32` variables,
the head innermost. A leaf has its value in the library (`FExpr.evalWith`). -/
def SExpr.evalWith (env : Env) (fenv : List (String × F)) : SExpr → Option F
  | .leaf e => e.evalWith ops.toBinary32Ops env fenv
  | .selectLt a b t f => do
    let x ← a.evalWith env fenv
    let y ← b.evalWith env fenv
    let vt ← t.evalWith env fenv
    let vf ← f.evalWith env fenv
    pure (if ops.lt x y then vt else vf)

/-- Run the declarations: each initializer is evaluated once, and its value is bound in front
of `fenv`, where the later declarations and the result read it. -/
def execSDecls (env : Env) : List (String × SExpr) → List (String × F) → Option (List (String × F))
  | [], fenv => some fenv
  | (n, e) :: ds, fenv => do execSDecls env ds ((n, ← e.evalWith ops env fenv) :: fenv)

/-- The value the program returns on `args`, over the interface `ops`; the parameters are bound
as in the library (`Evidentc.Ir.bindParams`). -/
def SProgram.evalWith (p : SProgram) (args : List (BitVec 32 ⊕ F)) : Option F :=
  if (p.params.map (·.1)).Nodup then do
    let (env, fenv) ← bindParams p.params args
    let fenv ← execSDecls ops env p.decls fenv
    p.result.evalWith ops env fenv
  else none

/-- `min a b` over every interface: `b` if `b < a`, otherwise `a`. -/
theorem SExpr.min_evalWith (env : Env) (fenv : List (String × F)) (a b : SExpr) :
    (SExpr.min a b).evalWith ops env fenv = (do
      let x ← a.evalWith ops env fenv
      let y ← b.evalWith ops env fenv
      pure (if ops.lt y x then y else x)) := by
  simp only [SExpr.min, SExpr.evalWith]
  cases a.evalWith ops env fenv <;> cases b.evalWith ops env fenv <;> rfl

/-- `max a b` over every interface: `b` if `a < b`, otherwise `a`. -/
theorem SExpr.max_evalWith (env : Env) (fenv : List (String × F)) (a b : SExpr) :
    (SExpr.max a b).evalWith ops env fenv = (do
      let x ← a.evalWith ops env fenv
      let y ← b.evalWith ops env fenv
      pure (if ops.lt x y then y else x)) := by
  simp only [SExpr.max, SExpr.evalWith]
  cases a.evalWith ops env fenv <;> cases b.evalWith ops env fenv <;> rfl

/-- `clamp x lo hi` over every interface: `hi` if `hi < x`, otherwise `lo` if `x < lo`,
otherwise `x`. -/
theorem SExpr.clamp_evalWith (env : Env) (fenv : List (String × F)) (x lo hi : SExpr) :
    (SExpr.clamp x lo hi).evalWith ops env fenv = (do
      let v ← x.evalWith ops env fenv
      let l ← lo.evalWith ops env fenv
      let h ← hi.evalWith ops env fenv
      pure (if ops.lt h v then h else if ops.lt v l then l else v)) := by
  simp only [SExpr.clamp, SExpr.max, SExpr.evalWith]
  cases x.evalWith ops env fenv <;> cases lo.evalWith ops env fenv <;>
    cases hi.evalWith ops env fenv <;> rfl

end F32

/-- The value the program returns on `args` (`u32` arguments and `f32` bit patterns), in
IEEE 754 binary32 with round-to-nearest-even and compareQuietLess (`CmpOps.rne`). -/
def SProgram.eval (p : SProgram) (args : List (BitVec 32 ⊕ BitVec 32)) : Option (BitVec 32) :=
  p.evalWith CmpOps.rne args

/-- In `CmpOps.rne`, `clamp x lo hi` is `min (max x lo) hi` whenever `hi < lo` is false (for
`lo ≤ hi`, and when a bound is a NaN), by the transitivity of `<` (`F32Cmp.lt_trans`). -/
theorem SExpr.clamp_eval_min_max (env : Env) (fenv : List (String × BitVec 32)) (x lo hi : SExpr)
    (h : ∀ l u, lo.evalWith CmpOps.rne env fenv = some l → hi.evalWith CmpOps.rne env fenv = some u →
      F32Cmp.lt u l = false) :
    (SExpr.clamp x lo hi).evalWith CmpOps.rne env fenv =
      (SExpr.min (SExpr.max x lo) hi).evalWith CmpOps.rne env fenv := by
  simp only [SExpr.clamp, SExpr.min, SExpr.max, SExpr.evalWith]
  cases hx : x.evalWith CmpOps.rne env fenv <;> cases hl : lo.evalWith CmpOps.rne env fenv <;>
    cases hh : hi.evalWith CmpOps.rne env fenv <;> try rfl
  next v l u =>
  have hul := h l u hl hh
  show some _ = some _
  congr 1
  show (if F32Cmp.lt u v then u else if F32Cmp.lt v l then l else v) =
    (if F32Cmp.lt u (if F32Cmp.lt v l then l else v) then u
      else if F32Cmp.lt v l then l else v)
  by_cases hvl : F32Cmp.lt v l = true
  · by_cases huv : F32Cmp.lt u v = true
    · simp [hvl, huv, F32Cmp.lt_trans huv hvl] at hul ⊢
    · simp [hvl, huv, hul]
  · simp [hvl]

/-! ## Check -/

/-- The expression reads a variable: a leaf that does (`FExpr.hasVar`), or a choice one of
whose two values does. -/
def SExpr.hasVar : SExpr → Bool
  | .leaf e => e.hasVar
  | .selectLt _ _ t f => t.hasVar || f.hasVar

/-- Every leaf is `FExpr.checked`, and an operand of the comparison of every `selectLt` reads a
variable. -/
def SExpr.checked : SExpr → Bool
  | .leaf e => e.checked
  | .selectLt a b t f => (a.hasVar || b.hasVar) && a.checked && b.checked && t.checked && f.checked

/-- Every name that the expression reads is in scope (`FExpr.within` at each leaf). -/
def SExpr.within (us fs : List String) : SExpr → Bool
  | .leaf e => e.within us fs
  | .selectLt a b t f => a.within us fs && b.within us fs && t.within us fs && f.within us fs

/-- The expression reads the `f32` variable `n` (`FExpr.reads` at each leaf). -/
def SExpr.reads (n : String) : SExpr → Bool
  | .leaf e => e.reads n
  | .selectLt a b t f => a.reads n || b.reads n || t.reads n || f.reads n

/-- Every declaration reads only names in scope, the `u32` variables `us`, the `f32` variables
`fs` and the earlier declarations, and so does the result `r`. -/
def sDeclsInScope (us fs : List String) (r : SExpr) : List (String × SExpr) → Bool
  | [] => r.within us fs
  | (n, e) :: ds => e.within us fs && sDeclsInScope us (n :: fs) r ds

/-- Every declaration of `ds` is read by a later declaration or by the result `r` (rustc's
`unused_variables` lint, which `-D warnings` makes an error, rejects one that is not). -/
def sDeclsRead (r : SExpr) : List (String × SExpr) → Bool
  | [] => true
  | (n, _) :: ds => (ds.any (·.2.reads n) || r.reads n) && sDeclsRead r ds

/-- The names of the parameters and of the declarations. -/
def SProgram.names (p : SProgram) : List String :=
  p.params.map (·.1) ++ p.decls.map (·.1)

/-- Every declaration and the result are `SExpr.checked`; the names of the parameters and the
declarations are distinct and each is `Evidentc.Target.validName` (an identifier in Rust and
WGSL, and not a predeclared identifier of WGSL); every declaration is read; every name read is in
scope (the `u32` parameters in conversions, the `f32` parameters and the earlier declarations).
The rules on names are those of `Evidentc.Ir.F32Program.checked` for a program without `u32`
statements. -/
def SProgram.checked (p : SProgram) : Bool :=
  p.decls.all (·.2.checked) && p.result.checked && decide p.names.Nodup &&
    p.names.all Target.validName && sDeclsRead p.result p.decls &&
    sDeclsInScope ((p.params.filter (·.2 == .u32)).map (·.1))
      ((p.params.filter (·.2 == .f32)).map (·.1)) p.result p.decls

theorem SProgram.checked_decls {p : SProgram} (h : p.checked = true) :
    ∀ d ∈ p.decls, d.2.checked = true := by
  simp only [SProgram.checked, Bool.and_eq_true, List.all_eq_true] at h
  exact h.1.1.1.1.1

theorem SProgram.checked_result {p : SProgram} (h : p.checked = true) :
    p.result.checked = true := by
  simp only [SProgram.checked, Bool.and_eq_true] at h
  exact h.1.1.1.1.2

/-- The error of the checked lowerings on an `SProgram` that is not checked. -/
def SProgram.uncheckedMessage : String :=
  "not checked: a leaf is not Evidentc.Ir.FExpr.checked, or an f32 comparison has no " ++
  "variable in either operand, or two parameters or declarations have the same name, or a " ++
  "name is not a valid identifier, or a declaration is not read, or a name is read out of scope"

-- Comparison and choice (`selectLt`): `t` if `a < b`, otherwise `f`; false on a NaN and on two
-- zeros. `w` is 0.5 (0x3F000000), -0 (0x80000000), a NaN (0x7FC00000) or -∞ (0xFF800000).
private def w : SExpr := .leaf (.var "w")
private def lit (m e : Nat) : SExpr := .leaf (.lit m e)
private def prog (r : SExpr) : SProgram := ⟨[("w", .f32)], [], r⟩
#guard (prog (.selectLt w (lit 0 0) (lit 1 0) w)).eval [.inr 0x3F000000] = some 0x3F000000
#guard (prog (.selectLt w (lit 0 0) (lit 1 0) w)).eval [.inr 0x80000000] = some 0x80000000
#guard (prog (.selectLt w (lit 0 0) (lit 1 0) w)).eval [.inr 0x7FC00000] = some 0x7FC00000
#guard (prog (.selectLt w (lit 0 0) (lit 1 0) w)).eval [.inr 0xFF800000] = some 0x3F800000
-- The check: a comparison needs a variable in one of its operands, and names must be in scope.
#guard (prog (.selectLt w (lit 5 1) (lit 0 0) (lit 1 0))).checked
#guard (prog (.selectLt (lit 0 0) (lit 5 1) w w)).checked = false
#guard (prog (.selectLt w (lit 0 0) (lit 1 0) (.leaf (.var "v")))).checked = false
#guard (SProgram.mk [("w", .f32)] [("m", w), ("m", w)] (.leaf (.var "m"))).checked = false
#guard (SProgram.mk [("w", .f32)] [("m", w)] w).checked = false
-- `min`, `max` and `clamp` keep the first operand on a NaN and the sign of a zero: `min w 0` is
-- `w` for `w = -0` and a NaN; `max 0 w` is `+0` for `w = -0`; `clamp w 0 1` is the NaN for a NaN,
-- `1` for `+∞`, `+0` for `-∞`, and `w` for `-0`.
#guard (prog (.min w (lit 0 0))).eval [.inr 0x80000000] = some 0x80000000
#guard (prog (.min w (lit 0 0))).eval [.inr 0x7FC00000] = some 0x7FC00000
#guard (prog (.min (lit 0 0) w)).eval [.inr 0x7FC00000] = some 0x00000000
#guard (prog (.max (lit 0 0) w)).eval [.inr 0x80000000] = some 0x00000000
#guard [(0x7FC00000, 0x7FC00000), (0x7F800000, 0x3F800000), (0xFF800000, 0x00000000),
  (0x80000000, 0x80000000), (0x3F000000, 0x3F000000), (0x40000000, 0x3F800000)].all fun (x, r) =>
  (prog (.clamp w (lit 0 0) (lit 1 0))).eval [.inr x] = some r
#guard (prog (.clamp w (lit 0 0) (lit 1 0))).checked

end PosterizeF32
