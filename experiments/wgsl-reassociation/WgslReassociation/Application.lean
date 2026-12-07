import WgslReassociation.Controls
import TwoSum.Programs
import PosterizeF32.Kernel
import PosterizeF32.Floor
import F32Transcendentals.LogKernel
import F32Transcendentals.SinCos
import F32Transcendentals.Rings
import Dimensioned.Instance
import Evidentc.Ir.Exp

/-!
# H5: the functions examined, and the lengths of their maximal chains

`examined` lists the `Wgsl.F32FnDef`s that the generators of `two-sum`, `posterize-f32`,
`f32-transcendentals` and `dimensioned-quantities` print, read from their Lean definitions, and
the shared library's `Evidentc.Ir.Exp.program` lowered by `toWgsl` (PREREGISTRATION.md,
section 6). `chains` lists the maximal chains of `+` and `*` of an expression with their
lengths (section 3.3). The generator (`Main.lean`) prints them with `exposed`,
`fnExposedInlined` and the WGSL text, which `check_exposure.py` reads independently.
-/

namespace WgslReassociation

open Evidentc Evidentc.Wgsl

/-- The maximal chains of `+` and `*` in `e`, as (operator, length); `parent` is the operator
of the chain `e` continues, if any. -/
def chains (parent : Option BinOp) : Expr → List (BinOp × Nat)
  | .paren a => chains parent a
  | .bin o a b =>
    (if chainOp o && parent != some o then [(o, chainLen o (.bin o a b))] else []) ++
      chains (some o) a ++ chains (some o) b
  | .neg a | .f32Of a | .sqrt a | .trunc a | .floor a | .u32Of a | .bitcastF32 a => chains none a
  | .select _ a b t f => chains none a ++ chains none b ++ chains none t ++ chains none f
  | _ => []

/-- The chains of the `let` initializers and the result of `f`. -/
def fnChains (f : F32FnDef) : List (BinOp × Nat) :=
  (f.lets.map (·.2) ++ [f.result]).flatMap (chains none)

/-- What the `let`s inlined contribute, kept per `let` instead of copied (copying grows
exponentially with nested `let`s): the chain lengths of its inlined initializer under `+` and
`*`, and its distinct maximal chains for a parent that is none, `+` or `*`. -/
structure LetSummary where
  lenAdd : Nat
  lenMul : Nat
  kinds : List (List (BinOp × Nat))

/-- `chainLen` of the expression with its `let` variables inlined. -/
def lenI (m : List (String × LetSummary)) (op : BinOp) : Expr → Nat
  | .var n => match m.lookup n with
    | some s => if op == .add then s.lenAdd else if op == .mul then s.lenMul else 1
    | none => 1
  | .paren a => lenI m op a
  | .bin o a b => if o = op then lenI m op a + lenI m op b else 1
  | _ => 1

/-- The distinct maximal chains of the expression with its `let` variables inlined. -/
def kindsI (m : List (String × LetSummary)) (parent : Option BinOp) :
    Expr → List (BinOp × Nat)
  | .var n => match m.lookup n with
    | some s => s.kinds.getD (if parent == some .add then 1 else if parent == some .mul then 2
      else 0) []
    | none => []
  | .paren a => kindsI m parent a
  | .bin o a b => ((if chainOp o && parent != some o then [(o, lenI m o (.bin o a b))] else []) ++
      kindsI m (some o) a ++ kindsI m (some o) b).eraseDups
  | .neg a | .f32Of a | .sqrt a | .trunc a | .floor a | .u32Of a | .bitcastF32 a =>
    kindsI m none a
  | .select _ a b t f =>
    (kindsI m none a ++ kindsI m none b ++ kindsI m none t ++ kindsI m none f).eraseDups
  | _ => []

/-- The distinct maximal chains of `f` with its `let`s inlined, for the initializers and the
result. -/
def fnChainsInlined (f : F32FnDef) : List (BinOp × Nat) :=
  let step := fun (acc : List (String × LetSummary) × List (BinOp × Nat)) (p : String × Expr) =>
    let (m, ks) := acc
    let s : LetSummary := ⟨lenI m .add p.2, lenI m .mul p.2,
      [kindsI m none p.2, kindsI m (some .add) p.2, kindsI m (some .mul) p.2]⟩
    ((p.1, s) :: m, ks ++ s.kinds.head!)
  let (m, ks) := f.lets.foldl step ([], [])
  (ks ++ kindsI m none f.result).eraseDups

/-- The functions examined: (experiment, function). -/
def examined : List (String × F32FnDef) :=
  [("two-sum", TwoSum.fastWgsl), ("two-sum", TwoSum.twoWgsl), ("two-sum", TwoSum.dekkerWgsl),
    ("posterize-f32", PosterizeF32.posterizeWgsl), ("posterize-f32", PosterizeF32.floorWgsl),
    ("posterize-f32", PosterizeF32.fractWgsl),
    ("f32-transcendentals", F32Transcendentals.logWgsl),
    ("f32-transcendentals", F32Transcendentals.SinCos.sinWgsl),
    ("f32-transcendentals", F32Transcendentals.SinCos.cosWgsl),
    ("f32-transcendentals", F32Transcendentals.Rings.ringsWgsl),
    ("dimensioned-quantities", Dimensioned.rayleighWgsl),
    ("evidentc", Ir.Exp.program.toWgsl "exp_f32")]

end WgslReassociation
