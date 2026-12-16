import Evidentc.Ir.RustLower
import Evidentc.Ir.WgslLower

/-!
# Unary minus in the printed Rust and WGSL

The `f32` expressions below, with negation (`Evidentc.Ir.FExpr.neg`) where a missing
parenthesis would change the tree (`(-x).sqrt()` against `-x.sqrt()`, `-(-x)` against WGSL's
token `--`, `-(n as f32)`, `a - -b`, a negated literal), and pseudo-random nested ones, are
lowered by the shared lowerings and printed. `check.sh` parses the text back (syn for Rust,
naga for WGSL) and compares the tree with the AST it was printed from, in the canonical forms
`rustForm` and `wgslForm`, where parentheses count only through the tree they give.

WGSL evaluates a constant subexpression before the shader runs, and naga folds it into a
literal, so `wgslForm` writes a constant made of literals and negations as the bits of its
value in `Binary32.rne` (the literals here are exact binary32 values).
-/

namespace F32NegPrint

open Evidentc Evidentc.Ir

/-- The parameters of every function. -/
def params : List (String × Ty) := [("x", .f32), ("a", .f32), ("b", .f32), ("n", .u32)]

/-- The function whose result is `e`. -/
def prog (e : FExpr) : F32Program := ⟨params, [], [], e⟩

/-- The expressions that the printers must parenthesize, or not, around a negation. -/
def fixed : List FExpr :=
  [.sqrt (.neg (.var "x")), .neg (.sqrt (.var "x")), .trunc (.neg (.var "x")),
    .floor (.neg (.var "x")), .neg (.neg (.var "x")), .neg (.neg (.neg (.var "x"))),
    .neg (.ofU32 (.var "n")), .sub (.var "a") (.neg (.var "b")),
    .neg (.add (.var "a") (.var "b")), .mul (.var "x") (.neg (.lit 15 1)), .neg (.lit 15 1),
    .neg (.neg (.lit 25 2)), .add (.var "x") (.neg (.lit 0 0)),
    .neg (.selectLt (.var "x") (.neg (.lit 5 0)) (.neg (.var "a")) (.var "b"))]

/-- Each of them is checked, so its Rust and WGSL functions have the IR's value
(`Ir.F32Program.toRust?_eval`, `Ir.F32Program.toWgsl?_eval`). -/
theorem fixed_checked : fixed.all (fun e => (prog e).checked) = true := by decide

/-- The next state of a linear congruential generator. -/
def next (s : Nat) : Nat := (s * 1103515245 + 12345) % 2 ^ 31

/-- A pseudo-random expression of depth at most `d` from the state `s`, and the next state. -/
def gen : Nat → Nat → FExpr × Nat
  | 0, s => (if s % 3 = 0 then .lit ([15, 5, 25, 0][s / 3 % 4]!) ([1, 0, 2, 0][s / 3 % 4]!)
      else .var (["x", "a", "b"][s / 3 % 3]!), next s)
  | d + 1, s =>
    let (l, s1) := gen d (next s)
    let (r, s2) := gen d s1
    let (t, s3) := gen d s2
    let (f, s4) := gen d s3
    (match s % 14 with
      | 0 | 1 | 2 => .neg l | 3 => .add l r | 4 => .sub l r | 5 => .mul l r | 6 => .div l r
      | 7 => .sqrt l | 8 => .floor l | 9 => .trunc l | 10 => .ofU32 (.var "n")
      | 11 => .selectLt l r t f
      | 12 => .ofBits (.shl (.ofF32 (["x", "a", "b"][s / 14 % 3]!)) ([23, 0, 31][s / 42 % 3]!))
      | _ => (gen 0 s).1, s4)

/-- The checked ones of 60 pseudo-random expressions of depth at most 4. -/
def random : List FExpr :=
  ((List.range 60).map fun i => (gen 4 (next (i + 1))).1).filter fun e => (prog e).checked

def cases : List FExpr := fixed ++ random

-- The numbers that README.md states; check.sh step 6 counts the printed functions.
#guard fixed.length = 14
#guard random.length = 47

def binName : String → String
  | "+" => "add" | "-" => "sub" | "*" => "mul" | "/" => "div" | "<<" => "shl" | t => s!"other:{t}"

/-- The tree of a Rust expression, without parentheses. A node kind that the cases do not have
is written with its constructor, `(other:<name>)`, and the parse check writes the kinds it does
not handle as `(other:syn:<kind>)` or `(other:naga:<kind>)`, so no two of them are equal. -/
def rustForm : Rust.Expr → String
  | .var n => s!"(var {n})"
  | .f32Lit m e => let (i, f) := decimalParts m e; s!"(f32 {i}.{f})"
  | .paren a => rustForm a
  | .bin op a b => s!"(bin {binName op.token} {rustForm a} {rustForm b})"
  | .neg a => s!"(neg {rustForm a})"
  | .sqrt a => s!"(sqrt {rustForm a})"
  | .trunc a => s!"(trunc {rustForm a})"
  | .floor a => s!"(floor {rustForm a})"
  | .asF32 a => s!"(as_f32 {rustForm a})"
  | .asU32 a => s!"(as_u32 {rustForm a})"
  | .fromBits a => s!"(from_bits {rustForm a})"
  | .exponentField x => s!"(exponent_field {x})"
  | .lit n => s!"(lit u32 {n})"
  | .ifElse .lt a b t f => s!"(if (cmp lt {rustForm a} {rustForm b}) {rustForm t} {rustForm f})"
  | .ifElse .eq _ _ _ _ => "(other:ifElse.eq)"
  | .method .. => "(other:method)"

/-- The value of a constant made of literals and negations. -/
def constBits : Wgsl.Expr → Option (BitVec 32)
  | .f32Lit m e => some (Binary32.ofDecimal m e)
  | .neg a => (constBits a).map Binary32.neg
  | .paren a => constBits a
  | _ => none

def hex8 (v : BitVec 32) : String :=
  let d := Nat.toDigits 16 v.toNat
  String.ofList (List.replicate (8 - d.length) '0' ++ d)

/-- The tree of a WGSL expression, without parentheses, constants folded. -/
def wgslForm (e : Wgsl.Expr) : String :=
  match constBits e with
  | some v => s!"(lit f32 0x{hex8 v})"
  | none => match e with
    | .var n => s!"(var {n})"
    | .paren a => wgslForm a
    | .bin op a b => s!"(bin {binName op.token} {wgslForm a} {wgslForm b})"
    | .neg a => s!"(neg {wgslForm a})"
    | .sqrt a => s!"(sqrt {wgslForm a})"
    | .trunc a => s!"(trunc {wgslForm a})"
    | .floor a => s!"(floor {wgslForm a})"
    | .f32Of a => s!"(as_f32 {wgslForm a})"
    | .u32Of a => s!"(as_u32 {wgslForm a})"
    | .bitcastF32 a => s!"(from_bits {wgslForm a})"
    | .exponentField x => s!"(exponent_field {x})"
    | .lit n => s!"(lit u32 {n})"
    | .f32Lit m e => s!"(other:f32Lit {m} {e})"
    | .select .lt a b t f => s!"(if (cmp lt {wgslForm a} {wgslForm b}) {wgslForm t} {wgslForm f})"
    | .select .eq _ _ _ _ => "(other:select.eq)"

end F32NegPrint
