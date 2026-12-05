import Evidentc.Ir.RustLower
import Evidentc.Ir.WgslLower

/-!
# Complex numbers as pairs of scalars: definitions

A complex number is a pair `(re, im) : F × F` of scalars. The scalar semantics is a parameter:
every operation takes the scalar operations as an argument, a binary32 interface
`ops : Evidentc.Binary32Ops F` for `+`, `-`, `*`, `/`, and where needed a negation
`neg : F → F` and a comparison of magnitudes `absLe : F → F → Bool` (`|x| ≤ |y|`), which that
interface does not have. Two scalar semantics are used:

* exact real numbers (`ComplexPairs.Proof.Algebra`, with mathlib): the pair operations are
  the operations of mathlib's `ℂ`;
* IEEE 754 binary32 with round-to-nearest-even, `Evidentc.Binary32.rne` on bit patterns, with
  `Evidentc.Binary32.neg` and `absLe` below: the operations round, and the error bounds are
  in `ComplexPairs.Proof.Error`.

The operations, for `z = (a, b)` and `w = (c, d)`:

* `add`, `sub`: componentwise; `neg`, `conj`: by the scalar negation; `normSq = a·a + b·b`.
* `mul = (a·c − b·d, a·d + b·c)`: four products, one difference, one sum, each one scalar
  operation in the order written. No fused multiply-add.
* `divNaive = ((a·c + b·d) / (c·c + d·d), (b·c − a·d) / (c·c + d·d))`, the textbook formula.
* `divSmith`: Smith's algorithm (R. L. Smith, Algorithm 116, Comm. ACM 5 (8), 1962): if
  `|d| ≤ |c|` then `r = d / c`, `t = c + d·r`, `((a + b·r) / t, (b − a·r) / t)`
  (`smithC`), else `r = c / d`, `t = c·r + d`, `((a·r + b) / t, (b·r − a) / t)` (`smithD`).

This is one structure, written out. It is not a composite type system: there is no notion of
a structured type in the shared IR, and none is proposed here. Each component of each
operation is an `f32` program of the shared IR that takes the scalar components as
parameters and returns one `f32`.

Two layouts of a sequence of complex numbers are modelled on lists: interleaved, a list of
pairs (`mulInterleaved`), and split, a list of real parts and a list of imaginary parts
(`mulSplit`). `mulSplit_eq` proves that they compute the same pairs. No code for either layout
is generated. The choice between the two branches of Smith's algorithm is not generated
here: only `smithC` and `smithD` are programs of this module. `ComplexPairs.Select` generates
Smith's division with the choice, on the `f32` comparison of the shared IR.

This module depends on Lean core and evidentc only, so the generator compiles no mathlib code.
-/

set_option exponentiation.threshold 512

namespace ComplexPairs

open Evidentc Evidentc.Ir Evidentc.Binary32

section Generic

variable {F : Type} (ops : Binary32Ops F)

/-- `z + w`, componentwise. -/
def add (z w : F × F) : F × F := (ops.add z.1 w.1, ops.add z.2 w.2)

/-- `z − w`, componentwise. -/
def sub (z w : F × F) : F × F := (ops.sub z.1 w.1, ops.sub z.2 w.2)

/-- `−z`, with the scalar negation `neg`. -/
def neg (neg : F → F) (z : F × F) : F × F := (neg z.1, neg z.2)

/-- The conjugate `(a, −b)`, with the scalar negation `neg`. -/
def conj (neg : F → F) (z : F × F) : F × F := (z.1, neg z.2)

/-- `|z|² = a·a + b·b`. -/
def normSq (z : F × F) : F := ops.add (ops.mul z.1 z.1) (ops.mul z.2 z.2)

/-- `z · w = (a·c − b·d, a·d + b·c)`. -/
def mul (z w : F × F) : F × F :=
  (ops.sub (ops.mul z.1 w.1) (ops.mul z.2 w.2), ops.add (ops.mul z.1 w.2) (ops.mul z.2 w.1))

/-- `z / w` by the textbook formula, with the denominator `c·c + d·d`. -/
def divNaive (z w : F × F) : F × F :=
  (ops.div (ops.add (ops.mul z.1 w.1) (ops.mul z.2 w.2)) (ops.add (ops.mul w.1 w.1) (ops.mul w.2 w.2)),
   ops.div (ops.sub (ops.mul z.2 w.1) (ops.mul z.1 w.2)) (ops.add (ops.mul w.1 w.1) (ops.mul w.2 w.2)))

/-- The branch of Smith's algorithm for `|d| ≤ |c|`. -/
def smithC (z w : F × F) : F × F :=
  let r := ops.div w.2 w.1
  let t := ops.add w.1 (ops.mul w.2 r)
  (ops.div (ops.add z.1 (ops.mul z.2 r)) t, ops.div (ops.sub z.2 (ops.mul z.1 r)) t)

/-- The branch of Smith's algorithm for `|c| < |d|`. -/
def smithD (z w : F × F) : F × F :=
  let r := ops.div w.1 w.2
  let t := ops.add (ops.mul w.1 r) w.2
  (ops.div (ops.add (ops.mul z.1 r) z.2) t, ops.div (ops.sub (ops.mul z.2 r) z.1) t)

/-- `z / w` by Smith's algorithm; `absLe x y` decides `|x| ≤ |y|`. -/
def divSmith (absLe : F → F → Bool) (z w : F × F) : F × F :=
  if absLe w.2 w.1 then smithC ops z w else smithD ops z w

/-- Smith's algorithm with the branch condition inverted. A negative control
(`inverted_breaks` of `ComplexPairs.Proof.Controls`). -/
def divSmithInverted (absLe : F → F → Bool) (z w : F × F) : F × F :=
  if absLe w.2 w.1 then smithD ops z w else smithC ops z w

/-- The product with the cross terms of the real part added: `(a·c + b·d, …)`. A negative
control (the sign of `b·d`). -/
def mulWrongSign (z w : F × F) : F × F :=
  (ops.add (ops.mul z.1 w.1) (ops.mul z.2 w.2), ops.add (ops.mul z.1 w.2) (ops.mul z.2 w.1))

/-! ## Layouts -/

/-- The product of two sequences in the interleaved layout: one list of pairs each. -/
def mulInterleaved (zs ws : List (F × F)) : List (F × F) := List.zipWith (mul ops) zs ws

/-- The product of two sequences in the split layout: the real parts and the imaginary parts
in lists of their own, as is the result. -/
def mulSplit : List F → List F → List F → List F → List F × List F
  | a :: zr, b :: zi, c :: wr, d :: wi =>
    let rest := mulSplit zr zi wr wi
    ((mul ops (a, b) (c, d)).1 :: rest.1, (mul ops (a, b) (c, d)).2 :: rest.2)
  | _, _, _, _ => ([], [])

/-- **The layouts compute the same pairs**: the split product of the components of two lists
of pairs is the components of their interleaved product, over every scalar semantics. -/
theorem mulSplit_eq : ∀ zs ws : List (F × F),
    mulSplit ops (zs.map (·.1)) (zs.map (·.2)) (ws.map (·.1)) (ws.map (·.2)) =
      ((mulInterleaved ops zs ws).map (·.1), (mulInterleaved ops zs ws).map (·.2))
  | [], _ => by simp [mulSplit, mulInterleaved]
  | _ :: _, [] => by simp [mulSplit, mulInterleaved]
  | z :: zs, w :: ws => by
    have ih := mulSplit_eq zs ws
    simp only [List.map_cons, mulSplit, ih, mulInterleaved, List.zipWith_cons_cons]

end Generic

/-! ## binary32 scalars -/

/-- `|x| ≤ |y|` on binary32 bit patterns: false when either is a NaN, else the comparison of
the magnitude bits (IEEE 754 § 5.11 `compareQuietLessEqual` of the absolute values). -/
def absLe (x y : BitVec 32) : Bool :=
  !isNaN x && !isNaN y && decide (x.toNat % 2 ^ 31 ≤ y.toNat % 2 ^ 31)

/-- Smith's division in binary32 with round-to-nearest-even. -/
def divSmith32 (z w : BitVec 32 × BitVec 32) : BitVec 32 × BitVec 32 := divSmith rne absLe z w

/-- The conjugate in binary32: the sign bit of the imaginary part flipped. -/
def conj32 (z : BitVec 32 × BitVec 32) : BitVec 32 × BitVec 32 := conj Binary32.neg z

/-! ## The programs of the shared IR -/

def v (n : String) : FExpr := .var n

/-- The parameters of the programs of two complex operands: `z = (a, b)`, `w = (c, d)`. -/
def params : List (String × Ty) := [("a", .f32), ("b", .f32), ("c", .f32), ("d", .f32)]

/-- A component of the sum: one scalar `+` of the two components it reads. -/
def addProgram (x y : String) : F32Program where
  params := [(x, .f32), (y, .f32)]
  body := []
  decls := []
  result := .add (v x) (v y)

def addReProgram : F32Program := addProgram "a" "c"
def addImProgram : F32Program := addProgram "b" "d"

def mulReProgram : F32Program where
  params := params
  body := []
  decls := []
  result := .sub (.mul (v "a") (v "c")) (.mul (v "b") (v "d"))

def mulImProgram : F32Program where
  params := params
  body := []
  decls := []
  result := .add (.mul (v "a") (v "d")) (.mul (v "b") (v "c"))

def naiveDen : FExpr := .add (.mul (v "c") (v "c")) (.mul (v "d") (v "d"))

def divNaiveReProgram : F32Program where
  params := params
  body := []
  decls := []
  result := .div (.add (.mul (v "a") (v "c")) (.mul (v "b") (v "d"))) naiveDen

def divNaiveImProgram : F32Program where
  params := params
  body := []
  decls := []
  result := .div (.sub (.mul (v "b") (v "c")) (.mul (v "a") (v "d"))) naiveDen

def smithCDecls : List (String × FExpr) :=
  [("r", .div (v "d") (v "c")), ("t", .add (v "c") (.mul (v "d") (v "r")))]

def smithDDecls : List (String × FExpr) :=
  [("r", .div (v "c") (v "d")), ("t", .add (.mul (v "c") (v "r")) (v "d"))]

def smithCReProgram : F32Program where
  params := params
  body := []
  decls := smithCDecls
  result := .div (.add (v "a") (.mul (v "b") (v "r"))) (v "t")

def smithCImProgram : F32Program where
  params := params
  body := []
  decls := smithCDecls
  result := .div (.sub (v "b") (.mul (v "a") (v "r"))) (v "t")

def smithDReProgram : F32Program where
  params := params
  body := []
  decls := smithDDecls
  result := .div (.add (.mul (v "a") (v "r")) (v "b")) (v "t")

def smithDImProgram : F32Program where
  params := params
  body := []
  decls := smithDDecls
  result := .div (.sub (.mul (v "b") (v "r")) (v "a")) (v "t")

section Value

variable {F : Type} (ops : Binary32Ops F) (a b c d : F)

/-! Each program's value over every binary32 interface is the component of the pair
operation. -/

theorem addReProgram_evalWith :
    addReProgram.evalWith ops [.inr a, .inr c] = some (add ops (a, b) (c, d)).1 := rfl
theorem addImProgram_evalWith :
    addImProgram.evalWith ops [.inr b, .inr d] = some (add ops (a, b) (c, d)).2 := rfl
theorem mulReProgram_evalWith :
    mulReProgram.evalWith ops [.inr a, .inr b, .inr c, .inr d] = some (mul ops (a, b) (c, d)).1 := rfl
theorem mulImProgram_evalWith :
    mulImProgram.evalWith ops [.inr a, .inr b, .inr c, .inr d] = some (mul ops (a, b) (c, d)).2 := rfl
theorem divNaiveReProgram_evalWith :
    divNaiveReProgram.evalWith ops [.inr a, .inr b, .inr c, .inr d] = some (divNaive ops (a, b) (c, d)).1 := rfl
theorem divNaiveImProgram_evalWith :
    divNaiveImProgram.evalWith ops [.inr a, .inr b, .inr c, .inr d] = some (divNaive ops (a, b) (c, d)).2 := rfl
theorem smithCReProgram_evalWith :
    smithCReProgram.evalWith ops [.inr a, .inr b, .inr c, .inr d] = some (smithC ops (a, b) (c, d)).1 := rfl
theorem smithCImProgram_evalWith :
    smithCImProgram.evalWith ops [.inr a, .inr b, .inr c, .inr d] = some (smithC ops (a, b) (c, d)).2 := rfl
theorem smithDReProgram_evalWith :
    smithDReProgram.evalWith ops [.inr a, .inr b, .inr c, .inr d] = some (smithD ops (a, b) (c, d)).1 := rfl
theorem smithDImProgram_evalWith :
    smithDImProgram.evalWith ops [.inr a, .inr b, .inr c, .inr d] = some (smithD ops (a, b) (c, d)).2 := rfl

end Value

/-! ## The emitted functions -/

def addReName : String := "complex_add_re"
def addImName : String := "complex_add_im"
def mulReName : String := "complex_mul_re"
def mulImName : String := "complex_mul_im"
def divNaiveReName : String := "complex_div_naive_re"
def divNaiveImName : String := "complex_div_naive_im"
def smithCReName : String := "complex_div_smith_c_re"
def smithCImName : String := "complex_div_smith_c_im"
def smithDReName : String := "complex_div_smith_d_re"
def smithDImName : String := "complex_div_smith_d_im"

theorem addReProgram_checked : addReProgram.checked = true := by decide
theorem addImProgram_checked : addImProgram.checked = true := by decide
theorem mulReProgram_checked : mulReProgram.checked = true := by decide
theorem mulImProgram_checked : mulImProgram.checked = true := by decide
theorem divNaiveReProgram_checked : divNaiveReProgram.checked = true := by decide
theorem divNaiveImProgram_checked : divNaiveImProgram.checked = true := by decide
theorem smithCReProgram_checked : smithCReProgram.checked = true := by decide
theorem smithCImProgram_checked : smithCImProgram.checked = true := by decide
theorem smithDReProgram_checked : smithDReProgram.checked = true := by decide
theorem smithDImProgram_checked : smithDImProgram.checked = true := by decide

def addReRust : Rust.F32FnDef := addReProgram.toRust addReName
def addReWgsl : Wgsl.F32FnDef := addReProgram.toWgsl addReName
def addImRust : Rust.F32FnDef := addImProgram.toRust addImName
def addImWgsl : Wgsl.F32FnDef := addImProgram.toWgsl addImName
def mulReRust : Rust.F32FnDef := mulReProgram.toRust mulReName
def mulReWgsl : Wgsl.F32FnDef := mulReProgram.toWgsl mulReName
def mulImRust : Rust.F32FnDef := mulImProgram.toRust mulImName
def mulImWgsl : Wgsl.F32FnDef := mulImProgram.toWgsl mulImName
def divNaiveReRust : Rust.F32FnDef := divNaiveReProgram.toRust divNaiveReName
def divNaiveReWgsl : Wgsl.F32FnDef := divNaiveReProgram.toWgsl divNaiveReName
def divNaiveImRust : Rust.F32FnDef := divNaiveImProgram.toRust divNaiveImName
def divNaiveImWgsl : Wgsl.F32FnDef := divNaiveImProgram.toWgsl divNaiveImName
def smithCReRust : Rust.F32FnDef := smithCReProgram.toRust smithCReName
def smithCReWgsl : Wgsl.F32FnDef := smithCReProgram.toWgsl smithCReName
def smithCImRust : Rust.F32FnDef := smithCImProgram.toRust smithCImName
def smithCImWgsl : Wgsl.F32FnDef := smithCImProgram.toWgsl smithCImName
def smithDReRust : Rust.F32FnDef := smithDReProgram.toRust smithDReName
def smithDReWgsl : Wgsl.F32FnDef := smithDReProgram.toWgsl smithDReName
def smithDImRust : Rust.F32FnDef := smithDImProgram.toRust smithDImName
def smithDImWgsl : Wgsl.F32FnDef := smithDImProgram.toWgsl smithDImName

theorem addRe_toRust? : addReProgram.toRust? addReName = .ok addReRust := by
  unfold Ir.F32Program.toRust?; rw [if_pos addReProgram_checked]; rfl
theorem addRe_toWgsl? : addReProgram.toWgsl? addReName = .ok addReWgsl := by
  unfold Ir.F32Program.toWgsl?; rw [if_pos addReProgram_checked]; rfl
theorem addIm_toRust? : addImProgram.toRust? addImName = .ok addImRust := by
  unfold Ir.F32Program.toRust?; rw [if_pos addImProgram_checked]; rfl
theorem addIm_toWgsl? : addImProgram.toWgsl? addImName = .ok addImWgsl := by
  unfold Ir.F32Program.toWgsl?; rw [if_pos addImProgram_checked]; rfl
theorem mulRe_toRust? : mulReProgram.toRust? mulReName = .ok mulReRust := by
  unfold Ir.F32Program.toRust?; rw [if_pos mulReProgram_checked]; rfl
theorem mulRe_toWgsl? : mulReProgram.toWgsl? mulReName = .ok mulReWgsl := by
  unfold Ir.F32Program.toWgsl?; rw [if_pos mulReProgram_checked]; rfl
theorem mulIm_toRust? : mulImProgram.toRust? mulImName = .ok mulImRust := by
  unfold Ir.F32Program.toRust?; rw [if_pos mulImProgram_checked]; rfl
theorem mulIm_toWgsl? : mulImProgram.toWgsl? mulImName = .ok mulImWgsl := by
  unfold Ir.F32Program.toWgsl?; rw [if_pos mulImProgram_checked]; rfl
theorem divNaiveRe_toRust? : divNaiveReProgram.toRust? divNaiveReName = .ok divNaiveReRust := by
  unfold Ir.F32Program.toRust?; rw [if_pos divNaiveReProgram_checked]; rfl
theorem divNaiveRe_toWgsl? : divNaiveReProgram.toWgsl? divNaiveReName = .ok divNaiveReWgsl := by
  unfold Ir.F32Program.toWgsl?; rw [if_pos divNaiveReProgram_checked]; rfl
theorem divNaiveIm_toRust? : divNaiveImProgram.toRust? divNaiveImName = .ok divNaiveImRust := by
  unfold Ir.F32Program.toRust?; rw [if_pos divNaiveImProgram_checked]; rfl
theorem divNaiveIm_toWgsl? : divNaiveImProgram.toWgsl? divNaiveImName = .ok divNaiveImWgsl := by
  unfold Ir.F32Program.toWgsl?; rw [if_pos divNaiveImProgram_checked]; rfl
theorem smithCRe_toRust? : smithCReProgram.toRust? smithCReName = .ok smithCReRust := by
  unfold Ir.F32Program.toRust?; rw [if_pos smithCReProgram_checked]; rfl
theorem smithCRe_toWgsl? : smithCReProgram.toWgsl? smithCReName = .ok smithCReWgsl := by
  unfold Ir.F32Program.toWgsl?; rw [if_pos smithCReProgram_checked]; rfl
theorem smithCIm_toRust? : smithCImProgram.toRust? smithCImName = .ok smithCImRust := by
  unfold Ir.F32Program.toRust?; rw [if_pos smithCImProgram_checked]; rfl
theorem smithCIm_toWgsl? : smithCImProgram.toWgsl? smithCImName = .ok smithCImWgsl := by
  unfold Ir.F32Program.toWgsl?; rw [if_pos smithCImProgram_checked]; rfl
theorem smithDRe_toRust? : smithDReProgram.toRust? smithDReName = .ok smithDReRust := by
  unfold Ir.F32Program.toRust?; rw [if_pos smithDReProgram_checked]; rfl
theorem smithDRe_toWgsl? : smithDReProgram.toWgsl? smithDReName = .ok smithDReWgsl := by
  unfold Ir.F32Program.toWgsl?; rw [if_pos smithDReProgram_checked]; rfl
theorem smithDIm_toRust? : smithDImProgram.toRust? smithDImName = .ok smithDImRust := by
  unfold Ir.F32Program.toRust?; rw [if_pos smithDImProgram_checked]; rfl
theorem smithDIm_toWgsl? : smithDImProgram.toWgsl? smithDImName = .ok smithDImWgsl := by
  unfold Ir.F32Program.toWgsl?; rw [if_pos smithDImProgram_checked]; rfl

section Lowered

variable {F : Type} (ops : Binary32Ops F) (a b c d : F)

/-! Each Rust and WGSL AST returns the component of the pair operation over every binary32
interface: each `+`, `-`, `*`, `/` is one operation of `ops`, in the order written. -/

theorem addReRust_evalF32 :
    addReRust.evalF32 ops [.inr a, .inr c] = some (add ops (a, b) (c, d)).1 := by
  rw [Ir.F32Program.toRust?_eval ops addReName addReProgram addReRust addRe_toRust?]
  exact addReProgram_evalWith ops a b c d

theorem addReWgsl_evalF32 :
    addReWgsl.evalF32 ops [.inr a, .inr c] = some (add ops (a, b) (c, d)).1 := by
  rw [Ir.F32Program.toWgsl?_eval ops addReName addReProgram addReWgsl addRe_toWgsl?]
  exact addReProgram_evalWith ops a b c d

theorem addImRust_evalF32 :
    addImRust.evalF32 ops [.inr b, .inr d] = some (add ops (a, b) (c, d)).2 := by
  rw [Ir.F32Program.toRust?_eval ops addImName addImProgram addImRust addIm_toRust?]
  exact addImProgram_evalWith ops a b c d

theorem addImWgsl_evalF32 :
    addImWgsl.evalF32 ops [.inr b, .inr d] = some (add ops (a, b) (c, d)).2 := by
  rw [Ir.F32Program.toWgsl?_eval ops addImName addImProgram addImWgsl addIm_toWgsl?]
  exact addImProgram_evalWith ops a b c d

theorem mulReRust_evalF32 :
    mulReRust.evalF32 ops [.inr a, .inr b, .inr c, .inr d] = some (mul ops (a, b) (c, d)).1 := by
  rw [Ir.F32Program.toRust?_eval ops mulReName mulReProgram mulReRust mulRe_toRust?]
  exact mulReProgram_evalWith ops a b c d

theorem mulReWgsl_evalF32 :
    mulReWgsl.evalF32 ops [.inr a, .inr b, .inr c, .inr d] = some (mul ops (a, b) (c, d)).1 := by
  rw [Ir.F32Program.toWgsl?_eval ops mulReName mulReProgram mulReWgsl mulRe_toWgsl?]
  exact mulReProgram_evalWith ops a b c d

theorem mulImRust_evalF32 :
    mulImRust.evalF32 ops [.inr a, .inr b, .inr c, .inr d] = some (mul ops (a, b) (c, d)).2 := by
  rw [Ir.F32Program.toRust?_eval ops mulImName mulImProgram mulImRust mulIm_toRust?]
  exact mulImProgram_evalWith ops a b c d

theorem mulImWgsl_evalF32 :
    mulImWgsl.evalF32 ops [.inr a, .inr b, .inr c, .inr d] = some (mul ops (a, b) (c, d)).2 := by
  rw [Ir.F32Program.toWgsl?_eval ops mulImName mulImProgram mulImWgsl mulIm_toWgsl?]
  exact mulImProgram_evalWith ops a b c d

theorem divNaiveReRust_evalF32 :
    divNaiveReRust.evalF32 ops [.inr a, .inr b, .inr c, .inr d] = some (divNaive ops (a, b) (c, d)).1 := by
  rw [Ir.F32Program.toRust?_eval ops divNaiveReName divNaiveReProgram divNaiveReRust divNaiveRe_toRust?]
  exact divNaiveReProgram_evalWith ops a b c d

theorem divNaiveReWgsl_evalF32 :
    divNaiveReWgsl.evalF32 ops [.inr a, .inr b, .inr c, .inr d] = some (divNaive ops (a, b) (c, d)).1 := by
  rw [Ir.F32Program.toWgsl?_eval ops divNaiveReName divNaiveReProgram divNaiveReWgsl divNaiveRe_toWgsl?]
  exact divNaiveReProgram_evalWith ops a b c d

theorem divNaiveImRust_evalF32 :
    divNaiveImRust.evalF32 ops [.inr a, .inr b, .inr c, .inr d] = some (divNaive ops (a, b) (c, d)).2 := by
  rw [Ir.F32Program.toRust?_eval ops divNaiveImName divNaiveImProgram divNaiveImRust divNaiveIm_toRust?]
  exact divNaiveImProgram_evalWith ops a b c d

theorem divNaiveImWgsl_evalF32 :
    divNaiveImWgsl.evalF32 ops [.inr a, .inr b, .inr c, .inr d] = some (divNaive ops (a, b) (c, d)).2 := by
  rw [Ir.F32Program.toWgsl?_eval ops divNaiveImName divNaiveImProgram divNaiveImWgsl divNaiveIm_toWgsl?]
  exact divNaiveImProgram_evalWith ops a b c d

theorem smithCReRust_evalF32 :
    smithCReRust.evalF32 ops [.inr a, .inr b, .inr c, .inr d] = some (smithC ops (a, b) (c, d)).1 := by
  rw [Ir.F32Program.toRust?_eval ops smithCReName smithCReProgram smithCReRust smithCRe_toRust?]
  exact smithCReProgram_evalWith ops a b c d

theorem smithCReWgsl_evalF32 :
    smithCReWgsl.evalF32 ops [.inr a, .inr b, .inr c, .inr d] = some (smithC ops (a, b) (c, d)).1 := by
  rw [Ir.F32Program.toWgsl?_eval ops smithCReName smithCReProgram smithCReWgsl smithCRe_toWgsl?]
  exact smithCReProgram_evalWith ops a b c d

theorem smithCImRust_evalF32 :
    smithCImRust.evalF32 ops [.inr a, .inr b, .inr c, .inr d] = some (smithC ops (a, b) (c, d)).2 := by
  rw [Ir.F32Program.toRust?_eval ops smithCImName smithCImProgram smithCImRust smithCIm_toRust?]
  exact smithCImProgram_evalWith ops a b c d

theorem smithCImWgsl_evalF32 :
    smithCImWgsl.evalF32 ops [.inr a, .inr b, .inr c, .inr d] = some (smithC ops (a, b) (c, d)).2 := by
  rw [Ir.F32Program.toWgsl?_eval ops smithCImName smithCImProgram smithCImWgsl smithCIm_toWgsl?]
  exact smithCImProgram_evalWith ops a b c d

theorem smithDReRust_evalF32 :
    smithDReRust.evalF32 ops [.inr a, .inr b, .inr c, .inr d] = some (smithD ops (a, b) (c, d)).1 := by
  rw [Ir.F32Program.toRust?_eval ops smithDReName smithDReProgram smithDReRust smithDRe_toRust?]
  exact smithDReProgram_evalWith ops a b c d

theorem smithDReWgsl_evalF32 :
    smithDReWgsl.evalF32 ops [.inr a, .inr b, .inr c, .inr d] = some (smithD ops (a, b) (c, d)).1 := by
  rw [Ir.F32Program.toWgsl?_eval ops smithDReName smithDReProgram smithDReWgsl smithDRe_toWgsl?]
  exact smithDReProgram_evalWith ops a b c d

theorem smithDImRust_evalF32 :
    smithDImRust.evalF32 ops [.inr a, .inr b, .inr c, .inr d] = some (smithD ops (a, b) (c, d)).2 := by
  rw [Ir.F32Program.toRust?_eval ops smithDImName smithDImProgram smithDImRust smithDIm_toRust?]
  exact smithDImProgram_evalWith ops a b c d

theorem smithDImWgsl_evalF32 :
    smithDImWgsl.evalF32 ops [.inr a, .inr b, .inr c, .inr d] = some (smithD ops (a, b) (c, d)).2 := by
  rw [Ir.F32Program.toWgsl?_eval ops smithDImName smithDImProgram smithDImWgsl smithDIm_toWgsl?]
  exact smithDImProgram_evalWith ops a b c d

end Lowered

/-- No `+`, `-`, `*` or `/` of the WGSL ASTs is a const-expression. -/
theorem wgsl_noConstArith :
    addReWgsl.noConstArith = true ∧
      addImWgsl.noConstArith = true ∧
      mulReWgsl.noConstArith = true ∧
      mulImWgsl.noConstArith = true ∧
      divNaiveReWgsl.noConstArith = true ∧
      divNaiveImWgsl.noConstArith = true ∧
      smithCReWgsl.noConstArith = true ∧
      smithCImWgsl.noConstArith = true ∧
      smithDReWgsl.noConstArith = true ∧
      smithDImWgsl.noConstArith = true :=
  ⟨Ir.F32Program.toWgsl?_noConstArith _ _ _ addRe_toWgsl?,
    Ir.F32Program.toWgsl?_noConstArith _ _ _ addIm_toWgsl?,
    Ir.F32Program.toWgsl?_noConstArith _ _ _ mulRe_toWgsl?,
    Ir.F32Program.toWgsl?_noConstArith _ _ _ mulIm_toWgsl?,
    Ir.F32Program.toWgsl?_noConstArith _ _ _ divNaiveRe_toWgsl?,
    Ir.F32Program.toWgsl?_noConstArith _ _ _ divNaiveIm_toWgsl?,
    Ir.F32Program.toWgsl?_noConstArith _ _ _ smithCRe_toWgsl?,
    Ir.F32Program.toWgsl?_noConstArith _ _ _ smithCIm_toWgsl?,
    Ir.F32Program.toWgsl?_noConstArith _ _ _ smithDRe_toWgsl?,
    Ir.F32Program.toWgsl?_noConstArith _ _ _ smithDIm_toWgsl?⟩

end ComplexPairs
