import SeparableConv.Conv2
import NttConvolution.Sum
import Evidentc.Ir.RustLower
import Evidentc.Ir.WgslLower

/-!
# The generated programs on a `4 × 4` cyclic image (H5, C7)

Two straight-line programs of the evidentc IR, on 16 parameters `x00 … x33` (row-major) and with
16 results:

* `direct2d K`: result `(a, b)` is the sum of the nine products
  `x((a - p) mod 4, (b - q) mod 4) * K p q`, each constant the word `BitVec.ofInt 32 c`;
* `sep2d u v`: 16 declarations `y00 … y33` of the row pass (three products with `v`), then the
  16 results of the column pass (three products with `u`), reading the declarations.

`Expr.add` and `Expr.mul` wrap modulo `2^32`, and `BitVec.ofInt 32` takes sums and products of
integers to sums and products of words (`BitVec.ofInt_add`, `BitVec.ofInt_mul`), so on every 16
words `w` the programs return `BitVec.ofInt 32 (cconv2 4 4 3 3 (fun i j => (w i j).toInt) K a b)`
(`direct2d_conv`, for every kernel; `sep2d_conv`, for every `u` and `v`, with `outer u v`).
Under the bound `(Σ |u|) (Σ |v|) X < 2^31`, `X` a bound of `|(w i j).toInt|`, the `.toInt` of
each word is the integer convolution (`exact_under_bound`). The emitted instances are kernel A
and kernel B (`emitted`); C7 is the overflow outside the bound.
-/

namespace SeparableConv

open Evidentc Evidentc.Ir
open NttConvolution (sum sum_mul mul_sum sum_congr)

def xNames : List String :=
  ["x00", "x01", "x02", "x03", "x10", "x11", "x12", "x13",
   "x20", "x21", "x22", "x23", "x30", "x31", "x32", "x33"]
def yNames : List String :=
  ["y00", "y01", "y02", "y03", "y10", "y11", "y12", "y13",
   "y20", "y21", "y22", "y23", "y30", "y31", "y32", "y33"]

/-- `f 0 + … + f (n - 1)` as an expression, the first term not added to zero. -/
def esumE : Nat → (Nat → Expr) → Expr
  | 0, _ => .lit 0
  | 1, f => f 0
  | n + 2, f => .add (esumE (n + 1) f) (f (n + 1))

/-- The same on words. -/
def esumW : Nat → (Nat → BitVec 32) → BitVec 32
  | 0, _ => 0
  | 1, f => f 0
  | n + 2, f => esumW (n + 1) f + f (n + 1)

theorem esumW_ofInt : ∀ (n : Nat) (f : Nat → Int),
    esumW n (fun i => BitVec.ofInt 32 (f i)) = BitVec.ofInt 32 (isum n f)
  | 0, _ => rfl
  | 1, f => by simp [esumW, isum]
  | n + 2, f => by
    rw [esumW, esumW_ofInt (n + 1) f, show isum (n + 2) f = isum (n + 1) f + f (n + 1) from rfl,
      BitVec.ofInt_add]

/-- The cell `(i mod 4, j mod 4)` of the image named by `names`. -/
def cell (names : List String) (i j : Nat) : Expr := .var (names.getD (i % 4 * 4 + j % 4) "")

def lit (c : Int) : Expr := .lit (BitVec.ofInt 32 c)

def direct2d (K : Nat → Nat → Int) : ArrayProgram where
  params := xNames
  body := []
  results := (List.range 16).map fun t =>
    esumE 3 fun p => esumE 3 fun q => .mul (cell xNames (t / 4 + 4 - p) (t % 4 + 4 - q)) (lit (K p q))

def sep2d (u v : Nat → Int) : ArrayProgram where
  params := xNames
  body := (List.range 16).map fun t =>
    .decl (yNames.getD t "") (esumE 3 fun q => .mul (cell xNames (t / 4) (t % 4 + 4 - q)) (lit (v q)))
  results := (List.range 16).map fun t =>
    esumE 3 fun p => .mul (cell yNames (t / 4 + 4 - p) (t % 4)) (lit (u p))

/-- The 16 words of an image, row-major. -/
def image (w : Nat → Nat → BitVec 32) : List (BitVec 32) := (List.range 16).map fun t => w (t / 4) (t % 4)

def directW (K : Nat → Nat → Int) (w : Nat → Nat → BitVec 32) (a b : Nat) : BitVec 32 :=
  esumW 3 fun p => esumW 3 fun q => w ((a + 4 - p) % 4) ((b + 4 - q) % 4) * BitVec.ofInt 32 (K p q)

def rowW (v : Nat → Int) (w : Nat → Nat → BitVec 32) (i b : Nat) : BitVec 32 :=
  esumW 3 fun q => w i ((b + 4 - q) % 4) * BitVec.ofInt 32 (v q)

def sepW (u v : Nat → Int) (w : Nat → Nat → BitVec 32) (a b : Nat) : BitVec 32 :=
  esumW 3 fun p => rowW v w ((a + 4 - p) % 4) b * BitVec.ofInt 32 (u p)

theorem direct2d_eval (K : Nat → Nat → Int) (w : Nat → Nat → BitVec 32) :
    (direct2d K).eval (image w) = some ((List.range 16).map fun t => directW K w (t / 4) (t % 4)) := by
  rw [ArrayProgram.eval, if_pos ⟨(by decide : xNames.Nodup), rfl⟩]
  rfl

theorem sep2d_eval (u v : Nat → Int) (w : Nat → Nat → BitVec 32) :
    (sep2d u v).eval (image w) = some ((List.range 16).map fun t => sepW u v w (t / 4) (t % 4)) := by
  rw [ArrayProgram.eval, if_pos ⟨(by decide : xNames.Nodup), rfl⟩]
  rfl

/-- The convolution of the words read as two's complement, as words. -/
def conv (K : Nat → Nat → Int) (w : Nat → Nat → BitVec 32) : List (BitVec 32) :=
  (List.range 16).map fun t => BitVec.ofInt 32 (cconv2 4 4 3 3 (fun i j => (w i j).toInt) K (t / 4) (t % 4))

theorem mul_ofInt (x : BitVec 32) (c : Int) : x * BitVec.ofInt 32 c = BitVec.ofInt 32 (x.toInt * c) := by
  rw [BitVec.ofInt_mul, BitVec.ofInt_toInt]

theorem direct2d_conv (K : Nat → Nat → Int) (w : Nat → Nat → BitVec 32) :
    (direct2d K).eval (image w) = some (conv K w) := by
  rw [direct2d_eval]
  refine congrArg some (List.map_congr_left fun t ht => ?_)
  have := List.mem_range.1 ht
  simp only [directW, mul_ofInt, esumW_ofInt]
  rw [cconv2_eq (by omega) (by omega) (by omega) (by omega)]

theorem rowW_eq (v : Nat → Int) (w : Nat → Nat → BitVec 32) (i b : Nat) :
    rowW v w i b = BitVec.ofInt 32 (isum 3 fun q => (w i ((b + 4 - q) % 4)).toInt * v q) := by
  simp only [rowW, mul_ofInt, esumW_ofInt]

theorem sep2d_conv (u v : Nat → Int) (w : Nat → Nat → BitVec 32) :
    (sep2d u v).eval (image w) = some (conv (outer u v) w) := by
  rw [sep2d_eval]
  refine congrArg some (List.map_congr_left fun t ht => ?_)
  have := List.mem_range.1 ht
  simp only [sepW, rowW_eq, ← BitVec.ofInt_mul, esumW_ofInt, isum_mul]
  rw [cconv2_eq (by omega) (by omega) (by omega) (by omega)]
  exact congrArg _ (isum_congr fun p _ => isum_congr fun q _ => by simp only [outer]; ac_rfl)

/-! ## Exact integers under the bound -/

theorem natAbs_isum (n : Nat) (f : Nat → Int) : (isum n f).natAbs ≤ sum n (fun i => (f i).natAbs) := by
  induction n with
  | zero => simp [isum, sum]
  | succ n ih => exact Nat.le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add_right ih _)

theorem sum_mono {n : Nat} {f g : Nat → Nat} (h : ∀ i, i < n → f i ≤ g i) : sum n f ≤ sum n g := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => exact Nat.add_le_add (ih fun i hi => h i (by omega)) (h n (by omega))

/-- `|cconv2| ≤ X (Σ |u|) (Σ |v|)` for an image bounded by `X`. -/
theorem cconv2_bound {u v : Nat → Int} {w : Nat → Nat → BitVec 32} {X : Nat}
    (hX : ∀ i j, (w i j).toInt.natAbs ≤ X) {a b : Nat} (ha : a < 4) (hb : b < 4) :
    (cconv2 4 4 3 3 (fun i j => (w i j).toInt) (outer u v) a b).natAbs ≤
      X * (sum 3 (fun p => (u p).natAbs) * sum 3 (fun q => (v q).natAbs)) := by
  rw [cconv2_eq ha hb (by omega) (by omega), sum_mul, mul_sum]
  refine Nat.le_trans (natAbs_isum _ _) (sum_mono fun p _ => Nat.le_trans (natAbs_isum _ _) ?_)
  rw [mul_sum, mul_sum]
  refine sum_mono fun q _ => ?_
  simp only [outer, Int.natAbs_mul]
  exact Nat.mul_le_mul_right _ (hX _ _)

theorem toInt_exact {z : Int} (h : z.natAbs < 2 ^ 31) : (BitVec.ofInt 32 z).toInt = z := by
  apply BitVec.toInt_ofInt_eq_self (by decide) <;> rcases Int.natAbs_eq z with e | e <;>
    rw [e] <;> simp only [show (32 - 1 : Nat) = 31 from rfl] <;> omega

/-- Under the bound, each word of `sep2d u v` (and of `direct2d (outer u v)`) read as two's
complement is the integer convolution. -/
theorem exact_under_bound {u v : Nat → Int} {w : Nat → Nat → BitVec 32} {X : Nat}
    (hX : ∀ i j, (w i j).toInt.natAbs ≤ X)
    (hS : X * (sum 3 (fun p => (u p).natAbs) * sum 3 (fun q => (v q).natAbs)) < 2 ^ 31) :
    (conv (outer u v) w).map (·.toInt) =
      (List.range 16).map fun t => cconv2 4 4 3 3 (fun i j => (w i j).toInt) (outer u v) (t / 4) (t % 4) := by
  simp only [conv, List.map_map]
  refine List.map_congr_left fun t ht => ?_
  have := List.mem_range.1 ht
  exact toInt_exact (Nat.lt_of_le_of_lt (cconv2_bound hX (by omega) (by omega)) hS)

/-! ## The emitted instances: kernels A and B -/

theorem kernels_conv (w : Nat → Nat → BitVec 32) :
    (direct2d kA).eval (image w) = some (conv kA w) ∧
      (sep2d (ofList uA) (ofList vA)).eval (image w) = some (conv kA w) ∧
    (direct2d kB).eval (image w) = some (conv kB w) ∧
      (sep2d (ofList uB) (ofList vB)).eval (image w) = some (conv kB w) := by
  have hA : check 3 3 kA (ofList uA) (ofList vA) = true := by decide +kernel
  have hB : check 3 3 kB (ofList uB) (ofList vB) = true := by decide +kernel
  have e : ∀ {K u v}, check 3 3 K u v = true → conv (outer u v) w = conv K w := fun h => by
    simp only [conv]
    exact List.map_congr_left fun t _ => congrArg _
      (cconv2_congr (fun p hp q hq => ((check_iff 3 3 _ _ _).1 h p hp q hq).symm) _ _)
  rw [direct2d_conv, direct2d_conv, sep2d_conv, sep2d_conv, e hA, e hB]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- The bound of `exact_under_bound` for the emitted kernels: `(Σ |u|) (Σ |v|)` is 16 for A
and 120 for B. -/
theorem kernel_sums :
    sum 3 (fun p => (ofList uA p).natAbs) * sum 3 (fun q => (ofList vA q).natAbs) = 16 ∧
    sum 3 (fun p => (ofList uB p).natAbs) * sum 3 (fun q => (ofList vB q).natAbs) = 120 := by
  decide +kernel

/-- C7: on the image of words `2^31 - 1`, outside the bound, both programs of kernel A return
`4294967280` (`.toInt` `-16`) at every index, and the integer convolution is `34359738352`; on
the image of words `2^32 - 1` (`.toInt` `-1`), inside the bound, they return the same word,
whose `.toInt` `-16` is the integer convolution. -/
theorem c7_overflow :
    (direct2d kA).eval (List.replicate 16 0x7FFFFFFF) = some (List.replicate 16 4294967280) ∧
    (sep2d (ofList uA) (ofList vA)).eval (List.replicate 16 0x7FFFFFFF) = some (List.replicate 16 4294967280) ∧
    (∀ a, a < 4 → ∀ b, b < 4 → cconv2 4 4 3 3 (fun _ _ => 2 ^ 31 - 1) kA a b = 34359738352) ∧
    (direct2d kA).eval (List.replicate 16 0xFFFFFFFF) = some (List.replicate 16 4294967280) ∧
    (sep2d (ofList uA) (ofList vA)).eval (List.replicate 16 0xFFFFFFFF) = some (List.replicate 16 4294967280) ∧
    (4294967280 : BitVec 32).toInt = -16 ∧
    (∀ a, a < 4 → ∀ b, b < 4 → cconv2 4 4 3 3 (fun _ _ => -1) kA a b = -16) := by
  decide +kernel

/-- The emitted programs, by name. -/
def emitted : List (String × ArrayProgram) :=
  [("direct2d_a", direct2d kA), ("sep2d_a", sep2d (ofList uA) (ofList vA)),
   ("direct2d_b", direct2d kB), ("sep2d_b", sep2d (ofList uB) (ofList vB))]

theorem programs_checked : emitted.all (·.2.checked) = true := by decide +kernel

/-! ## Rust and WGSL -/

def rustOf (name : String) (p : ArrayProgram) : Rust.ArrayFnDef := p.toRust name
def wgslOf (name : String) (p : ArrayProgram) : Wgsl.ArrayFnDef := p.toWgsl name

/-- For a checked program, the Rust AST returns what the program returns on every list of
arguments (`Ir.ArrayProgram.toRust_eval`). -/
theorem rust_eval (name : String) (p : ArrayProgram) (h : p.checked = true)
    (args : List (BitVec 32)) : (rustOf name p).eval args = p.eval args :=
  p.toRust_eval name h args

theorem wgsl_eval (name : String) (p : ArrayProgram) (h : p.checked = true)
    (args : List (BitVec 32)) : (wgslOf name p).eval args = p.eval args :=
  p.toWgsl_eval name h args

theorem wgsl_noConstArith (name : String) (p : ArrayProgram) (h : p.checked = true) :
    (wgslOf name p).noConstArith = true :=
  p.toWgsl_noConstArith name h

end SeparableConv
