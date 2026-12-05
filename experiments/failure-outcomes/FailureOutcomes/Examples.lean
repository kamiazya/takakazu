import Evidentc.Ir.Indexed
import Evidentc.Outcomes

/-!
# Examples over the whole `u32` input space

Each example is a declaration, a requirement and an implementation, with a theorem that the
check passes at every input (`*_checkAt`, a proof over all of `BitVec 32`, not an enumeration),
the resulting `Certified` (which adds justification, also proven), and the static check
decided by the kernel.

Implementations compute their values with the shared evidentc library where it defines the
operation: `Expr.eval` of the `u32` IR (division, wrapping addition, `select`), and
`Oob.load` of the indexed IR for an array read. The guard that decides the failure is a
Lean `if` in the implementation: the IR has no branch or failure of its own, so where the
guard sits in an execution (host or device, before or after the operation) is not modeled
here.
-/

namespace FailureOutcomes.Examples

open Evidentc Evidentc.Ir Evidentc.Outcomes

abbrev U32 := BitVec 32

/-- The environment of two immutable `u32` parameters. -/
def env2 (a b : U32) : Env := [("a", false, a), ("b", false, b)]

/-- The environment of three immutable `u32` parameters. -/
def env3 (a b c : U32) : Env := [("a", false, a), ("b", false, b), ("c", false, c)]

theorem eval_div (a b : U32) : (Expr.div (.var "a") (.var "b")).eval (env2 a b) = some (a / b) :=
  rfl

theorem eval_add (a b : U32) : (Expr.add (.var "a") (.var "b")).eval (env2 a b) = some (a + b) :=
  rfl

/-- The carry of `a + b`, computed in the IR as a value: `1` when the wrapped sum is below `a`. -/
def carryExpr : Expr := .select .lt (.add (.var "a") (.var "b")) (.var "a") (.lit 1) (.lit 0)

theorem eval_carry (a b : U32) :
    carryExpr.eval (env2 a b) = some (if (a + b).ult a then 1 else 0) := rfl

/-- Floor division as a relation: `q` is the quotient of `a` by `b`. It has no solution for
`b = 0`, which is what makes the zero divisor a mathematical failure. -/
def IsQuot (a b q : Nat) : Prop := q * b ≤ a ∧ a < (q + 1) * b

instance (a b q : Nat) : Decidable (IsQuot a b q) := by unfold IsQuot; infer_instance

theorem isQuot_div (a b : Nat) (hb : b ≠ 0) : IsQuot a b (a / b) := by
  have h1 := Nat.div_add_mod a b
  have h2 := Nat.mod_lt a (Nat.pos_of_ne_zero hb)
  constructor
  · rw [Nat.mul_comm]; omega
  · rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]; omega

theorem not_isQuot_zero (a q : Nat) : ¬ IsQuot a 0 q := by
  simp [IsQuot]

/-! ## Checked division -/

def divDecl : Decl (U32 × U32) U32 U32 where
  space := fun _ => true
  failures := [⟨"zeroDivisor", .mathematical, fun x => x.2 == 0, fun x => x.1, (1, 0)⟩]
  success := fun x q => decide (IsQuot x.1.toNat x.2.toNat q.toNat)
  successWitness := some ((7, 2), 3)

def divReq : Requirement (U32 × U32) := ⟨fun _ => true, [("zeroDivisor", .mathematical)], true⟩

/-- The zero divisor is checked first; otherwise the quotient is `Expr.eval` of `a / b`. The
`none` branch, which the IR's evaluation never takes here (`eval_div`), returns a failure that
the declaration does not have, so `divImpl_checkAt` also proves it unreachable. -/
def divImpl (x : U32 × U32) : Outcome U32 U32 :=
  if x.2 == 0 then .err "zeroDivisor" x.1
  else match (Expr.div (.var "a") (.var "b")).eval (env2 x.1 x.2) with
    | some q => .ok q
    | none => .err "evaluation" 0

theorem divDecl_static : staticCheck divReq divDecl = true := by decide

theorem divImpl_checkAt (x : U32 × U32) : checkAt divReq divDecl divImpl x = true := by
  obtain ⟨a, b⟩ := x
  by_cases hb : b = 0
  · subst hb; simp [checkAt, divReq, divDecl, divImpl, Decl.expected, firstCase]
  · have hb' : b.toNat ≠ 0 := fun h => hb (BitVec.eq_of_toNat_eq (by simpa using h))
    have := isQuot_div a.toNat b.toNat hb'
    have hb0 : ¬ b = 0#32 := hb
    simp [checkAt, divReq, divDecl, divImpl, Decl.expected, firstCase, hb, eval_div,
      BitVec.toNat_udiv, this, hb0]

theorem divDecl_justified : divDecl.Justified := by
  intro x _ he q
  obtain ⟨a, b⟩ := x
  by_cases hb : b = 0
  · subst hb; simp [divDecl, not_isQuot_zero]
  · have hb0 : ¬ b = 0#32 := hb
    simp [Decl.expected, divDecl, firstCase, hb0] at he

theorem div_certified : Certified divReq divDecl divImpl :=
  ⟨satisfies_of_check _ _ _ divDecl_static divImpl_checkAt, divDecl_justified⟩

/-! ## Checked addition (a realization failure) -/

/-- The success value is the exact sum; there is none when it does not fit in 32 bits. -/
def addDecl : Decl (U32 × U32) U32 (U32 × U32) where
  space := fun _ => true
  failures := [⟨"overflow", .realization, fun x => decide (2 ^ 32 ≤ x.1.toNat + x.2.toNat),
    fun x => x, (0xFFFFFFFF, 1)⟩]
  success := fun x v => decide (v.toNat = x.1.toNat + x.2.toNat)
  successWitness := some ((2, 3), 5)

def addReq : Requirement (U32 × U32) := ⟨fun _ => true, [("overflow", .realization)], true⟩

/-- The wrapped sum and its carry are both computed in the IR (`eval_add`, `eval_carry`): the
carry is a value chosen by `select`, a status beside the value; the implementation reports the
failure when the carry is `1`. -/
def addImpl (x : U32 × U32) : Outcome U32 (U32 × U32) :=
  match (Expr.add (.var "a") (.var "b")).eval (env2 x.1 x.2), carryExpr.eval (env2 x.1 x.2) with
  | some s, some c => if c == 1 then .err "overflow" x else .ok s
  | _, _ => .err "evaluation" x

theorem addDecl_static : staticCheck addReq addDecl = true := by decide

theorem addImpl_checkAt (x : U32 × U32) : checkAt addReq addDecl addImpl x = true := by
  obtain ⟨a, b⟩ := x
  have ha := a.isLt
  have hb := b.isLt
  have hs : (a + b).toNat = (a.toNat + b.toNat) % 2 ^ 32 := BitVec.toNat_add a b
  have hlt : (a + b).ult a = decide ((a + b).toNat < a.toNat) := by
    rw [Bool.eq_iff_iff, BitVec.ult_iff_lt, BitVec.lt_def]; simp
  simp only [checkAt, addReq, addDecl, addImpl, Decl.expected, firstCase, eval_add, eval_carry,
    hlt, Bool.not_true, Bool.false_or, Bool.true_and]
  by_cases ho : 2 ^ 32 ≤ a.toNat + b.toNat
  · have hc : (a.toNat + b.toNat) % 4294967296 < a.toNat := by omega
    simp [ho, hc]
  · have hc : ¬ (a.toNat + b.toNat) % 4294967296 < a.toNat := by omega
    have hsum : (a.toNat + b.toNat) % 4294967296 = a.toNat + b.toNat := by omega
    simp [ho, hc, hsum]

theorem addDecl_justified : addDecl.Justified := by
  intro x _ he v
  obtain ⟨a, b⟩ := x
  have hv := v.isLt
  by_cases ho : 2 ^ 32 ≤ a.toNat + b.toNat
  · simp only [addDecl, decide_eq_false_iff_not]; omega
  · simp [Decl.expected, addDecl, firstCase, ho] at he

theorem add_certified : Certified addReq addDecl addImpl :=
  ⟨satisfies_of_check _ _ _ addDecl_static addImpl_checkAt, addDecl_justified⟩

/-! ## Clamp with invalid bounds -/

/-- `v` is `x` clamped to `[lo, hi]`. It has no solution when `hi < lo`, since `lo ≤ v ≤ hi`
is then empty: invalid bounds are a mathematical failure, not a value. -/
def IsClamp (x lo hi v : Nat) : Prop :=
  lo ≤ v ∧ v ≤ hi ∧ (x < lo → v = lo) ∧ (hi < x → v = hi) ∧ (lo ≤ x → x ≤ hi → v = x)

instance (x lo hi v : Nat) : Decidable (IsClamp x lo hi v) := by unfold IsClamp; infer_instance

/-- The input is `(x, lo, hi)`; the payload of the failure is `(lo, hi)`. -/
def clampDecl : Decl (U32 × U32 × U32) U32 (U32 × U32) where
  space := fun _ => true
  failures := [⟨"invalidBounds", .mathematical, fun x => decide (x.2.2.toNat < x.2.1.toNat),
    fun x => x.2, (5, 7, 3)⟩]
  success := fun x v => decide (IsClamp x.1.toNat x.2.1.toNat x.2.2.toNat v.toNat)
  successWitness := some ((9, 3, 7), 7)

def clampReq : Requirement (U32 × U32 × U32) :=
  ⟨fun _ => true, [("invalidBounds", .mathematical)], true⟩

/-- The environment of `(x, lo, hi)`. -/
def clampEnv (x lo hi : U32) : Env := [("x", false, x), ("lo", false, lo), ("hi", false, hi)]

/-- Clamp in the `u32` IR, in the shape of `FExpr.clamp`: `hi` if `hi < x`, otherwise `lo` if
`x < lo`, otherwise `x`. Without a guard it returns a value also when `hi < lo`. -/
def clampExpr : Expr :=
  .select .lt (.var "hi") (.var "x") (.var "hi") (.select .lt (.var "x") (.var "lo") (.var "lo") (.var "x"))

theorem eval_clamp (x lo hi : U32) : clampExpr.eval (clampEnv x lo hi) =
    some (if hi.ult x then hi else if x.ult lo then lo else x) := rfl

def clampImpl (x : U32 × U32 × U32) : Outcome U32 (U32 × U32) :=
  if x.2.2.ult x.2.1 then .err "invalidBounds" x.2
  else match clampExpr.eval (clampEnv x.1 x.2.1 x.2.2) with
    | some v => .ok v
    | none => .err "evaluation" x.2

theorem clampDecl_static : staticCheck clampReq clampDecl = true := by decide

theorem ult_eq (a b : U32) : a.ult b = decide (a.toNat < b.toNat) := by
  rw [Bool.eq_iff_iff, BitVec.ult_iff_lt, BitVec.lt_def]; simp

theorem clampImpl_checkAt (x : U32 × U32 × U32) : checkAt clampReq clampDecl clampImpl x = true := by
  obtain ⟨x, lo, hi⟩ := x
  simp only [checkAt, clampReq, clampDecl, clampImpl, Decl.expected, firstCase, eval_clamp,
    ult_eq, Bool.not_true, Bool.false_or, Bool.true_and]
  by_cases hb : hi.toNat < lo.toNat
  · simp [hb]
  · by_cases h1 : hi.toNat < x.toNat
    · simp [hb, h1, IsClamp]; omega
    · by_cases h2 : x.toNat < lo.toNat
      · simp [hb, h1, h2, IsClamp]; omega
      · simp [hb, h1, h2, IsClamp]; omega

theorem clampDecl_justified : clampDecl.Justified := by
  intro x _ he v
  obtain ⟨x, lo, hi⟩ := x
  by_cases hb : hi.toNat < lo.toNat
  · simp only [clampDecl, decide_eq_false_iff_not, IsClamp]; omega
  · simp [Decl.expected, clampDecl, firstCase, hb] at he

theorem clamp_certified : Certified clampReq clampDecl clampImpl :=
  ⟨satisfies_of_check _ _ _ clampDecl_static clampImpl_checkAt, clampDecl_justified⟩

/-! ## Addition then division: two overlapping failures -/

/-- The input is `(a, b, c)` and the result `(a + b) / c` with the sum computed in `u32`: a
success value is the quotient of the exact sum, and the sum must fit. Both failures carry the
exact sum. Where the sum overflows and `c = 0`, both apply; the order says that overflow wins,
as in an evaluation that computes the sum first. -/
def addDivDecl : Decl (U32 × U32 × U32) U32 Nat where
  space := fun _ => true
  failures :=
    [⟨"overflow", .realization, fun x => decide (2 ^ 32 ≤ x.1.toNat + x.2.1.toNat),
      fun x => x.1.toNat + x.2.1.toNat, (0xFFFFFFFF, 1, 1)⟩,
     ⟨"zeroDivisor", .mathematical, fun x => x.2.2 == 0,
      fun x => x.1.toNat + x.2.1.toNat, (1, 1, 0)⟩]
  success := fun x q => decide (x.1.toNat + x.2.1.toNat < 2 ^ 32 ∧
    IsQuot (x.1.toNat + x.2.1.toNat) x.2.2.toNat q.toNat)
  successWitness := some ((3, 4, 2), 3)

def addDivReq : Requirement (U32 × U32 × U32) :=
  ⟨fun _ => true, [("overflow", .realization), ("zeroDivisor", .mathematical)], true⟩

def addDivExpr : Expr := .div (.add (.var "a") (.var "b")) (.var "c")

theorem eval_addDiv (a b c : U32) : addDivExpr.eval (env3 a b c) = some ((a + b) / c) := rfl

theorem eval_carry3 (a b c : U32) :
    carryExpr.eval (env3 a b c) = some (if (a + b).ult a then 1 else 0) := rfl

/-- The carry first, then the divisor, then the IR's `(a + b) / c`. -/
def addDivImpl (x : U32 × U32 × U32) : Outcome U32 Nat :=
  match carryExpr.eval (env3 x.1 x.2.1 x.2.2) with
  | some k =>
    if k == 1 then .err "overflow" (x.1.toNat + x.2.1.toNat)
    else if x.2.2 == 0 then .err "zeroDivisor" (x.1.toNat + x.2.1.toNat)
    else match addDivExpr.eval (env3 x.1 x.2.1 x.2.2) with
      | some q => .ok q
      | none => .err "evaluation" 0
  | none => .err "evaluation" 0

theorem addDivDecl_static : staticCheck addDivReq addDivDecl = true := by decide

theorem addDivImpl_checkAt (x : U32 × U32 × U32) :
    checkAt addDivReq addDivDecl addDivImpl x = true := by
  obtain ⟨a, b, c⟩ := x
  have ha := a.isLt
  have hb := b.isLt
  have hs : (a + b).toNat = (a.toNat + b.toNat) % 2 ^ 32 := BitVec.toNat_add a b
  simp only [checkAt, addDivReq, addDivDecl, addDivImpl, Decl.expected, firstCase, eval_carry3,
    eval_addDiv, ult_eq, Bool.not_true, Bool.false_or, Bool.true_and]
  by_cases ho : 2 ^ 32 ≤ a.toNat + b.toNat
  · have hc : (a.toNat + b.toNat) % 4294967296 < a.toNat := by omega
    simp [ho, hc]
  · have hc : ¬ (a.toNat + b.toNat) % 4294967296 < a.toNat := by omega
    have hsum : (a + b).toNat = a.toNat + b.toNat := by omega
    by_cases hz : c = 0#32
    · simp [ho, hc, hz]
    · have hc' : c.toNat ≠ 0 := fun h => hz (BitVec.eq_of_toNat_eq (by simpa using h))
      have := isQuot_div (a.toNat + b.toNat) c.toNat hc'
      simp [ho, hc, hz, BitVec.toNat_udiv, hsum, this]
      omega

theorem addDivDecl_justified : addDivDecl.Justified := by
  intro x _ he q
  obtain ⟨a, b, c⟩ := x
  by_cases ho : 2 ^ 32 ≤ a.toNat + b.toNat
  · simp only [addDivDecl, decide_eq_false_iff_not]; omega
  · by_cases hz : c = 0#32
    · subst hz; simp [addDivDecl, not_isQuot_zero]
    · simp [Decl.expected, addDivDecl, firstCase, ho, hz] at he

theorem addDiv_certified : Certified addDivReq addDivDecl addDivImpl :=
  ⟨satisfies_of_check _ _ _ addDivDecl_static addDivImpl_checkAt, addDivDecl_justified⟩

/-! ## Indexed access out of bounds -/

/-- The input is an array and an index. Two failures overlap: an empty array, and an index
out of bounds, which every index of an empty array is. The empty array comes first. The
payload is the index and the length. -/
def getDecl : Decl (List U32 × U32) U32 (Nat × Nat) where
  space := fun _ => true
  failures :=
    [⟨"empty", .mathematical, fun x => x.1.isEmpty, fun x => (x.2.toNat, x.1.length), ([], 0)⟩,
     ⟨"outOfBounds", .mathematical, fun x => decide (x.1.length ≤ x.2.toNat),
      fun x => (x.2.toNat, x.1.length), ([7], 1)⟩]
  success := fun x v => decide (x.1[x.2.toNat]? = some v)
  successWitness := some (([7, 8], 1), 8)

def getReq : Requirement (List U32 × U32) :=
  ⟨fun _ => true, [("empty", .mathematical), ("outOfBounds", .mathematical)], true⟩

/-- The read is `Oob.load` of the indexed IR under `Oob.trap` (an access out of range has no
value), behind a guard. -/
def getImpl (x : List U32 × U32) : Outcome U32 (Nat × Nat) :=
  if x.1.isEmpty then .err "empty" (x.2.toNat, x.1.length)
  else if x.1.length ≤ x.2.toNat then .err "outOfBounds" (x.2.toNat, x.1.length)
  else match Oob.trap.load x.1 x.2 with
    | some v => .ok v
    | none => .err "trap" (x.2.toNat, x.1.length)

theorem getDecl_static : staticCheck getReq getDecl = true := by decide

theorem getImpl_checkAt (x : List U32 × U32) : checkAt getReq getDecl getImpl x = true := by
  obtain ⟨xs, i⟩ := x
  simp only [checkAt, getReq, getDecl, getImpl, Decl.expected, firstCase, Bool.not_true,
    Bool.false_or, Bool.true_and]
  by_cases he : xs.isEmpty = true
  · simp [he]
  · by_cases hi : xs.length ≤ i.toNat
    · simp [he, hi]
    · have hlt : i.toNat < xs.length := by omega
      simp [he, hi, Oob.load_eq Oob.trap hlt]

theorem getDecl_justified : getDecl.Justified := by
  intro x _ he v
  obtain ⟨xs, i⟩ := x
  by_cases hi : xs.length ≤ i.toNat
  · simp [getDecl, List.getElem?_eq_none hi]
  · have hne : xs.isEmpty = false := by
      cases xs with
      | nil => simp at hi
      | cons _ _ => rfl
    simp [Decl.expected, getDecl, firstCase, hne, hi] at he

theorem get_certified : Certified getReq getDecl getImpl :=
  ⟨satisfies_of_check _ _ _ getDecl_static getImpl_checkAt, getDecl_justified⟩

end FailureOutcomes.Examples
