import FailureOutcomes.Examples

/-!
# Falsification controls

Each control is a declaration, a requirement or an implementation that the check must reject.
For each, a theorem shows that the check returns `false`: the pointwise check at a
counterexample (`*_rejected`, decided by the kernel), or the whole check for every
implementation and list of inputs (`*_checkAll`, from the unmet static obligations `*_unmet`
by `checkAll_eq_false_of_unmet`); and a theorem that a property fails (`*_not_*`), for the whole
input space, not only at the counterexample. Justification is not part of the Boolean check,
so a control that violates only justification has only its negation.
-/

namespace FailureOutcomes.Controls

open Evidentc Evidentc.Ir Evidentc.Outcomes FailureOutcomes.Examples

/-- A failure of the pointwise check at one input refutes `Satisfies`. -/
theorem not_satisfies_of_checkAt {α β ε : Type} [DecidableEq ε] {req : Requirement α}
    {d : Decl α β ε} {impl : α → Outcome β ε} (x : α) (h : checkAt req d impl x = false) :
    ¬ Satisfies req d impl := by
  intro hs
  rw [checkAt_of_satisfies hs x] at h
  cases h

/-- A declared failure missing from the allowed ones, or the reverse, refutes `Allowed`. -/
theorem not_allowed_of {α β ε : Type} {req : Requirement α} {d : Decl α β ε}
    (p : String × FailureKind) (h : (p ∈ d.signature) ≠ (p ∈ req.failures)) : ¬ d.Allowed req :=
  fun ha => h (propext (ha p))

/-! ## Always-error implementation -/

def alwaysErrImpl (x : U32 × U32) : Outcome U32 U32 := .err "zeroDivisor" x.1

theorem alwaysErrImpl_rejected : checkAt divReq divDecl alwaysErrImpl (7, 2) = false := by decide

theorem alwaysErrImpl_counterexample :
    counterexample divReq divDecl alwaysErrImpl [(1, 0), (7, 2)] = some (7, 2) := by decide

theorem alwaysErrImpl_not_satisfies : ¬ Satisfies divReq divDecl alwaysErrImpl :=
  not_satisfies_of_checkAt _ alwaysErrImpl_rejected

/-! ## Always-error declaration

The declaration fails everywhere and the always-error implementation agrees with it at every
input; the rejection does not depend on the implementation. -/

def alwaysErrDecl : Decl (U32 × U32) U32 U32 :=
  { divDecl with
    failures := [⟨"zeroDivisor", .mathematical, fun _ => true, fun x => x.1, (1, 0)⟩] }

theorem alwaysErrDecl_conforms (x : U32 × U32) :
    checkAt divReq alwaysErrDecl alwaysErrImpl x = true := by
  simp [checkAt, divReq, alwaysErrDecl, divDecl, alwaysErrImpl, Decl.expected, firstCase]

theorem alwaysErrDecl_unmet :
    unmet divReq alwaysErrDecl = ["success is witnessed where required"] := by decide

theorem alwaysErrDecl_checkAll (impl : U32 × U32 → Outcome U32 U32) (xs : List (U32 × U32)) :
    checkAll divReq alwaysErrDecl impl xs = false :=
  checkAll_eq_false_of_unmet impl xs (by rw [alwaysErrDecl_unmet]; simp)

theorem alwaysErrDecl_not_justified : ¬ alwaysErrDecl.Justified :=
  not_justified_of (7, 2) 3 rfl (by decide) (by decide)

/-- Success is not reachable at all, not only at the given witness. -/
theorem alwaysErrDecl_not_successReachable : ¬ alwaysErrDecl.SuccessReachable := by
  intro ⟨x, v, _, he, _⟩
  simp [Decl.expected, alwaysErrDecl, firstCase] at he

/-! ## Missing case -/

/-- Division without the zero-divisor failure, with an implementation that returns the IR's
`a / b`, which is `0` for `b = 0`. -/
def missingDecl : Decl (U32 × U32) U32 U32 := { divDecl with failures := [] }

def unguardedDivImpl (x : U32 × U32) : Outcome U32 U32 :=
  match (Expr.div (.var "a") (.var "b")).eval (env2 x.1 x.2) with
  | some q => .ok q
  | none => .err "evaluation" 0

/-- Against the requirement, the missing case is an unmet static obligation. -/
theorem missingDecl_unmet :
    unmet divReq missingDecl = ["every allowed failure is declared"] := by decide

theorem missingDecl_checkAll (impl : U32 × U32 → Outcome U32 U32) (xs : List (U32 × U32)) :
    checkAll divReq missingDecl impl xs = false :=
  checkAll_eq_false_of_unmet impl xs (by rw [missingDecl_unmet]; simp)

theorem missingDecl_not_allowed : ¬ missingDecl.Allowed divReq :=
  not_allowed_of ("zeroDivisor", .mathematical) (by simp [Decl.signature, missingDecl, divReq])

/-- With the failure also dropped from the requirement, the pointwise check finds the zero
divisor: the IR's value `0` is not a quotient. -/
def noFailureReq : Requirement (U32 × U32) := ⟨fun _ => true, [], true⟩

theorem missingDecl_rejected : checkAt noFailureReq missingDecl unguardedDivImpl (1, 0) = false := by
  decide

theorem missingDecl_not_satisfies : ¬ Satisfies noFailureReq missingDecl unguardedDivImpl :=
  not_satisfies_of_checkAt _ missingDecl_rejected

/-- And the declaration is not total: no outcome is admitted at a zero divisor. -/
theorem missingDecl_not_total : ¬ missingDecl.Total := by
  intro h
  obtain ⟨o, ho⟩ := h (1, 0) rfl
  cases o with
  | ok q => have := ho.2; simp [missingDecl, divDecl, not_isQuot_zero] at this
  | err n e => simp [Decl.Admits, Decl.expected, missingDecl, firstCase] at ho

/-! ## Unhandled failure -/

/-- Clamp without the guard: the IR's clamp returns a value also for invalid bounds. -/
def unguardedClampImpl (x : U32 × U32 × U32) : Outcome U32 (U32 × U32) :=
  match clampExpr.eval (clampEnv x.1 x.2.1 x.2.2) with
  | some v => .ok v
  | none => .err "evaluation" x.2

theorem unguardedClamp_rejected :
    checkAt clampReq clampDecl unguardedClampImpl (5, 7, 3) = false := by decide

theorem unguardedClamp_not_satisfies : ¬ Satisfies clampReq clampDecl unguardedClampImpl :=
  not_satisfies_of_checkAt _ unguardedClamp_rejected

/-- An array read without the guard, under `Oob.zeroSkip` (a read out of range returns `0`, one
of the outcomes WGSL allows): the failure becomes a value. -/
def zeroSkipGetImpl (x : List U32 × U32) : Outcome U32 (Nat × Nat) :=
  match Oob.zeroSkip.load x.1 x.2 with
  | some v => .ok v
  | none => .err "trap" (x.2.toNat, x.1.length)

theorem zeroSkipGet_rejected : checkAt getReq getDecl zeroSkipGetImpl ([7], 1) = false := by decide

theorem zeroSkipGet_not_satisfies : ¬ Satisfies getReq getDecl zeroSkipGetImpl :=
  not_satisfies_of_checkAt _ zeroSkipGet_rejected

/-- The same read under `Oob.trap`: out of range it has no value, which this model can only
report as a failure that the declaration does not have. -/
def trapGetImpl (x : List U32 × U32) : Outcome U32 (Nat × Nat) :=
  match Oob.trap.load x.1 x.2 with
  | some v => .ok v
  | none => .err "trap" (x.2.toNat, x.1.length)

theorem trapGet_rejected : checkAt getReq getDecl trapGetImpl ([7], 1) = false := by decide

theorem trapGet_not_satisfies : ¬ Satisfies getReq getDecl trapGetImpl :=
  not_satisfies_of_checkAt _ trapGet_rejected

/-! ## Overlapping failures reordered -/

/-- The two failures of `addDivDecl` swapped: the zero divisor wins where both apply. -/
def addDivSwapped : Decl (U32 × U32 × U32) U32 Nat :=
  { addDivDecl with failures := addDivDecl.failures.reverse }

/-- Both cases stay reachable, so the static check passes ... -/
theorem addDivSwapped_static : staticCheck addDivReq addDivSwapped = true := by decide

/-- ... and the implementation for the original order is rejected where both apply. -/
theorem addDivSwapped_rejected :
    checkAt addDivReq addDivSwapped addDivImpl (0xFFFFFFFF, 1, 0) = false := by decide

theorem addDivSwapped_not_satisfies : ¬ Satisfies addDivReq addDivSwapped addDivImpl :=
  not_satisfies_of_checkAt _ addDivSwapped_rejected

/-- The two failures of `getDecl` swapped: every empty array is out of bounds, so `empty` is
shadowed. -/
def getSwapped : Decl (List U32 × U32) U32 (Nat × Nat) :=
  { getDecl with failures := getDecl.failures.reverse }

theorem getSwapped_unmet :
    unmet getReq getSwapped = ["every failure case is selected at its witness"] := by decide

theorem getSwapped_checkAll (impl : List U32 × U32 → Outcome U32 (Nat × Nat))
    (xs : List (List U32 × U32)) : checkAll getReq getSwapped impl xs = false :=
  checkAll_eq_false_of_unmet impl xs (by rw [getSwapped_unmet]; simp)

theorem getSwapped_not_nonVacuous : ¬ getSwapped.NonVacuous := by
  intro h
  obtain ⟨⟨xs, i⟩, _, hx⟩ := h 1 (by decide)
  cases xs <;> simp [getSwapped, getDecl, firstIdx] at hx

/-! ## Unreachable required outcome -/

/-- Unsigned division declared with an overflow failure, which the requirement also lists:
no input selects it, since `a / b ≤ a < 2^32`. -/
def divOverflowDecl : Decl (U32 × U32) U32 U32 :=
  { divDecl with failures := divDecl.failures ++
      [⟨"overflow", .realization, fun x => decide (2 ^ 32 ≤ x.1.toNat / x.2.toNat), fun x => x.1,
        (0xFFFFFFFF, 1)⟩] }

def divOverflowReq : Requirement (U32 × U32) :=
  ⟨fun _ => true, [("zeroDivisor", .mathematical), ("overflow", .realization)], true⟩

theorem divOverflow_unmet :
    unmet divOverflowReq divOverflowDecl = ["every failure case is selected at its witness"] := by
  decide

theorem divOverflow_checkAll (impl : U32 × U32 → Outcome U32 U32) (xs : List (U32 × U32)) :
    checkAll divOverflowReq divOverflowDecl impl xs = false :=
  checkAll_eq_false_of_unmet impl xs (by rw [divOverflow_unmet]; simp)

theorem divOverflow_not_nonVacuous : ¬ divOverflowDecl.NonVacuous := by
  intro h
  obtain ⟨⟨a, b⟩, _, hx⟩ := h 1 (by decide)
  have : a.toNat / b.toNat < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) a.isLt
  have hn : ¬ 2 ^ 32 ≤ a.toNat / b.toNat := Nat.not_le.2 this
  by_cases hb : b = 0#32 <;>
    simp [divOverflowDecl, divDecl, firstIdx, hb, hn] at hx

/-! ## Silently narrowed domain -/

/-- Division declared only on non-zero divisors, without the failure. -/
def narrowedDecl : Decl (U32 × U32) U32 U32 :=
  { divDecl with space := fun x => x.2 != 0, failures := [] }

theorem narrowed_rejected : checkAt noFailureReq narrowedDecl unguardedDivImpl (1, 0) = false := by
  decide

theorem narrowed_not_covers : ¬ narrowedDecl.Covers noFailureReq := by
  intro h
  have := h (1, 0) rfl
  revert this
  decide

/-- Addition with an extra failure `unsupported` for large operands, where the exact sum
exists. Its requirement allows it and an implementation agrees with it, so `Satisfies` alone
does not reject it; justification does, and the original requirement does. -/
def unsupportedDecl : Decl (U32 × U32) U32 (U32 × U32) :=
  { addDecl with failures := addDecl.failures ++
      [⟨"unsupported", .realization, fun x => decide (2 ^ 31 ≤ x.1.toNat), fun x => x,
        (0x80000000, 0)⟩] }

def unsupportedReq : Requirement (U32 × U32) :=
  ⟨fun _ => true, [("overflow", .realization), ("unsupported", .realization)], true⟩

theorem unsupported_static : staticCheck unsupportedReq unsupportedDecl = true := by decide

theorem unsupported_unmet :
    unmet addReq unsupportedDecl = ["every declared failure is allowed"] := by decide

theorem unsupported_checkAll (impl : U32 × U32 → Outcome U32 (U32 × U32))
    (xs : List (U32 × U32)) : checkAll addReq unsupportedDecl impl xs = false :=
  checkAll_eq_false_of_unmet impl xs (by rw [unsupported_unmet]; simp)

theorem unsupported_not_allowed : ¬ unsupportedDecl.Allowed addReq :=
  not_allowed_of ("unsupported", .realization) (by simp [Decl.signature, unsupportedDecl, addDecl, addReq])

theorem unsupported_not_justified : ¬ unsupportedDecl.Justified :=
  not_justified_of (0x80000000, 0) 0x80000000 rfl (by decide) (by decide)

/-! ## Incorrectly written predicate -/

/-- Clamp whose failure is written `hi ≤ lo` for `hi < lo`: it fails on `lo = hi`, where the
clamp has a value. -/
def clampLeDecl : Decl (U32 × U32 × U32) U32 (U32 × U32) :=
  { clampDecl with failures :=
      [⟨"invalidBounds", .mathematical, fun x => decide (x.2.2.toNat ≤ x.2.1.toNat), fun x => x.2,
        (5, 7, 3)⟩] }

theorem clampLe_rejected : checkAt clampReq clampLeDecl clampImpl (5, 3, 3) = false := by decide

theorem clampLe_not_satisfies : ¬ Satisfies clampReq clampLeDecl clampImpl :=
  not_satisfies_of_checkAt _ clampLe_rejected

theorem clampLe_not_justified : ¬ clampLeDecl.Justified :=
  not_justified_of (5, 3, 3) 3 rfl (by decide) (by decide)

/-- Addition then division with the exact quotient as success, so that the sum need not fit:
the overflow failure is then not justified where the quotient fits (`(2^32 - 1 + 1) / 2`). A
realization failure of an intermediate value is justified only when the success relation
says that the intermediate value is computed in the representation. -/
def addDivExactDecl : Decl (U32 × U32 × U32) U32 Nat :=
  { addDivDecl with
    success := fun x q => decide (IsQuot (x.1.toNat + x.2.1.toNat) x.2.2.toNat q.toNat) }

theorem addDivExact_not_justified : ¬ addDivExactDecl.Justified :=
  not_justified_of (0xFFFFFFFF, 1, 2) 0x80000000 rfl (by decide) (by decide)

/-! ## Wrong payload -/

/-- The right failure name with a wrong payload: `0` instead of the dividend. -/
def wrongPayloadImpl (x : U32 × U32) : Outcome U32 U32 :=
  if x.2 == 0 then .err "zeroDivisor" 0 else divImpl x

theorem wrongPayload_rejected : checkAt divReq divDecl wrongPayloadImpl (1, 0) = false := by
  decide

theorem wrongPayload_not_satisfies : ¬ Satisfies divReq divDecl wrongPayloadImpl :=
  not_satisfies_of_checkAt _ wrongPayload_rejected

/-! ## Duplicated failure names -/

/-- Two cases named `zeroDivisor`, the second for a divisor of `1`; each is selected at its
witness, so only distinctness is unmet. -/
def dupDecl : Decl (U32 × U32) U32 U32 :=
  { divDecl with failures := divDecl.failures ++
      [⟨"zeroDivisor", .mathematical, fun x => x.2 == 1, fun x => x.1, (1, 1)⟩] }

theorem dup_unmet : unmet divReq dupDecl = ["failure names are distinct"] := by decide

theorem dup_checkAll (impl : U32 × U32 → Outcome U32 U32) (xs : List (U32 × U32)) :
    checkAll divReq dupDecl impl xs = false :=
  checkAll_eq_false_of_unmet impl xs (by rw [dup_unmet]; simp)

theorem dup_not_distinct : ¬ dupDecl.DistinctNames := by
  simp [Decl.DistinctNames, dupDecl, divDecl]

/-! ## Kind mismatch -/

/-- A requirement that allows `zeroDivisor` as a realization failure, where `divDecl` declares
it mathematical. -/
def realizationDivReq : Requirement (U32 × U32) :=
  ⟨fun _ => true, [("zeroDivisor", .realization)], true⟩

theorem kindMismatch_unmet :
    unmet realizationDivReq divDecl =
      ["every declared failure is allowed", "every allowed failure is declared"] := by decide

theorem kindMismatch_checkAll (impl : U32 × U32 → Outcome U32 U32) (xs : List (U32 × U32)) :
    checkAll realizationDivReq divDecl impl xs = false :=
  checkAll_eq_false_of_unmet impl xs (by rw [kindMismatch_unmet]; simp)

theorem kindMismatch_not_allowed : ¬ divDecl.Allowed realizationDivReq :=
  not_allowed_of ("zeroDivisor", .mathematical)
    (by simp [Decl.signature, divDecl, realizationDivReq])

end FailureOutcomes.Controls
