import RuntimeMonitor.Sound
import RuntimeMonitor.Record

/-!
# One kernel: the midpoint of two words

`midpoint(a, b) = (a + b) >> 1` on `u32`, with a wrapping sum. Two contracts over the inputs
`a`, `b` and the output `y`:

* `between`: `y` lies between `a` and `b`, `(a ≤ y ∧ y ≤ b) ∨ (b ≤ y ∧ y ≤ a)`;
* `near`: if `|a - b| ≤ 32` then `|y - a| ≤ 16`, a tolerance with the numbers written in the
  contract.

The kernel satisfies `between` exactly on the inputs whose sum does not wrap
(`midpoint_between_iff`), which is a proof about every input. The monitor is for the caller who
has no such precondition.

Generated programs (`generated`): `monitorBetween` and `monitorNear`, functions of `(a, b, y)`
that return the verdict; `midpointMonitored`, which returns `[y, verdict of between]`; and
`midpointEnforced`, which returns `[y, 1]` or `[0, 0]`. Their values on every argument are
`monitorBetween_eval`, `monitorNear_eval`, `midpointMonitored_eval` and `midpointEnforced_eval`,
and `targets` states the same of the Rust and WGSL ASTs.

Fixed facts, decided by the kernel:

* `samples_all_success` and `unsampled_violation`: `between` succeeds on each of the sixteen
  inputs of `samples`, and is violated on `(0xFFFFFFFF, 3)`, which is not one of them. So
  `between` is not sound for the kernel (`between_not_sound`).
* `enforcement_changes_result`: on `(0xFFFFFFFF, 3)` the kernel returns `1`, the monitored
  kernel `[1, 0]` and the enforced kernel `[0, 0]`.
* `nearF32_unsupported`: the binary32 tolerance gets no monitor, and every call is `unsupported`.
* `trivial_refused`: `0 ≤ y` is in the fragment and gets no monitor, because the IR check
  rejects a comparison that is always false.
* `near_vacuous_success`: on `(0, 100, 50)` `near` succeeds because its precondition fails.
* Negative controls: `weaker_bound_passes`, `mutated_tolerance_passes`, `off_not_success`,
  `sampling_misses`.
-/

namespace RuntimeMonitor

open Evidentc Evidentc.Ir OverflowPolicy

def ta : Term := .var "a"
def tb : Term := .var "b"
def ty : Term := .var "y"

/-- The names of a call: the inputs `a` and `b`, then the output `y`. -/
def sig : List String := ["a", "b", "y"]

def midExpr : Expr := .shr (.add (.var "a") (.var "b")) 1

/-- The unmonitored kernel. -/
def midpoint : Program := ⟨["a", "b"], [], midExpr⟩

def mid (a b : BitVec 32) : BitVec 32 := (a + b) >>> 1

theorem midpoint_eval (a b : BitVec 32) : midpoint.eval [a, b] = some (mid a b) := by
  simp [midpoint, midExpr, Program.eval, paramEnv, execStmts, Expr.eval, Ir.Env.lookup, mid]

/-! ## The contracts -/

def between : Contract :=
  .or (.and (.atom (.le ta ty)) (.atom (.le ty tb))) (.and (.atom (.le tb ty)) (.atom (.le ty ta)))

def near : Contract := Contract.imp (.atom (.within ta tb 32)) (.atom (.within ty ta 16))

/-- The tolerance of `near` as a binary32 atom (`16.0` is `0x41800000`): outside the fragment. -/
def nearF32 : Contract := .atom (.withinF32 ty ta 0x41800000)

def Between (a b y : BitVec 32) : Prop :=
  (a.toNat ≤ y.toNat ∧ y.toNat ≤ b.toNat) ∨ (b.toNat ≤ y.toNat ∧ y.toNat ≤ a.toNat)

instance (a b y : BitVec 32) : Decidable (Between a b y) := inferInstanceAs (Decidable (_ ∨ _))

def Near (a b y : BitVec 32) : Prop :=
  ((a.toNat : Int) - b.toNat).natAbs ≤ 32 → ((y.toNat : Int) - a.toNat).natAbs ≤ 16

instance (a b y : BitVec 32) : Decidable (Near a b y) := inferInstanceAs (Decidable (_ → _))

theorem between_holds (ρ : RefinedValues.Env) :
    between.Holds ρ ↔ Between (ρ "a") (ρ "b") (ρ "y") := Iff.rfl

theorem near_holds (ρ : RefinedValues.Env) : near.Holds ρ ↔ Near (ρ "a") (ρ "b") (ρ "y") := by
  unfold near
  rw [Contract.imp_holds]
  show (Atom.Holds ρ _ → Atom.Holds ρ _) ↔ _
  rw [Atom.within_iff_natAbs, Atom.within_iff_natAbs]
  rfl

theorem envOf_sig (a b y : BitVec 32) :
    envOf sig [a, b, y] "a" = a ∧ envOf sig [a, b, y] "b" = b ∧ envOf sig [a, b, y] "y" = y :=
  ⟨rfl, rfl, rfl⟩

theorem envOf_set (a b v : BitVec 32) :
    (envOf ["a", "b"] [a, b]).set "y" v "a" = a ∧ (envOf ["a", "b"] [a, b]).set "y" v "b" = b ∧
      (envOf ["a", "b"] [a, b]).set "y" v "y" = v :=
  ⟨rfl, rfl, rfl⟩

/-! ## The generated programs -/

/-- **The generator returns the four programs.** -/
theorem generated :
    (monitor? sig between).isSome = true ∧ (monitor? sig near).isSome = true ∧
      (monitored? ["a", "b"] "y" midExpr between).isSome = true ∧
      (enforced? ["a", "b"] "y" "ok" midExpr between 0).isSome = true := by
  decide +kernel

def monitorBetween : Program := (monitor? sig between).get generated.1
def monitorNear : Program := (monitor? sig near).get generated.2.1
def midpointMonitored : ArrayProgram :=
  (monitored? ["a", "b"] "y" midExpr between).get generated.2.2.1
def midpointEnforced : ArrayProgram :=
  (enforced? ["a", "b"] "y" "ok" midExpr between 0).get generated.2.2.2

theorem monitorBetween_spec : monitor? sig between = some monitorBetween := (Option.some_get _).symm
theorem monitorNear_spec : monitor? sig near = some monitorNear := (Option.some_get _).symm
theorem midpointMonitored_spec :
    monitored? ["a", "b"] "y" midExpr between = some midpointMonitored := (Option.some_get _).symm
theorem midpointEnforced_spec :
    enforced? ["a", "b"] "y" "ok" midExpr between 0 = some midpointEnforced :=
  (Option.some_get _).symm

/-- **`monitor_between` returns `1` if `y` is between `a` and `b` and `0` if not**, on every
argument. -/
theorem monitorBetween_eval (a b y : BitVec 32) :
    monitorBetween.eval [a, b, y] = some (bit (Between a b y)) := by
  rw [monitor?_eval monitorBetween_spec rfl]
  simp only [between_holds, (envOf_sig a b y).1, (envOf_sig a b y).2.1, (envOf_sig a b y).2.2]

/-- **`monitor_near` returns `1` if `|a - b| ≤ 32` implies `|y - a| ≤ 16` and `0` if not**, on
every argument. -/
theorem monitorNear_eval (a b y : BitVec 32) :
    monitorNear.eval [a, b, y] = some (bit (Near a b y)) := by
  rw [monitor?_eval monitorNear_spec rfl]
  simp only [near_holds, (envOf_sig a b y).1, (envOf_sig a b y).2.1, (envOf_sig a b y).2.2]

/-- **`midpoint_monitored` returns the kernel's value and the verdict of `between`**, on every
argument: the first word is what the unmonitored `midpoint` returns (`midpoint_eval`). -/
theorem midpointMonitored_eval (a b : BitVec 32) :
    midpointMonitored.eval [a, b] = some [mid a b, bit (Between a b (mid a b))] := by
  rw [monitored?_eval midpointMonitored_spec rfl (midpoint_eval a b)]
  simp only [between_holds, (envOf_set a b _).1, (envOf_set a b _).2.1, (envOf_set a b _).2.2]

/-- **`midpoint_enforced` returns `[y, 1]` where `between` holds and `[0, 0]` where it does
not**, on every argument. -/
theorem midpointEnforced_eval (a b : BitVec 32) :
    midpointEnforced.eval [a, b] =
      some (checkedWords (if Between a b (mid a b) then some (mid a b) else none)) := by
  rw [enforced?_checkedWords midpointEnforced_spec rfl (midpoint_eval a b)]
  simp only [between_holds, (envOf_set a b _).1, (envOf_set a b _).2.1, (envOf_set a b _).2.2]

/-- **The kernel satisfies `between` exactly where the sum does not wrap.** -/
theorem midpoint_between_iff (a b : BitVec 32) :
    Between a b (mid a b) ↔ a.toNat + b.toNat < 2 ^ 32 := by
  have ha := a.isLt
  have hb := b.isLt
  unfold Between mid
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_add, Nat.shiftRight_eq_div_pow]
  omega

/-- **The Rust and WGSL functions** return what the programs return, on every argument
(`OverflowPolicy.rust_eval`, `wgsl_eval`, `rustArray_eval`, `wgslArray_eval`). -/
theorem targets (a b y : BitVec 32) :
    (rustOf "monitor_between" monitorBetween).eval [a, b, y] = some (bit (Between a b y)) ∧
      (wgslOf "monitor_between" monitorBetween).eval [a, b, y] = some (bit (Between a b y)) ∧
      (rustOf "monitor_near" monitorNear).eval [a, b, y] = some (bit (Near a b y)) ∧
      (wgslOf "monitor_near" monitorNear).eval [a, b, y] = some (bit (Near a b y)) ∧
      (rustArrayOf "midpoint_monitored" midpointMonitored).eval [a, b] =
        some [mid a b, bit (Between a b (mid a b))] ∧
      (wgslArrayOf "midpoint_monitored" midpointMonitored).eval [a, b] =
        some [mid a b, bit (Between a b (mid a b))] ∧
      (rustArrayOf "midpoint_enforced" midpointEnforced).eval [a, b] =
        some (checkedWords (if Between a b (mid a b) then some (mid a b) else none)) ∧
      (wgslArrayOf "midpoint_enforced" midpointEnforced).eval [a, b] =
        some (checkedWords (if Between a b (mid a b) then some (mid a b) else none)) := by
  have h1 := (monitor?_spec monitorBetween_spec).choose_spec.2.2.2.2
  have h2 := (monitor?_spec monitorNear_spec).choose_spec.2.2.2.2
  have h3 := (monitored?_spec midpointMonitored_spec).choose_spec.2.2.2.2
  have h4 := (enforced?_spec midpointEnforced_spec).choose_spec.2.2.2.2.2
  rw [rust_eval _ _ h1, wgsl_eval _ _ h1, rust_eval _ _ h2, wgsl_eval _ _ h2,
    rustArray_eval _ _ h3, wgslArray_eval _ _ h3, rustArray_eval _ _ h4, wgslArray_eval _ _ h4,
    monitorBetween_eval, monitorNear_eval, midpointMonitored_eval, midpointEnforced_eval]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The unmonitored kernel passes the IR check, and its Rust and WGSL functions return its
value. -/
theorem midpoint_targets (a b : BitVec 32) :
    (rustOf "midpoint" midpoint).eval [a, b] = some (mid a b) ∧
      (wgslOf "midpoint" midpoint).eval [a, b] = some (mid a b) := by
  have h : midpoint.checked = true := by decide +kernel
  rw [rust_eval _ _ h, wgsl_eval _ _ h, midpoint_eval]
  exact ⟨rfl, rfl⟩

/-- No `+` or `*` of the WGSL functions is a const-expression. -/
theorem wgsl_noConstArith :
    (wgslOf "midpoint" midpoint).noConstArith = true ∧
      (wgslOf "monitor_between" monitorBetween).noConstArith = true ∧
      (wgslOf "monitor_near" monitorNear).noConstArith = true ∧
      (wgslArrayOf "midpoint_monitored" midpointMonitored).noConstArith = true ∧
      (wgslArrayOf "midpoint_enforced" midpointEnforced).noConstArith = true :=
  ⟨OverflowPolicy.wgsl_noConstArith _ _ (by decide +kernel),
    OverflowPolicy.wgsl_noConstArith _ _ (monitor?_spec monitorBetween_spec).choose_spec.2.2.2.2,
    OverflowPolicy.wgsl_noConstArith _ _ (monitor?_spec monitorNear_spec).choose_spec.2.2.2.2,
    wgslArray_noConstArith _ _ (monitored?_spec midpointMonitored_spec).choose_spec.2.2.2.2,
    wgslArray_noConstArith _ _ (enforced?_spec midpointEnforced_spec).choose_spec.2.2.2.2.2⟩

/-! ## Sampled successes are not a universal statement -/

/-- Sixteen inputs, none with a wrapping sum. -/
def samples : List (BitVec 32 × BitVec 32) := [
  (0, 0), (0, 1), (1, 2), (3, 5), (7, 100), (100, 7), (65535, 65536), (1000000, 2000000),
  (0x7FFFFFFF, 0), (0x7FFFFFFF, 0x7FFFFFFF), (0x80000000, 0x7FFFFFFF), (0xFFFFFFFF, 0),
  (0, 0xFFFFFFFF), (0x12345678, 0x23456789), (0xFFFFFFFE, 1), (0x40000000, 0x40000000)]

/-- **Every sampled call succeeds.** -/
theorem samples_all_success :
    ∀ s ∈ samples, observe sig between true [s.1, s.2, mid s.1 s.2] = .success := by
  intro s hs
  refine (observe_success_iff _ _ _ _).2 ⟨generated.1, rfl, rfl, ?_⟩
  rw [between_holds, (envOf_sig _ _ _).1, (envOf_sig _ _ _).2.1, (envOf_sig _ _ _).2.2,
    midpoint_between_iff]
  revert s
  decide

/-- **An input that was not sampled violates the contract.** -/
theorem unsampled_violation :
    ((0xFFFFFFFF, 3) : BitVec 32 × BitVec 32) ∉ samples ∧
      observe sig between true [0xFFFFFFFF, 3, mid 0xFFFFFFFF 3] = .violation := by
  refine ⟨by decide, (observe_violation_iff _ _ _ _).2 ⟨generated.1, rfl, rfl, ?_⟩⟩
  rw [between_holds, (envOf_sig _ _ _).1, (envOf_sig _ _ _).2.1, (envOf_sig _ _ _).2.2,
    midpoint_between_iff]
  decide

/-- **`between` is not sound for the kernel**, although every sampled call succeeds. -/
theorem between_not_sound :
    ¬ (specOf ["a", "b"] "y" between).Sound (fun xs => mid (xs.getD 0 0) (xs.getD 1 0)) := by
  intro h
  have := (sound_iff_all_success (params := ["a", "b"]) (out := "y") generated.1 _).1 h
    [0xFFFFFFFF, 3] rfl
  have this' : observe sig between true [0xFFFFFFFF, 3, mid 0xFFFFFFFF 3] = .success := this
  have hv := unsampled_violation.2
  rw [this'] at hv
  cases hv

/-! ## Monitoring and enforcement -/

/-- **Enforcement changes the result and monitoring does not**: on `(0xFFFFFFFF, 3)` the kernel
returns `1`, the monitored kernel returns `1` with the verdict `0`, and the enforced kernel
returns `0` with `0`. -/
theorem enforcement_changes_result :
    midpoint.eval [0xFFFFFFFF, 3] = some 1 ∧ midpointMonitored.eval [0xFFFFFFFF, 3] = some [1, 0] ∧
      midpointEnforced.eval [0xFFFFFFFF, 3] = some [0, 0] := by
  rw [midpoint_eval, midpointMonitored_eval, midpointEnforced_eval]
  decide

/-! ## Outside the fragment, and refused inside it -/

/-- **The binary32 tolerance gets no monitor**, and every call under it is `unsupported`. -/
theorem nearF32_unsupported :
    monitor? sig nearF32 = none ∧ monitored? ["a", "b"] "y" midExpr nearF32 = none ∧
      ∀ on args, observe sig nearF32 on args = .unsupported :=
  ⟨monitor?_none_of_unsupported rfl, monitored?_none_of_unsupported rfl,
    observe_unsupported rfl⟩

/-- **A contract of the fragment that the IR check rejects**: `0 ≤ y` holds of every word, its
expression compares `y < 0`, which is always false, and the IR check rejects such a comparison;
no monitor is returned. `z ≤ y` reads a name outside the signature, is not supported, and gets
no monitor either. -/
theorem trivial_refused :
    (Contract.atom (.le (.lit 0) ty)).supported sig = true ∧
      monitor? sig (.atom (.le (.lit 0) ty)) = none ∧
      (Contract.atom (.le (.var "z") ty)).supported sig = false ∧
      monitor? sig (.atom (.le (.var "z") ty)) = none := by
  decide +kernel

/-- **A success may be vacuous**: on `(0, 100, 50)` `near` holds because `|a - b| ≤ 32` fails,
and `|y - a| ≤ 16` fails too. -/
theorem near_vacuous_success :
    observe sig near true [0, 100, 50] = .success ∧
      ¬ (Contract.atom (.within ta tb 32)).Holds (envOf sig [0, 100, 50]) ∧
      ¬ (Contract.atom (.within ty ta 16)).Holds (envOf sig [0, 100, 50]) := by
  refine ⟨(observe_success_iff _ _ _ _).2 ⟨generated.2.1, rfl, rfl, ?_⟩, by decide, by decide⟩
  rw [near_holds]
  decide

/-! ## Negative controls -/

/-- `y ≤ max(a, b)`: `between` without the lower bound. -/
def betweenWeak : Contract := .or (.atom (.le ty tb)) (.atom (.le ty ta))

/-- `near` with the tolerance `17` in place of `16`. -/
def near17 : Contract := Contract.imp (.atom (.within ta tb 32)) (.atom (.within ty ta 17))

/-- **A monitor of a weaker bound passes a violating pair**: on `(0xFFFFFFFF, 3)` with the
output `1`, the monitor of `betweenWeak` reports `success` and that of `between` `violation`. -/
theorem weaker_bound_passes :
    observe sig betweenWeak true [0xFFFFFFFF, 3, 1] = .success ∧
      observe sig between true [0xFFFFFFFF, 3, 1] = .violation := by
  decide +kernel

/-- **A mutated tolerance passes a violating pair**: on `(100, 100)` with the output `117`, the
monitor with the tolerance `17` reports `success` and that of `near` `violation`. -/
theorem mutated_tolerance_passes :
    observe sig near17 true [100, 100, 117] = .success ∧
      observe sig near true [100, 100, 117] = .violation := by
  decide +kernel

/-- **Switched off, a call that satisfies the contract is `unchecked`, not `success`.** -/
theorem off_not_success :
    Between 1 3 2 ∧ observe sig between false [1, 3, 2] = .unchecked ∧
      observe sig between true [1, 3, 2] = .success := by
  decide +kernel

/-- The outcomes of a sequence of calls of the kernel under a policy. -/
def outcomes (p : Policy) (calls : List (BitVec 32 × BitVec 32)) : List Outcome :=
  calls.zipIdx.map fun (x, k) => observe sig between (p.checks k) [x.1, x.2, mid x.1 x.2]

/-- **Sampling misses a violation at a call that it does not check**: of four calls the second
violates `between`; under `every 4` only the first is checked, and no outcome is a violation;
under `always` the second outcome is. -/
theorem sampling_misses :
    outcomes (.every 4) [(1, 3), (0xFFFFFFFF, 3), (2, 4), (5, 9)] =
        [.success, .unchecked, .unchecked, .unchecked] ∧
      outcomes .always [(1, 3), (0xFFFFFFFF, 3), (2, 4), (5, 9)] =
        [.success, .violation, .success, .success] := by
  decide +kernel

/-! ## Records -/

def ctx : Context := ⟨"artifact-1", "toolchain", "target"⟩
def ctxOther : Context := ⟨"artifact-2", "toolchain", "target"⟩

/-- **A violation recorded for another artifact does not refute this one, and a bound violation
does**; successes are counted apart from calls that observed nothing. -/
theorem finding_examples :
    finding ctx "between"
        [⟨"between", ctx, 0, [1, 3, 2], .success⟩, ⟨"between", ctx, 1, [2, 4, 3], .unchecked⟩,
          ⟨"between", ctxOther, 2, [0xFFFFFFFF, 3, 1], .violation⟩] = .observed 1 1 ∧
      finding ctx "between"
        [⟨"between", ctx, 0, [1, 3, 2], .success⟩,
          ⟨"between", ctx, 2, [0xFFFFFFFF, 3, 1], .violation⟩] =
        .refuted ⟨"between", ctx, 2, [0xFFFFFFFF, 3, 1], .violation⟩ := by
  decide +kernel

/-- The functions, by name. -/
def scalarFns : List (String × Program) := [
  ("midpoint", midpoint),
  ("monitor_between", monitorBetween),
  ("monitor_near", monitorNear)]

def arrayFns : List (String × ArrayProgram) := [
  ("midpoint_monitored", midpointMonitored),
  ("midpoint_enforced", midpointEnforced)]

end RuntimeMonitor
