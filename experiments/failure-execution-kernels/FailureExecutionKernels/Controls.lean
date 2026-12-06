import FailureExecutionKernels.Kernels

/-!
# Falsification controls

Each control is a program that a correct analysis must reject, with a theorem that it is
rejected (`*_rejected`, by `decide`) and, where the program has an abnormal execution, an input
where the strict semantics reaches it (`*_abn`, by `rfl`). Where a target policy defines a value
for the event, the control also shows that value (`*_wgsl`, `*_release`, `*_zero`): a target
that does not trap does not make the program correct, and the phase-1 check rejects the
outcome it returns (`*_phase1`).

Three controls separate the properties:

* `spin` (`while 0 == 0 {}`) is accepted by the safety analysis and is `Safe`, and diverges:
  safety does not give termination; the bound analysis rejects it;
* `divNoGuard` stays within its fuel bound on every input and is not `Safe`: a bound does not
  give safety;
* `clampNoGuard` is accepted by both analyses (it has no partial operation) and is not
  certified: execution safety does not give the declared outcome.
-/

namespace FailureExecutionKernels.Controls

open Evidentc Evidentc.Outcomes FailureOutcomes FailureExecution FailureExecutionKernels.Kernels

/-- The outcome a policy returns at the bound, decoded; `abnormal` where it is not an outcome. -/
def outcomeWith {ε : Type} (pol : Policy) (p : Program) (dec : List U32 → ε) (err : ε)
    (inp : Input) : Outcome U32 ε :=
  match p.run pol p.bound inp with
  | .ok o => decodeOut dec o
  | _ => .err "abnormal" err

/-! ## Zero division: validation removed -/

def divNoGuard : Program := ⟨["a", "b"], [], [], .div (.var "a") (.var "b")⟩

theorem divNoGuard_rejected : divNoGuard.safeUnder pre2 = false := by decide

theorem divNoGuard_abn : divNoGuard.run Policy.strict 1 (enc2 (5, 0)) = .abn (.divZero 5) := by
  rfl

/-- WGSL defines `a / 0u` as `a`: a value, not the declared failure. -/
theorem divNoGuard_wgsl : divNoGuard.run (Policy.wgsl Oob.trap) 1 (enc2 (5, 0)) = .ok (.ok 5) := by
  rfl

theorem divNoGuard_phase1 :
    checkAt Examples.divReq Examples.divDecl
      (fun x => outcomeWith (Policy.wgsl Oob.trap) divNoGuard dec1 0 (enc2 x)) (5, 0) = false := by
  decide

theorem divNoGuard_not_safe : ¬ Safe divNoGuard (fun inp => Inv pre2 (divNoGuard.init inp)) :=
  fun h => h (enc2 (5, 0)) (host2 divNoGuard rfl _) 1 _ divNoGuard_abn

/-- Within its bound on every input, and still not safe. -/
theorem divNoGuard_bound : FuelBound divNoGuard (fun _ => True) divNoGuard.bound :=
  fuelBound_of_bounded (by decide) _

/-! ## Zero division: a refined input whose refinement does not hold -/

/-- The host precondition says that `b` is not zero (a refined, checked input). -/
def preRefined : List Fact := [.init "a", .init "b", .ne0 "b"]

theorem divRefined_accepts : divNoGuard.accepts preRefined = true := by decide

theorem divRefined_safe : Safe divNoGuard (fun inp => Inv preRefined (divNoGuard.init inp)) :=
  run_safe (by decide)

/-- At `b = 0` the precondition fails, and the run is abnormal: the precondition carries the
safety, so a host that does not establish it gets no guarantee. -/
theorem divRefined_violated : ¬ Inv preRefined (divNoGuard.init (enc2 (5, 0))) := by
  intro h
  obtain ⟨v, hv, hne⟩ := h (.ne0 "b") (by simp [preRefined])
  simp [divNoGuard, Program.init, enc2, look] at hv
  exact hne hv.symm

/-! ## Eager selection hides a division by zero -/

/-- `select(b == 0, 0, a / b)`, evaluated eagerly as WGSL's `select`. -/
def eagerProg : Program :=
  ⟨["a", "b"], [], [], .select .eq (.var "b") (.lit 0) (.lit 0) (.div (.var "a") (.var "b"))⟩

theorem eager_rejected : eagerProg.safeUnder pre2 = false := by decide

/-- The division is evaluated at `b = 0` although its value is not chosen. -/
theorem eager_abn : eagerProg.run Policy.strict 1 (enc2 (5, 0)) = .abn (.divZero 5) := by rfl

/-- Under WGSL the selected value is the intended one: the event is hidden, not absent. -/
theorem eager_wgsl : eagerProg.run (Policy.wgsl Oob.trap) 1 (enc2 (5, 0)) = .ok (.ok 0) := by rfl

/-- The lazy form evaluates only the chosen value. -/
theorem lazy_zero : lazyProg.run Policy.strict 1 (enc2 (5, 0)) = .ok (.ok 0) := by rfl

/-! ## Unsafe indexing -/

def getNoCheck : Program := ⟨["i"], ["xs"], [], .load "xs" (.var "i")⟩

theorem getNoCheck_rejected : getNoCheck.safeUnder preGet = false := by decide

theorem getNoCheck_abn :
    getNoCheck.run Policy.strict 1 ⟨[5], [[1, 2, 3, 4]]⟩ = .abn (.oobRead "xs" 5) := by rfl

/-- One of WGSL's outcomes out of bounds: the read returns `0`. -/
theorem getNoCheck_zero :
    getNoCheck.run (Policy.wgsl Oob.zeroSkip) 1 ⟨[5], [[1, 2, 3, 4]]⟩ = .ok (.ok 0) := by rfl

theorem getNoCheck_phase1 :
    checkAt getReq getDecl
      (fun x => outcomeWith (Policy.wgsl Oob.zeroSkip) getNoCheck dec1 0 (encGet x))
      ([1, 2, 3, 4], 5) = false := by
  decide

/-- The same value fails the check against phase 1's own declaration of the read
(`Examples.getDecl`, whose payload is the index and the length as `Nat`). -/
theorem getNoCheck_phase1Decl :
    checkAt Examples.getReq Examples.getDecl
      (fun x => outcomeWith (Policy.wgsl Oob.zeroSkip) getNoCheck (fun _ => (0, 0)) (0, 0)
        (encGet x))
      ([1, 2, 3, 4], 5) = false := by
  decide

def storeNoCheck : Program := ⟨["i"], ["xs"], [.store "xs" (.var "i") (.lit 7)], .lit 0⟩

theorem storeNoCheck_rejected : storeNoCheck.safeUnder preGet = false := by decide

theorem storeNoCheck_abn :
    storeNoCheck.run Policy.strict 2 ⟨[5], [[1, 2, 3, 4]]⟩ = .abn (.oobWrite "xs" 5) := by rfl

/-! ## Arithmetic overflow -/

def addNoGuard : Program := ⟨["a", "b"], [], [], .addC (.var "a") (.var "b")⟩

theorem addNoGuard_rejected : addNoGuard.safeUnder pre2 = false := by decide

theorem addNoGuard_abn :
    addNoGuard.run Policy.strict 1 (enc2 (0x80000000, 0x80000000)) =
      .abn (.overflow 0x80000000 0x80000000) := by rfl

/-- Rust without overflow checks wraps. -/
theorem addNoGuard_release :
    addNoGuard.run Policy.rustRelease 1 (enc2 (0x80000000, 0x80000000)) = .ok (.ok 0) := by rfl

/-! ## A read of a variable that one path leaves unassigned -/

def uninitProg : Program :=
  ⟨["a"], [], [.cond .eq (.var "a") (.lit 0) [.set "y" (.lit 1)] []], .var "y"⟩

theorem uninit_rejected : uninitProg.safeUnder [.init "a"] = false := by decide

theorem uninit_abn : uninitProg.run Policy.strict 3 ⟨[1], []⟩ = .abn (.uninit "y") := by rfl

/-- WGSL's zero value. -/
theorem uninit_wgsl : uninitProg.run (Policy.wgsl Oob.trap) 3 ⟨[1], []⟩ = .ok (.ok 0) := by rfl

/-! ## An unhandled error: a reachable `abort` -/

def abortProg : Program :=
  ⟨["a"], [], [.cond .eq (.var "a") (.lit 0) [.abort] []], .var "a"⟩

theorem abort_rejected : abortProg.safeUnder [.init "a"] = false := by decide

theorem abort_abn : abortProg.run Policy.strict 3 ⟨[0], []⟩ = .abn .abort := by rfl

/-! ## Exhausted fuel and nontermination -/

/-- Below the bound the interpreter can stop: the bound is needed. -/
theorem sum_fuel : sumProg.run Policy.strict 3 ⟨[], [[1, 2, 3, 4]]⟩ = .fuel := by rfl

def spin : Program := ⟨[], [], [.whileLoop .eq (.lit 0) (.lit 0) []], .lit 0⟩

theorem spin_safeUnder : spin.safeUnder [] = true := by decide

theorem spin_rejected : spin.accepts [] = false := by decide

theorem spin_safe : Safe spin (fun inp => Inv [] (spin.init inp)) := run_safe spin_safeUnder

theorem spin_exec : ∀ (n : Nat) (st : State), exec Policy.strict n st spin.body = .fuel
  | 0, _ => rfl
  | n + 1, st => by
    simp only [spin, exec, step, Ex.eval, Next.of, Ir.CmpOp.apply, beq_self_eq_true, if_true,
      List.nil_append]
    exact spin_exec n st

theorem spin_diverges (inp : Input) : Diverges spin inp := by
  intro n
  rw [run_eq, spin_exec]

theorem spin_not_terminates : ¬ Terminates spin (fun _ => True) :=
  not_terminates_of_diverges (inp := ⟨[], []⟩) trivial (spin_diverges _)

theorem spin_no_bound (B : Nat) : ¬ FuelBound spin (fun _ => True) B :=
  fun h => spin_not_terminates (terminates_of_fuelBound h)

/-- A loop that terminates, rejected by the bound analysis because it is a `whileLoop`: the bound
analysis is incomplete. -/
def halveWhile : Program :=
  ⟨["x"], [], [.set "n" (.var "x"),
    .whileLoop .lt (.lit 0) (.var "n") [.set "n" (.div (.var "n") (.lit 2))]], .var "n"⟩

theorem halveWhile_safeUnder : halveWhile.safeUnder preX = true := by decide

theorem halveWhile_rejected : halveWhile.accepts preX = false := by decide

theorem halveWhile_runs : halveWhile.run Policy.strict 20 ⟨[8], []⟩ = .ok (.ok 0) := by rfl

/-! ## Loops the analysis refuses -/

/-- The counter would reach `2^32`. -/
def wrapProg : Program := ⟨[], [], [.loop "i" (2 ^ 32 - 1) 2 []], .lit 0⟩

theorem wrap_rejected : wrapProg.safeUnder [] = false := by decide

/-- The body assigns the counter. -/
def counterAssigned : Program := ⟨[], [], [.loop "i" 0 2 [.set "i" (.lit 0)]], .lit 0⟩

theorem counterAssigned_rejected : counterAssigned.safeUnder [] = false := by decide

/-- Four iterations over an array that the precondition gives only three words. -/

theorem sumShort_rejected : sumProg.safeUnder [.arr "xs" 3] = false := by decide

theorem sumShort_abn :
    sumProg.run Policy.strict 11 ⟨[], [[1, 2, 3]]⟩ = .abn (.oobRead "xs" 3) := by rfl

/-! ## A safe execution of the wrong outcome -/

/-- Clamp without the invalid-bounds guard: no partial operation, so both analyses accept it. -/
def clampNoGuard : Program := ⟨["x", "lo", "hi"], [], [], clampValue⟩

theorem clampNoGuard_accepts : clampNoGuard.accepts pre3 = true := by decide

theorem clampNoGuard_phase1 :
    checkAt Examples.clampReq Examples.clampDecl
      (fun x => decodeOut dec2 (clampNoGuard.outcome (enc3 x))) (5, 7, 3) = false := by
  decide

theorem clampNoGuard_not_realizes :
    ¬ Realizes Examples.clampReq Examples.clampDecl clampNoGuard pre3 enc3 dec2 := by
  intro h
  have := checkAt_of_satisfies h.certified.1 (5, 7, 3)
  rw [clampNoGuard_phase1] at this
  cases this

end FailureExecutionKernels.Controls
