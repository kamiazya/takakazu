import Evidentc.Ir.Prune

/-!
# Removing dead variables, then lowering (candidate)

**Candidate, research only, no guarantee.** Not imported by `Evidentc.lean` nor by any entry
module; no generator or pipeline uses it. See `Evidentc/Ir/Prune/RESEARCH.md`.

The removal of dead variables (`Evidentc.Ir.Prune`) as a checked pass (`Transform.Checked`) that
refuses a program failing the scope check, composed with the existing checked lowerings to
Rust and WGSL:

* `pruneChecked` (`Ir.Program`) and `arrayPruneChecked` (`Ir.ArrayProgram`): exact, from
  `Ir.Program.prune_eval` and `Ir.ArrayProgram.prune_eval`;
* `prunedRust`, `prunedWgsl`: `pruneChecked` then `(rustLower name).toChecked` or
  `(wgslLower name).toChecked` (`Evidentc.Transform.Program`), by `Checked.comp`; exact by
  `Checked.Exact.comp`; `prunedRust_eval`, `prunedWgsl_eval` are `Checked.Exact.eval_eq`;
* `arrayPrunedRust`, `arrayPrunedWgsl`: the same with `Ir.ArrayProgram.toRust?` and
  `Ir.ArrayProgram.toWgsl?` as checked passes (`arrayRust`, `arrayWgsl`, from
  `Ir.ArrayProgram.toRust?_eval` and `Ir.ArrayProgram.toWgsl?_eval`).

Each of the four chains accepts exactly the programs that pass the scope check and whose pruned
form is checked (`prunedRust_ok_iff`, `prunedWgsl_ok_iff`, `arrayPrunedRust_ok_iff`,
`arrayPrunedWgsl_ok_iff`); what it accepts returns, on every list of arguments, what the original
program returns.

`irArray` is the same language as `Evidentc.Transform.irArray` (`Evidentc/Transform/Repr.lean`),
declared again here (as `Evidentc.Transform.Prune.irArray`) so that this candidate does not
import that module and its dependencies (the `u64` native lowering and the assumed calls).

## Witnesses (all by `decide`, evaluated by the kernel)

* `lowLane`: the `u64` prefix XOR of `experiments/prefix-xor` (`program64`, copied here, since
  this library does not depend on experiments) with only its lower mask word kept as a result:
  a specialization that observes one lane. It is not checked (the declarations of the upper
  lane are unread). The pass removes the seven declarations of the upper lane
  (`lowLane_dead`, `lowLane_prune`), the pruned program is checked, and the Rust and WGSL
  chains accept it (`lowLane_rust_ok`, `lowLane_wgsl_ok`); `lowLane_eval` relates it to the
  original program with three results.
* `faint`: a checked program with a variable whose only reads are its own updates in a loop.
  The pass removes it (`faint_prune`), and the pruned program is checked.
## Negative controls (each proven; (a) to (d) as pre-registered, (e) and (f) found afterwards)

* (a) `readDecl`: removing a declaration that is read loses the value (`readDecl_refuted`), and
  `shadowDecl`: removing a declaration that shadows a parameter changes the value
  (`shadowDecl_refuted`); `pruneOk` rejects both sets. `declOnly_refuted`: removing the
  declaration of a variable but not its assignments loses the value.
* (b) `unscoped_refined`: a program with no value (it reads an unbound name in a dead
  declaration) whose pruned form has one. Without the scope check the pass refines and is not
  exact.
* (c) `trapping`: a dead declaration `a / 0`. The IR gives it a value (`0`), so the removal is
  exact in the IR (`trapping_eval`); the original program is not checked (the divisor is not
  provably non-zero) and the pruned one is (`trapping_checked`). In Rust, `u32` division by zero
  panics in every build profile (only overflow checks depend on the profile); the IR does not
  model that failure, so these theorems say nothing about it.
* (d) `program64`, checked, has nothing dead and is unchanged (`program64_prune`).
* (e) **Negative result.** The chain accepts and lowers `trapping`, whose original the ordinary
  checked lowering refuses (`trapping_rust_ok`, `trapping_wgsl_ok`, `trapping_toRust_refused`):
  the pass removes work that would fail in Rust without any evidence that it cannot fail, only
  because the IR gives it a value. This does not meet the requirement to refuse removing
  possibly failing work without justification.
* (f) `partialProgram`: a checked program whose pruned form is not checked
  (`partial_not_checked`): removing `y` leaves the initial value of `x` unread. The chains refuse
  it (`partial_rust_refused`).

## Third round: `pruneSafe`

`pruneSafeChecked`, `arrayPruneSafeChecked` and the chains `safeRust`, `safeWgsl`,
`arraySafeRust`, `arraySafeWgsl`, built as above on `Ir.Program.pruneSafe`, with
`safeRust_eval` and the acceptance theorems (`safeRust_ok_iff` and the three others). They refuse
`trapping` (`trapping_safe_kept`, `trapping_safe_refused`), remove 7 of the 13 statements of
`lowLane` (`lowLane_safe`, `lowLane_safe_rust_ok`, `lowLane_safe_rust_eval`) and act as `prune`
on `faint` (`faint_safe`). (g) Known incompleteness: `oddDivisor`, a dead `a / (b | 1)` whose
divisor is never zero (`oddDivisor_nonZero`), is kept, while `prune` removes it
(`oddDivisor_kept`).

## Fourth round

`counterRead_removed_isSome`: a removed `y = k` inside a loop has a value where the execution
starts it (`counterRead_runs`). (h) Negative result: the chains on `pruneSafe` accept
`emptyLoop`, a loop of count `2^32` around a dead declaration (`emptyLoop_gap`,
`emptyLoop_safe_accepted`). The chains `safeRust'`, `safeWgsl'`, `arraySafeRust'`,
`arraySafeWgsl'` on `Ir.Program.pruneSafe'` refuse every program with a rejected count
(`safe'_refuses_counts`, `arraySafe'_refuses_counts`), so `emptyLoop` (`emptyLoop_kept`,
`emptyLoop_refused`); they remove 7 of 13 statements of `lowLane` (`lowLane_safe'` and the
`lowLane_safe'_*` theorems) and keep `trapping` (`trapping_safe'_kept`). (i) Negative result:
they accept `counterParam`, `counterKeyword` and `counterTwice`, whose originals fail name rules
of `Program.checked` that the removed loops escape (`nameEscapes`, `nameEscapes_accepted`).

## Fifth round

`checkedPrune` refuses an original that is not checked, removes dead variables with `prune`, and
keeps the original when the pruned form is not checked. The chains `firstRust`, `firstWgsl`
accept exactly the checked originals (`first_ok_iff`), so they refuse the five programs of (e),
(h), (i) (`first_refuses`); they give what the earlier chains give where those accept a checked
original (`first_eq_safe`), lower `partialProgram` unchanged (`partial_first`) and prune `faint`
(`faint_first`).

## Sixth round

`narrowPrune keep` refuses a wide `ArrayProgram` that is not checked, keeps the results at the
positions `keep` (`narrow`), and removes dead variables with `prune`; the chains `narrowRust`,
`narrowWgsl` compose it with `arrayRust`, `arrayWgsl`. They accept exactly the checked wide
programs whose narrowed, pruned form is checked (`narrow_ok_iff`), and what they emit returns
the narrowed observation `narrowWords keep` of the wide original's value (`narrowRust_eval`,
`narrowWgsl_eval`; through `narrow_eval`). On `program64` with `keep = [1]` they give what the
first-round chains give on `lowLane` (`program64_narrow`, `program64_narrowed`). Every wide form
of the five escapes is refused (`escapes_wide_unchecked`, `escapes_wide_refused`), also when the
failing work is read only by a dropped result (`narrow_attempts`); `narrow_runs_isSome` gives the
removed expressions a value in the IR, Rust and WGSL where the execution starts them.
-/

namespace Evidentc.Transform.Prune

open Evidentc

/-! ## The passes -/

def scopeMessage : String :=
  "a statement or a result reads a name that is not in scope, or a statement assigns a name " ++
  "that is not a mutable variable in scope"

/-- Removing dead variables, on programs that pass the scope check. -/
def pruneChecked : Checked irU32 irU32 where
  run p := if p.Scoped then .ok p.prune else .error scopeMessage
  inRel y x := y = x
  outRel a b := a = b
  sound p q hq y x hyx := by
    subst hyx
    by_cases hs : p.Scoped
    · simp only [hs, ↓reduceIte, Except.ok.injEq] at hq
      subst hq
      exact (Ir.Program.prune_eval hs y).symm
    · simp [hs] at hq

theorem pruneChecked_exact : pruneChecked.Exact := ⟨fun _ => rfl, fun _ _ h => h⟩

/-- The array programs of the shared IR. -/
abbrev irArray : Lang (List (BitVec 32)) (Option (List (BitVec 32))) :=
  ⟨Ir.ArrayProgram, Ir.ArrayProgram.eval⟩

/-- The array functions of the Rust AST. -/
abbrev rustArray : Lang (List (BitVec 32)) (Option (List (BitVec 32))) :=
  ⟨Rust.ArrayFnDef, Rust.ArrayFnDef.eval⟩

/-- The array functions of the WGSL AST. -/
abbrev wgslArray : Lang (List (BitVec 32)) (Option (List (BitVec 32))) :=
  ⟨Wgsl.ArrayFnDef, Wgsl.ArrayFnDef.eval⟩

def arrayPruneChecked : Checked irArray irArray where
  run p := if p.Scoped then .ok p.prune else .error scopeMessage
  inRel y x := y = x
  outRel a b := a = b
  sound p q hq y x hyx := by
    subst hyx
    by_cases hs : p.Scoped
    · simp only [hs, ↓reduceIte, Except.ok.injEq] at hq
      subst hq
      exact (Ir.ArrayProgram.prune_eval hs y).symm
    · simp [hs] at hq

theorem arrayPruneChecked_exact : arrayPruneChecked.Exact := ⟨fun _ => rfl, fun _ _ h => h⟩

/-- `Ir.ArrayProgram.toRust?` as a checked pass. -/
def arrayRust (name : String) : Checked irArray rustArray where
  run p := p.toRust? name
  inRel y x := y = x
  outRel a b := a = b
  sound p f hf y x hyx := by
    subst hyx
    exact (Ir.ArrayProgram.toRust?_eval name p f hf y).symm

/-- `Ir.ArrayProgram.toWgsl?` as a checked pass. -/
def arrayWgsl (name : String) : Checked irArray wgslArray where
  run p := p.toWgsl? name
  inRel y x := y = x
  outRel a b := a = b
  sound p f hf y x hyx := by
    subst hyx
    exact (Ir.ArrayProgram.toWgsl?_eval name p f hf y).symm

/-! ## The chains -/

def prunedRust (name : String) : Checked irU32 rustU32 :=
  pruneChecked.comp ((rustLower name).toChecked Ir.Program.uncheckedMessage)

def prunedWgsl (name : String) : Checked irU32 wgslU32 :=
  pruneChecked.comp ((wgslLower name).toChecked Ir.Program.uncheckedMessage)

def arrayPrunedRust (name : String) : Checked irArray rustArray :=
  arrayPruneChecked.comp (arrayRust name)

def arrayPrunedWgsl (name : String) : Checked irArray wgslArray :=
  arrayPruneChecked.comp (arrayWgsl name)

theorem prunedRust_exact (name : String) : (prunedRust name).Exact :=
  pruneChecked_exact.comp ((rustLower_exact name).toChecked _)

theorem prunedWgsl_exact (name : String) : (prunedWgsl name).Exact :=
  pruneChecked_exact.comp ((wgslLower_exact name).toChecked _)

theorem arrayPrunedRust_exact (name : String) : (arrayPrunedRust name).Exact :=
  arrayPruneChecked_exact.comp ⟨fun _ => rfl, fun _ _ h => h⟩

theorem arrayPrunedWgsl_exact (name : String) : (arrayPrunedWgsl name).Exact :=
  arrayPruneChecked_exact.comp ⟨fun _ => rfl, fun _ _ h => h⟩

/-- Remove dead variables, then lower to Rust: what the chain accepts returns what the original
program returns, on every list of arguments. -/
theorem prunedRust_eval (name : String) (p : Ir.Program) (f : Rust.U32FnDef)
    (hf : (prunedRust name).run p = .ok f) (args : List (BitVec 32)) : f.eval args = p.eval args :=
  (prunedRust_exact name).eval_eq (S := irU32) (T := rustU32) hf args

theorem prunedWgsl_eval (name : String) (p : Ir.Program) (f : Wgsl.U32FnDef)
    (hf : (prunedWgsl name).run p = .ok f) (args : List (BitVec 32)) : f.eval args = p.eval args :=
  (prunedWgsl_exact name).eval_eq (S := irU32) (T := wgslU32) hf args

theorem arrayPrunedRust_eval (name : String) (p : Ir.ArrayProgram) (f : Rust.ArrayFnDef)
    (hf : (arrayPrunedRust name).run p = .ok f) (args : List (BitVec 32)) :
    f.eval args = p.eval args :=
  (arrayPrunedRust_exact name).eval_eq (S := irArray) (T := rustArray) hf args

theorem arrayPrunedWgsl_eval (name : String) (p : Ir.ArrayProgram) (f : Wgsl.ArrayFnDef)
    (hf : (arrayPrunedWgsl name).run p = .ok f) (args : List (BitVec 32)) :
    f.eval args = p.eval args :=
  (arrayPrunedWgsl_exact name).eval_eq (S := irArray) (T := wgslArray) hf args

theorem prunedRust_ok_iff (name : String) (p : Ir.Program) :
    (∃ f, (prunedRust name).run p = .ok f) ↔ p.Scoped ∧ p.prune.checked = true := by
  simp only [prunedRust, Checked.comp, pruneChecked, Pass.toChecked, rustLower, Pass.exact]
  by_cases hs : p.Scoped <;> by_cases hc : p.prune.checked = true <;> simp [hs, hc, Except.bind, Checked32]

theorem prunedWgsl_ok_iff (name : String) (p : Ir.Program) :
    (∃ f, (prunedWgsl name).run p = .ok f) ↔ p.Scoped ∧ p.prune.checked = true := by
  simp only [prunedWgsl, Checked.comp, pruneChecked, Pass.toChecked, wgslLower, Pass.exact]
  by_cases hs : p.Scoped <;> by_cases hc : p.prune.checked = true <;> simp [hs, hc, Except.bind, Checked32]

theorem arrayPrunedRust_ok_iff (name : String) (p : Ir.ArrayProgram) :
    (∃ f, (arrayPrunedRust name).run p = .ok f) ↔ p.Scoped ∧ p.prune.checked = true := by
  simp only [arrayPrunedRust, Checked.comp, arrayPruneChecked, arrayRust]
  by_cases hs : p.Scoped
  · simp only [hs, ↓reduceIte, true_and]
    exact Ir.ArrayProgram.toRust?_ok_iff name p.prune
  · simp [hs, Except.bind]

theorem arrayPrunedWgsl_ok_iff (name : String) (p : Ir.ArrayProgram) :
    (∃ f, (arrayPrunedWgsl name).run p = .ok f) ↔ p.Scoped ∧ p.prune.checked = true := by
  simp only [arrayPrunedWgsl, Checked.comp, arrayPruneChecked, arrayWgsl]
  by_cases hs : p.Scoped
  · simp only [hs, ↓reduceIte, true_and]
    exact Ir.ArrayProgram.toWgsl?_ok_iff name p.prune
  · simp [hs, Except.bind]

/-! ## Witnesses -/

open Ir

/-- The statements of `experiments/prefix-xor` (`PrefixXor.scanStmts`), copied: the mask `m` of
the word `q` from the state word `s`. -/
def scanStmts (pre q s m : String) : List Stmt :=
  let v (k : String) : String := pre ++ k
  [.decl (v "1") (.xor (.var q) (.shl (.var q) 1)),
   .decl (v "2") (.xor (.var (v "1")) (.shl (.var (v "1")) 2)),
   .decl (v "3") (.xor (.var (v "2")) (.shl (.var (v "2")) 4)),
   .decl (v "4") (.xor (.var (v "3")) (.shl (.var (v "3")) 8)),
   .decl (v "5") (.xor (.var (v "4")) (.shl (.var (v "4")) 16)),
   .decl m (.select .eq (.var s) (.lit 0) (.var (v "5")) (.not (.var (v "5"))))]

/-- `PrefixXor.program64` of `experiments/prefix-xor`, copied: the prefix XOR of a `u64` mask,
returning the upper and lower mask words and the outgoing state. -/
def program64 : ArrayProgram where
  params := ["q_hi", "q_lo", "s"]
  body := scanStmts "l" "q_lo" "s" "m_lo" ++ [.decl "c" (.shr (.var "m_lo") 31)] ++
    scanStmts "h" "q_hi" "c" "m_hi"
  results := [.var "m_hi", .var "m_lo", .shr (.var "m_hi") 31]

/-- `program64`, observing only the lower mask word. -/
def lowLane : ArrayProgram := { program64 with results := [.var "m_lo"] }

theorem program64_checked : program64.checked = true := by decide

/-- (d) A checked program with nothing dead is unchanged. -/
theorem program64_prune : program64.dead = [] ∧ program64.prune = program64 := by decide

theorem lowLane_not_checked : lowLane.checked = false := by decide

theorem lowLane_dead : lowLane.dead = ["c", "h1", "h2", "h3", "h4", "h5", "m_hi"] := by decide

theorem lowLane_prune :
    lowLane.prune = { lowLane with body := scanStmts "l" "q_lo" "s" "m_lo" } := by decide

theorem lowLane_size : stmtsSize lowLane.body = 13 ∧ stmtsSize lowLane.prune.body = 6 := by
  decide

theorem lowLane_pruned_checked : lowLane.prune.checked = true := by decide

theorem lowLane_scoped : lowLane.Scoped := by decide

theorem lowLane_rust_ok (name : String) : ∃ f, (arrayPrunedRust name).run lowLane = .ok f :=
  (arrayPrunedRust_ok_iff name lowLane).2 ⟨lowLane_scoped, lowLane_pruned_checked⟩

theorem lowLane_wgsl_ok (name : String) : ∃ f, (arrayPrunedWgsl name).run lowLane = .ok f :=
  (arrayPrunedWgsl_ok_iff name lowLane).2 ⟨lowLane_scoped, lowLane_pruned_checked⟩

/-- The lane that `lowLane` observes is the second word of `program64`, on every input. -/
theorem lowLane_eval (args : List (BitVec 32)) :
    lowLane.eval args = (program64.eval args).map (fun ws => [ws[1]!]) := by
  have hpar : lowLane.params = program64.params := rfl
  have hbody : lowLane.body = program64.body := rfl
  by_cases hp : program64.params.Nodup ∧ args.length = program64.params.length
  · -- `program64` passes the scope check, so it has a value: no result is `none`.
    obtain ⟨ws, hws⟩ :=
      ArrayProgram.eval_isSome_of_scoped (ArrayProgram.scoped_of_checked program64_checked) hp
    revert hws
    unfold ArrayProgram.eval
    rw [hpar, hbody]
    simp only [hp, and_self, ↓reduceIte]
    cases execStmts (paramEnv program64.params args) program64.body with
    | none => intro h; simp at h
    | some F =>
      simp only [lowLane, program64, Option.bind_eq_bind, Option.bind_some, List.mapM_cons,
        List.mapM_nil]
      cases Expr.eval F (.var "m_hi") <;> cases Expr.eval F (.var "m_lo") <;>
        cases Expr.eval F (.shr (.var "m_hi") 31) <;> intro h <;> first | rfl | simp at h
  · unfold ArrayProgram.eval
    rw [hpar]
    simp only [hp, ↓reduceIte]
    rfl

/-- The Rust function that the chain emits for `lowLane` returns the second word of
`program64`, on every input. -/
theorem lowLane_rust_eval (name : String) (f : Rust.ArrayFnDef)
    (hf : (arrayPrunedRust name).run lowLane = .ok f) (args : List (BitVec 32)) :
    f.eval args = (program64.eval args).map (fun ws => [ws[1]!]) := by
  rw [arrayPrunedRust_eval name lowLane f hf args, lowLane_eval]

theorem lowLane_wgsl_eval (name : String) (f : Wgsl.ArrayFnDef)
    (hf : (arrayPrunedWgsl name).run lowLane = .ok f) (args : List (BitVec 32)) :
    f.eval args = (program64.eval args).map (fun ws => [ws[1]!]) := by
  rw [arrayPrunedWgsl_eval name lowLane f hf args, lowLane_eval]

/-- A checked program with a variable `y` whose only reads are its own updates. -/
def faint : Program where
  params := ["a"]
  body := [.decl "s" (.var "a"), .decl "y" (.var "a"),
    .loop "k" 4 [.assign "s" (.add (.var "s") (.var "k")), .assign "y" (.xor (.var "y") (.var "s"))]]
  result := .var "s"

theorem faint_checked : faint.checked = true := by decide

theorem faint_prune : faint.dead = ["y"] ∧
    faint.prune.body = [.decl "s" (.var "a"), .loop "k" 4 [.assign "s" (.add (.var "s") (.var "k"))]] := by
  decide

theorem faint_pruned_checked : faint.prune.checked = true := by decide

theorem faint_rust_ok (name : String) : ∃ f, (prunedRust name).run faint = .ok f :=
  (prunedRust_ok_iff name faint).2 ⟨Program.scoped_of_checked faint_checked, faint_pruned_checked⟩

/-! ## Negative controls -/

/-- (a) A declaration that the result reads. -/
def readDecl : Program where
  params := ["a"]
  body := [.decl "x" (.xor (.var "a") (.lit 1))]
  result := .var "x"

theorem readDecl_refuted :
    readDecl.pruneOk ["x"] = false ∧ readDecl.eval [5] = some 4 ∧
      (readDecl.pruneWith ["x"]).eval [5] = none ∧ readDecl.dead = [] := by decide

/-- (a) A declaration that shadows a parameter (not checked, but scoped). -/
def shadowDecl : Program where
  params := ["x"]
  body := [.decl "x" (.lit 7)]
  result := .var "x"

theorem shadowDecl_refuted :
    shadowDecl.pruneOk ["x"] = false ∧ shadowDecl.eval [3] = some 7 ∧
      (shadowDecl.pruneWith ["x"]).eval [3] = some 3 := by decide

/-- (a) Removing the declaration of `y` in `faint`, but not its assignments, loses the value. -/
theorem declOnly_refuted :
    faint.eval [1] = some 7 ∧ { faint with body := faint.body.erase (.decl "y" (.var "a")) }.eval [1] = none := by
  decide

/-- (b) A dead declaration that reads an unbound name. -/
def unscopedProgram : Program where
  params := ["a"]
  body := [.decl "y" (.var "ghost")]
  result := .var "a"

theorem unscoped_refined :
    ¬ unscopedProgram.Scoped ∧ unscopedProgram.eval [1] = none ∧ unscopedProgram.dead = ["y"] ∧
      unscopedProgram.prune.eval [1] = some 1 := by decide

theorem unscoped_refused : pruneChecked.run unscopedProgram = .error scopeMessage := by
  simp only [pruneChecked, unscoped_refined.1, ↓reduceIte]

/-- (c) A dead division by zero. -/
def trapping : Program where
  params := ["a"]
  body := [.decl "y" (.div (.var "a") (.lit 0))]
  result := .var "a"

theorem trapping_checked :
    trapping.checked = false ∧ trapping.dead = ["y"] ∧ trapping.prune.checked = true := by decide

/-- The IR gives `a / 0` a value, so the removal is exact. -/
theorem trapping_eval (args : List (BitVec 32)) : trapping.prune.eval args = trapping.eval args :=
  Program.prune_eval (by decide) args

/-- (e) Negative result: the Rust chain accepts `trapping`, whose dead `a / 0` would panic in
Rust, while the ordinary checked lowering refuses the original. -/
theorem trapping_rust_ok (name : String) : ∃ f, (prunedRust name).run trapping = .ok f :=
  (prunedRust_ok_iff name trapping).2 ⟨by decide, trapping_checked.2.2⟩

theorem trapping_wgsl_ok (name : String) : ∃ f, (prunedWgsl name).run trapping = .ok f :=
  (prunedWgsl_ok_iff name trapping).2 ⟨by decide, trapping_checked.2.2⟩

theorem trapping_toRust_refused (name : String) : ¬ ∃ f, trapping.toRust? name = .ok f :=
  fun h => by
    have := (Program.toRust?_ok_iff name trapping).1 h
    rw [trapping_checked.1] at this
    cases this

/-- (f) A checked program whose pruned form is not checked: without `y`, the initial value of `x`
is overwritten before it is read. -/
def partialProgram : Program where
  params := ["a"]
  body := [.decl "x" (.var "a"), .decl "y" (.var "x"),
    .loop "k" 2 [.assign "y" (.xor (.var "y") (.var "k"))],
    .assign "x" (.xor (.var "a") (.lit 7))]
  result := .var "x"

theorem partial_not_checked :
    partialProgram.checked = true ∧ partialProgram.dead = ["y"] ∧
      partialProgram.prune.checked = false := by decide

theorem partial_rust_refused (name : String) : ¬ ∃ f, (prunedRust name).run partialProgram = .ok f :=
  fun h => by
    have := ((prunedRust_ok_iff name partialProgram).1 h).2
    rw [partial_not_checked.2.2] at this
    cases this


/-! ## Third round: the chains on `pruneSafe` -/

/-- Removing dead variables whose every removed expression is checked, on programs that pass the
scope check. -/
def pruneSafeChecked : Checked irU32 irU32 where
  run p := if p.Scoped then .ok p.pruneSafe else .error scopeMessage
  inRel y x := y = x
  outRel a b := a = b
  sound p q hq y x hyx := by
    subst hyx
    by_cases hs : p.Scoped
    · simp only [hs, ↓reduceIte, Except.ok.injEq] at hq
      subst hq
      exact (Ir.Program.pruneSafe_eval hs y).symm
    · simp [hs] at hq

theorem pruneSafeChecked_exact : pruneSafeChecked.Exact := ⟨fun _ => rfl, fun _ _ h => h⟩

def arrayPruneSafeChecked : Checked irArray irArray where
  run p := if p.Scoped then .ok p.pruneSafe else .error scopeMessage
  inRel y x := y = x
  outRel a b := a = b
  sound p q hq y x hyx := by
    subst hyx
    by_cases hs : p.Scoped
    · simp only [hs, ↓reduceIte, Except.ok.injEq] at hq
      subst hq
      exact (Ir.ArrayProgram.pruneSafe_eval hs y).symm
    · simp [hs] at hq

theorem arrayPruneSafeChecked_exact : arrayPruneSafeChecked.Exact :=
  ⟨fun _ => rfl, fun _ _ h => h⟩

def safeRust (name : String) : Checked irU32 rustU32 :=
  pruneSafeChecked.comp ((rustLower name).toChecked Ir.Program.uncheckedMessage)

def safeWgsl (name : String) : Checked irU32 wgslU32 :=
  pruneSafeChecked.comp ((wgslLower name).toChecked Ir.Program.uncheckedMessage)

def arraySafeRust (name : String) : Checked irArray rustArray :=
  arrayPruneSafeChecked.comp (arrayRust name)

def arraySafeWgsl (name : String) : Checked irArray wgslArray :=
  arrayPruneSafeChecked.comp (arrayWgsl name)

theorem safeRust_exact (name : String) : (safeRust name).Exact :=
  pruneSafeChecked_exact.comp ((rustLower_exact name).toChecked _)

theorem safeWgsl_exact (name : String) : (safeWgsl name).Exact :=
  pruneSafeChecked_exact.comp ((wgslLower_exact name).toChecked _)

theorem arraySafeRust_exact (name : String) : (arraySafeRust name).Exact :=
  arrayPruneSafeChecked_exact.comp ⟨fun _ => rfl, fun _ _ h => h⟩

theorem arraySafeWgsl_exact (name : String) : (arraySafeWgsl name).Exact :=
  arrayPruneSafeChecked_exact.comp ⟨fun _ => rfl, fun _ _ h => h⟩

theorem safeRust_eval (name : String) (p : Ir.Program) (f : Rust.U32FnDef)
    (hf : (safeRust name).run p = .ok f) (args : List (BitVec 32)) : f.eval args = p.eval args :=
  (safeRust_exact name).eval_eq (S := irU32) (T := rustU32) hf args

theorem safeWgsl_eval (name : String) (p : Ir.Program) (f : Wgsl.U32FnDef)
    (hf : (safeWgsl name).run p = .ok f) (args : List (BitVec 32)) : f.eval args = p.eval args :=
  (safeWgsl_exact name).eval_eq (S := irU32) (T := wgslU32) hf args

theorem arraySafeRust_eval (name : String) (p : Ir.ArrayProgram) (f : Rust.ArrayFnDef)
    (hf : (arraySafeRust name).run p = .ok f) (args : List (BitVec 32)) :
    f.eval args = p.eval args :=
  (arraySafeRust_exact name).eval_eq (S := irArray) (T := rustArray) hf args

theorem arraySafeWgsl_eval (name : String) (p : Ir.ArrayProgram) (f : Wgsl.ArrayFnDef)
    (hf : (arraySafeWgsl name).run p = .ok f) (args : List (BitVec 32)) :
    f.eval args = p.eval args :=
  (arraySafeWgsl_exact name).eval_eq (S := irArray) (T := wgslArray) hf args

theorem safeRust_ok_iff (name : String) (p : Ir.Program) :
    (∃ f, (safeRust name).run p = .ok f) ↔ p.Scoped ∧ p.pruneSafe.checked = true := by
  simp only [safeRust, Checked.comp, pruneSafeChecked, Pass.toChecked, rustLower, Pass.exact]
  by_cases hs : p.Scoped <;> by_cases hc : p.pruneSafe.checked = true <;>
    simp [hs, hc, Except.bind, Checked32]

theorem safeWgsl_ok_iff (name : String) (p : Ir.Program) :
    (∃ f, (safeWgsl name).run p = .ok f) ↔ p.Scoped ∧ p.pruneSafe.checked = true := by
  simp only [safeWgsl, Checked.comp, pruneSafeChecked, Pass.toChecked, wgslLower, Pass.exact]
  by_cases hs : p.Scoped <;> by_cases hc : p.pruneSafe.checked = true <;>
    simp [hs, hc, Except.bind, Checked32]

theorem arraySafeRust_ok_iff (name : String) (p : Ir.ArrayProgram) :
    (∃ f, (arraySafeRust name).run p = .ok f) ↔ p.Scoped ∧ p.pruneSafe.checked = true := by
  simp only [arraySafeRust, Checked.comp, arrayPruneSafeChecked, arrayRust]
  by_cases hs : p.Scoped
  · simp only [hs, ↓reduceIte, true_and]
    exact Ir.ArrayProgram.toRust?_ok_iff name p.pruneSafe
  · simp [hs, Except.bind]

theorem arraySafeWgsl_ok_iff (name : String) (p : Ir.ArrayProgram) :
    (∃ f, (arraySafeWgsl name).run p = .ok f) ↔ p.Scoped ∧ p.pruneSafe.checked = true := by
  simp only [arraySafeWgsl, Checked.comp, arrayPruneSafeChecked, arrayWgsl]
  by_cases hs : p.Scoped
  · simp only [hs, ↓reduceIte, true_and]
    exact Ir.ArrayProgram.toWgsl?_ok_iff name p.pruneSafe
  · simp [hs, Except.bind]

/-! ## Third round: witnesses and controls -/

/-- (i) `pruneSafe` keeps the dead `a / 0` of `trapping`. -/
theorem trapping_safe_kept : trapping.deadSafe = [] ∧ trapping.pruneSafe = trapping := by decide

/-- (i) The chains on `pruneSafe` refuse `trapping`, as the ordinary checked lowering does. -/
theorem trapping_safe_refused (name : String) :
    (¬ ∃ f, (safeRust name).run trapping = .ok f) ∧ ¬ ∃ f, (safeWgsl name).run trapping = .ok f := by
  have hc : trapping.pruneSafe.checked = false := by rw [trapping_safe_kept.2]; exact trapping_checked.1
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := ((safeRust_ok_iff name trapping).1 h).2
    rw [hc] at this
    cases this
  · have := ((safeWgsl_ok_iff name trapping).1 h).2
    rw [hc] at this
    cases this

/-- (v) On `lowLane`, whose statements are all checked, `pruneSafe` removes what `prune`
removes: 7 of 13 statements. -/
theorem lowLane_safe :
    stmtsChecked lowLane.body = true ∧ lowLane.pruneSafe = lowLane.prune ∧
      stmtsSize lowLane.pruneSafe.body = 6 := by
  have hc : stmtsChecked lowLane.body = true := by decide
  have he := (ArrayProgram.pruneSafe_of_checked hc).2
  exact ⟨hc, he, by rw [he]; exact lowLane_size.2⟩

theorem lowLane_safe_rust_ok (name : String) : ∃ f, (arraySafeRust name).run lowLane = .ok f :=
  (arraySafeRust_ok_iff name lowLane).2
    ⟨lowLane_scoped, by rw [lowLane_safe.2.1]; exact lowLane_pruned_checked⟩

theorem lowLane_safe_wgsl_ok (name : String) : ∃ f, (arraySafeWgsl name).run lowLane = .ok f :=
  (arraySafeWgsl_ok_iff name lowLane).2
    ⟨lowLane_scoped, by rw [lowLane_safe.2.1]; exact lowLane_pruned_checked⟩

theorem lowLane_safe_rust_eval (name : String) (f : Rust.ArrayFnDef)
    (hf : (arraySafeRust name).run lowLane = .ok f) (args : List (BitVec 32)) :
    f.eval args = (program64.eval args).map (fun ws => [ws[1]!]) := by
  rw [arraySafeRust_eval name lowLane f hf args, lowLane_eval]

theorem lowLane_safe_wgsl_eval (name : String) (f : Wgsl.ArrayFnDef)
    (hf : (arraySafeWgsl name).run lowLane = .ok f) (args : List (BitVec 32)) :
    f.eval args = (program64.eval args).map (fun ws => [ws[1]!]) := by
  rw [arraySafeWgsl_eval name lowLane f hf args, lowLane_eval]

theorem faint_safe : faint.pruneSafe = faint.prune :=
  (Program.pruneSafe_of_checked (Program.checked_parts faint_checked).1).2

/-- (g) A dead division whose divisor `b | 1` is odd, so never zero, but which `Expr.checked`
cannot show non-zero (`Expr.nonZero` admits literals and guarded `select`s only). -/
def oddDivisor : Program where
  params := ["a", "b"]
  body := [.decl "y" (.div (.var "a") (.or (.var "b") (.lit 1)))]
  result := .var "a"

theorem oddDivisor_nonZero (b : BitVec 32) : b ||| 1 ≠ 0 := by
  intro h
  have := congrArg (fun x : BitVec 32 => x.getLsbD 0) h
  simp at this

/-- (g) Known incompleteness: `pruneSafe` keeps the dead division of `oddDivisor`, which `prune`
removes, although it never divides by zero. -/
theorem oddDivisor_kept :
    oddDivisor.dead = ["y"] ∧ oddDivisor.deadSafe = [] ∧ oddDivisor.pruneSafe = oddDivisor ∧
      oddDivisor.prune.checked = true := by decide

/-! ## Fourth round: a removed expression that reads a loop counter -/

/-- A dead declaration inside a loop that reads the loop's counter. -/
def counterRead : Program where
  params := ["a"]
  body := [.loop "k" 3 [.decl "y" (.var "k")]]
  result := .var "a"

theorem counterRead_dead : counterRead.Scoped ∧ counterRead.deadSafe = ["y"] := by decide

/-- The execution of `counterRead` starts the removed declaration in the third iteration, with the
counter bound to `2`. -/
theorem counterRead_runs (v : BitVec 32) :
    Runs (paramEnv counterRead.params [v]) counterRead.body
      (("k", false, BitVec.ofNat 32 2) :: paramEnv counterRead.params [v]) (.decl "y" (.var "k")) :=
  .inLoop (k := 2) (by decide) (by simp [loopIter, forRange_succ, forRange_zero, execStmts,
    Stmt.exec, Expr.eval, Env.lookup, paramEnv, counterRead, Evidentc.dropScope]) .here

/-- (b) The removed `y = k` has, where it runs, a value in the IR, Rust and WGSL. -/
theorem counterRead_removed_isSome (v : BitVec 32) :
    ∃ w, (Expr.var "k").eval (("k", false, BitVec.ofNat 32 2) :: paramEnv counterRead.params [v]) =
        some w ∧
      Rust.Expr.eval (("k", false, BitVec.ofNat 32 2) :: paramEnv counterRead.params [v])
        (Expr.var "k").toRust = some w ∧
      Wgsl.Expr.eval (("k", false, BitVec.ofNat 32 2) :: paramEnv counterRead.params [v])
        (Expr.var "k").toWgsl = some w :=
  Program.deadSafe_runs_isSome counterRead_dead.1 rfl (counterRead_runs v)
    (by rw [counterRead_dead.2]; simp) (.inl rfl)

/-! ## Fourth round: the chains on `pruneSafe'` -/

def pruneSafeChecked' : Checked irU32 irU32 where
  run p := if p.Scoped then .ok p.pruneSafe' else .error scopeMessage
  inRel y x := y = x
  outRel a b := a = b
  sound p q hq y x hyx := by
    subst hyx
    by_cases hs : p.Scoped
    · simp only [hs, ↓reduceIte, Except.ok.injEq] at hq
      subst hq
      exact (Ir.Program.pruneSafe'_eval hs y).symm
    · simp [hs] at hq

theorem pruneSafeChecked'_exact : pruneSafeChecked'.Exact := ⟨fun _ => rfl, fun _ _ h => h⟩

def arrayPruneSafeChecked' : Checked irArray irArray where
  run p := if p.Scoped then .ok p.pruneSafe' else .error scopeMessage
  inRel y x := y = x
  outRel a b := a = b
  sound p q hq y x hyx := by
    subst hyx
    by_cases hs : p.Scoped
    · simp only [hs, ↓reduceIte, Except.ok.injEq] at hq
      subst hq
      exact (Ir.ArrayProgram.pruneSafe'_eval hs y).symm
    · simp [hs] at hq

theorem arrayPruneSafeChecked'_exact : arrayPruneSafeChecked'.Exact :=
  ⟨fun _ => rfl, fun _ _ h => h⟩

def safeRust' (name : String) : Checked irU32 rustU32 :=
  pruneSafeChecked'.comp ((rustLower name).toChecked Ir.Program.uncheckedMessage)

def safeWgsl' (name : String) : Checked irU32 wgslU32 :=
  pruneSafeChecked'.comp ((wgslLower name).toChecked Ir.Program.uncheckedMessage)

def arraySafeRust' (name : String) : Checked irArray rustArray :=
  arrayPruneSafeChecked'.comp (arrayRust name)

def arraySafeWgsl' (name : String) : Checked irArray wgslArray :=
  arrayPruneSafeChecked'.comp (arrayWgsl name)

theorem safeRust'_exact (name : String) : (safeRust' name).Exact :=
  pruneSafeChecked'_exact.comp ((rustLower_exact name).toChecked _)

theorem safeWgsl'_exact (name : String) : (safeWgsl' name).Exact :=
  pruneSafeChecked'_exact.comp ((wgslLower_exact name).toChecked _)

theorem arraySafeRust'_exact (name : String) : (arraySafeRust' name).Exact :=
  arrayPruneSafeChecked'_exact.comp ⟨fun _ => rfl, fun _ _ h => h⟩

theorem arraySafeWgsl'_exact (name : String) : (arraySafeWgsl' name).Exact :=
  arrayPruneSafeChecked'_exact.comp ⟨fun _ => rfl, fun _ _ h => h⟩

theorem safeRust'_eval (name : String) (p : Ir.Program) (f : Rust.U32FnDef)
    (hf : (safeRust' name).run p = .ok f) (args : List (BitVec 32)) : f.eval args = p.eval args :=
  (safeRust'_exact name).eval_eq (S := irU32) (T := rustU32) hf args

theorem safeWgsl'_eval (name : String) (p : Ir.Program) (f : Wgsl.U32FnDef)
    (hf : (safeWgsl' name).run p = .ok f) (args : List (BitVec 32)) : f.eval args = p.eval args :=
  (safeWgsl'_exact name).eval_eq (S := irU32) (T := wgslU32) hf args

theorem arraySafeRust'_eval (name : String) (p : Ir.ArrayProgram) (f : Rust.ArrayFnDef)
    (hf : (arraySafeRust' name).run p = .ok f) (args : List (BitVec 32)) :
    f.eval args = p.eval args :=
  (arraySafeRust'_exact name).eval_eq (S := irArray) (T := rustArray) hf args

theorem arraySafeWgsl'_eval (name : String) (p : Ir.ArrayProgram) (f : Wgsl.ArrayFnDef)
    (hf : (arraySafeWgsl' name).run p = .ok f) (args : List (BitVec 32)) :
    f.eval args = p.eval args :=
  (arraySafeWgsl'_exact name).eval_eq (S := irArray) (T := wgslArray) hf args

theorem safeRust'_ok_iff (name : String) (p : Ir.Program) :
    (∃ f, (safeRust' name).run p = .ok f) ↔ p.Scoped ∧ p.pruneSafe'.checked = true := by
  simp only [safeRust', Checked.comp, pruneSafeChecked', Pass.toChecked, rustLower, Pass.exact]
  by_cases hs : p.Scoped <;> by_cases hc : p.pruneSafe'.checked = true <;>
    simp [hs, hc, Except.bind, Checked32]

theorem safeWgsl'_ok_iff (name : String) (p : Ir.Program) :
    (∃ f, (safeWgsl' name).run p = .ok f) ↔ p.Scoped ∧ p.pruneSafe'.checked = true := by
  simp only [safeWgsl', Checked.comp, pruneSafeChecked', Pass.toChecked, wgslLower, Pass.exact]
  by_cases hs : p.Scoped <;> by_cases hc : p.pruneSafe'.checked = true <;>
    simp [hs, hc, Except.bind, Checked32]

theorem arraySafeRust'_ok_iff (name : String) (p : Ir.ArrayProgram) :
    (∃ f, (arraySafeRust' name).run p = .ok f) ↔ p.Scoped ∧ p.pruneSafe'.checked = true := by
  simp only [arraySafeRust', Checked.comp, arrayPruneSafeChecked', arrayRust]
  by_cases hs : p.Scoped
  · simp only [hs, ↓reduceIte, true_and]
    exact Ir.ArrayProgram.toRust?_ok_iff name p.pruneSafe'
  · simp [hs, Except.bind]

theorem arraySafeWgsl'_ok_iff (name : String) (p : Ir.ArrayProgram) :
    (∃ f, (arraySafeWgsl' name).run p = .ok f) ↔ p.Scoped ∧ p.pruneSafe'.checked = true := by
  simp only [arraySafeWgsl', Checked.comp, arrayPruneSafeChecked', arrayWgsl]
  by_cases hs : p.Scoped
  · simp only [hs, ↓reduceIte, true_and]
    exact Ir.ArrayProgram.toWgsl?_ok_iff name p.pruneSafe'
  · simp [hs, Except.bind]

/-- The chains on `pruneSafe'` refuse every program with a loop count that `Stmt.checked`
rejects. -/
theorem safe'_refuses_counts (name : String) (p : Ir.Program) (h : countsChecked p.body = false) :
    (¬ ∃ f, (safeRust' name).run p = .ok f) ∧ ¬ ∃ f, (safeWgsl' name).run p = .ok f := by
  have hc := (Program.pruneSafe'_of_not_counts h).2
  refine ⟨fun hf => ?_, fun hf => ?_⟩
  · have := ((safeRust'_ok_iff name p).1 hf).2
    rw [hc] at this
    cases this
  · have := ((safeWgsl'_ok_iff name p).1 hf).2
    rw [hc] at this
    cases this

theorem arraySafe'_refuses_counts (name : String) (p : Ir.ArrayProgram)
    (h : countsChecked p.body = false) :
    (¬ ∃ f, (arraySafeRust' name).run p = .ok f) ∧ ¬ ∃ f, (arraySafeWgsl' name).run p = .ok f := by
  have hc := (ArrayProgram.pruneSafe'_of_not_counts h).2
  refine ⟨fun hf => ?_, fun hf => ?_⟩
  · have := ((arraySafeRust'_ok_iff name p).1 hf).2
    rw [hc] at this
    cases this
  · have := ((arraySafeWgsl'_ok_iff name p).1 hf).2
    rw [hc] at this
    cases this

/-! ## Fourth round: the empty-loop gap and `pruneSafe'` -/

/-- A loop whose count `2^32` cannot be printed as a `u32`, around a dead declaration. -/
def emptyLoop : Program where
  params := ["a"]
  body := [.loop "i" (2 ^ 32) [.decl "y" (.lit 0)]]
  result := .var "a"

/-- (h) The gap of the third round: `pruneSafe` removes the loop with its dead declaration, and the
pruned program is checked while the original is not. -/
theorem emptyLoop_gap :
    emptyLoop.Scoped ∧ emptyLoop.checked = false ∧ emptyLoop.deadSafe = ["y"] ∧
      emptyLoop.pruneSafe.body = [] ∧ emptyLoop.pruneSafe.checked = true := by decide

/-- (h) Negative result: the chains on `pruneSafe` accept `emptyLoop`. -/
theorem emptyLoop_safe_accepted (name : String) :
    (∃ f, (safeRust name).run emptyLoop = .ok f) ∧ ∃ f, (safeWgsl name).run emptyLoop = .ok f :=
  ⟨(safeRust_ok_iff name emptyLoop).2 ⟨emptyLoop_gap.1, emptyLoop_gap.2.2.2.2⟩,
    (safeWgsl_ok_iff name emptyLoop).2 ⟨emptyLoop_gap.1, emptyLoop_gap.2.2.2.2⟩⟩

/-- `pruneSafe'` keeps `emptyLoop` unchanged. -/
theorem emptyLoop_kept : countsChecked emptyLoop.body = false ∧ emptyLoop.pruneSafe' = emptyLoop :=
  ⟨by decide, (Program.pruneSafe'_of_not_counts (by decide)).1⟩

/-- The chains on `pruneSafe'` refuse `emptyLoop`. -/
theorem emptyLoop_refused (name : String) :
    (¬ ∃ f, (safeRust' name).run emptyLoop = .ok f) ∧ ¬ ∃ f, (safeWgsl' name).run emptyLoop = .ok f :=
  safe'_refuses_counts name emptyLoop emptyLoop_kept.1

theorem trapping_safe'_kept : trapping.pruneSafe' = trapping := by
  rw [Program.pruneSafe'_of_counts (by decide)]
  exact trapping_safe_kept.2

/-- On `lowLane` (no loops), `pruneSafe'` is `pruneSafe`: 7 of 13 statements are removed. -/
theorem lowLane_safe' : lowLane.pruneSafe' = lowLane.prune ∧ stmtsSize lowLane.pruneSafe'.body = 6 := by
  have he : lowLane.pruneSafe' = lowLane.prune := by
    rw [ArrayProgram.pruneSafe'_of_counts (countsChecked_of_checked _ lowLane_safe.1)]
    exact lowLane_safe.2.1
  exact ⟨he, by rw [he]; exact lowLane_size.2⟩

theorem lowLane_safe'_rust_ok (name : String) : ∃ f, (arraySafeRust' name).run lowLane = .ok f :=
  (arraySafeRust'_ok_iff name lowLane).2
    ⟨lowLane_scoped, by rw [lowLane_safe'.1]; exact lowLane_pruned_checked⟩

theorem lowLane_safe'_wgsl_ok (name : String) : ∃ f, (arraySafeWgsl' name).run lowLane = .ok f :=
  (arraySafeWgsl'_ok_iff name lowLane).2
    ⟨lowLane_scoped, by rw [lowLane_safe'.1]; exact lowLane_pruned_checked⟩

theorem lowLane_safe'_rust_eval (name : String) (f : Rust.ArrayFnDef)
    (hf : (arraySafeRust' name).run lowLane = .ok f) (args : List (BitVec 32)) :
    f.eval args = (program64.eval args).map (fun ws => [ws[1]!]) := by
  rw [arraySafeRust'_eval name lowLane f hf args, lowLane_eval]

theorem lowLane_safe'_wgsl_eval (name : String) (f : Wgsl.ArrayFnDef)
    (hf : (arraySafeWgsl' name).run lowLane = .ok f) (args : List (BitVec 32)) :
    f.eval args = (program64.eval args).map (fun ws => [ws[1]!]) := by
  rw [arraySafeWgsl'_eval name lowLane f hf args, lowLane_eval]

/-! ## Fourth round: negative result (i), escapes of the name rules -/

/-- A loop whose counter is named like the parameter, around a dead declaration. -/
def counterParam : Program where
  params := ["a"]
  body := [.loop "a" 3 [.decl "y" (.lit 0)]]
  result := .var "a"

/-- A loop whose counter is not a valid name (`fn`), around a dead declaration. -/
def counterKeyword : Program where
  params := ["a"]
  body := [.loop "fn" 3 [.decl "y" (.lit 0)]]
  result := .var "a"

/-- Two loops with the same counter name, each around a dead declaration. -/
def counterTwice : Program where
  params := ["a"]
  body := [.loop "i" 3 [.decl "y" (.lit 0)], .loop "i" 3 [.decl "z" (.lit 0)]]
  result := .var "a"

/-- (i) Each is scoped and not checked, passes the count rule, and `pruneSafe'` leaves an empty,
checked body. -/
theorem nameEscapes :
    (counterParam.Scoped ∧ counterParam.checked = false ∧ countsChecked counterParam.body = true ∧
      counterParam.pruneSafe'.body = [] ∧ counterParam.pruneSafe'.checked = true) ∧
    (counterKeyword.Scoped ∧ counterKeyword.checked = false ∧
      countsChecked counterKeyword.body = true ∧ counterKeyword.pruneSafe'.body = [] ∧
      counterKeyword.pruneSafe'.checked = true) ∧
    (counterTwice.Scoped ∧ counterTwice.checked = false ∧ countsChecked counterTwice.body = true ∧
      counterTwice.pruneSafe'.body = [] ∧ counterTwice.pruneSafe'.checked = true) := by
  decide

/-- (i) Negative result: the chains on `pruneSafe'` accept the three programs, whose originals are
not checked. -/
theorem nameEscapes_accepted (name : String) :
    (∃ f, (safeRust' name).run counterParam = .ok f) ∧
    (∃ f, (safeWgsl' name).run counterParam = .ok f) ∧
    (∃ f, (safeRust' name).run counterKeyword = .ok f) ∧
    (∃ f, (safeWgsl' name).run counterKeyword = .ok f) ∧
    (∃ f, (safeRust' name).run counterTwice = .ok f) ∧
    ∃ f, (safeWgsl' name).run counterTwice = .ok f :=
  ⟨(safeRust'_ok_iff name _).2 ⟨nameEscapes.1.1, nameEscapes.1.2.2.2.2⟩,
    (safeWgsl'_ok_iff name _).2 ⟨nameEscapes.1.1, nameEscapes.1.2.2.2.2⟩,
    (safeRust'_ok_iff name _).2 ⟨nameEscapes.2.1.1, nameEscapes.2.1.2.2.2.2⟩,
    (safeWgsl'_ok_iff name _).2 ⟨nameEscapes.2.1.1, nameEscapes.2.1.2.2.2.2⟩,
    (safeRust'_ok_iff name _).2 ⟨nameEscapes.2.2.1, nameEscapes.2.2.2.2.2.2⟩,
    (safeWgsl'_ok_iff name _).2 ⟨nameEscapes.2.2.1, nameEscapes.2.2.2.2.2.2⟩⟩

/-! ## Fifth round: checking the original first -/

/-- Refuse an original that is not checked; otherwise remove dead variables with `prune`, and
keep the original when the pruned form is not checked. -/
def checkedPrune : Checked irU32 irU32 where
  run p := if p.checked then .ok (if p.prune.checked then p.prune else p)
    else .error Ir.Program.uncheckedMessage
  inRel y x := y = x
  outRel a b := a = b
  sound p q hq y x hyx := by
    subst hyx
    by_cases hc : p.checked = true
    · by_cases hp : p.prune.checked = true <;> simp only [hc, hp, ↓reduceIte, Except.ok.injEq] at hq <;>
        subst hq
      · exact (Program.prune_eval_of_checked hc y).symm
      · rfl
    · simp [hc] at hq

theorem checkedPrune_exact : checkedPrune.Exact := ⟨fun _ => rfl, fun _ _ h => h⟩

def firstRust (name : String) : Checked irU32 rustU32 :=
  checkedPrune.comp ((rustLower name).toChecked Ir.Program.uncheckedMessage)

def firstWgsl (name : String) : Checked irU32 wgslU32 :=
  checkedPrune.comp ((wgslLower name).toChecked Ir.Program.uncheckedMessage)

theorem firstRust_eval (name : String) (p : Ir.Program) (f : Rust.U32FnDef)
    (hf : (firstRust name).run p = .ok f) (args : List (BitVec 32)) : f.eval args = p.eval args :=
  (checkedPrune_exact.comp ((rustLower_exact name).toChecked _)).eval_eq (S := irU32) (T := rustU32)
    hf args

theorem firstWgsl_eval (name : String) (p : Ir.Program) (f : Wgsl.U32FnDef)
    (hf : (firstWgsl name).run p = .ok f) (args : List (BitVec 32)) : f.eval args = p.eval args :=
  (checkedPrune_exact.comp ((wgslLower_exact name).toChecked _)).eval_eq (S := irU32) (T := wgslU32)
    hf args

/-- On a checked original, the chains lower `prune` when it is checked and the original otherwise. -/
theorem first_run {name : String} {p : Ir.Program} (hc : p.checked = true) :
    (firstRust name).run p = ((rustLower name).toChecked Ir.Program.uncheckedMessage).run
      (if p.prune.checked then p.prune else p) ∧
    (firstWgsl name).run p = ((wgslLower name).toChecked Ir.Program.uncheckedMessage).run
      (if p.prune.checked then p.prune else p) := by
  simp only [firstRust, firstWgsl, Checked.comp, checkedPrune, hc, ↓reduceIte]
  exact ⟨rfl, rfl⟩

/-- (a), (c) The chains accept exactly the checked originals. -/
theorem first_ok_iff (name : String) (p : Ir.Program) :
    ((∃ f, (firstRust name).run p = .ok f) ↔ p.checked = true) ∧
    ((∃ f, (firstWgsl name).run p = .ok f) ↔ p.checked = true) := by
  by_cases hc : p.checked = true
  · have hq : (if p.prune.checked then p.prune else p).checked = true := by split <;> assumption
    rw [(first_run hc).1, (first_run hc).2]
    simp only [Pass.toChecked, rustLower, wgslLower, Pass.exact, Checked32, hq, ↓reduceIte, hc]
    exact ⟨⟨fun _ => trivial, fun _ => ⟨_, rfl⟩⟩, ⟨fun _ => trivial, fun _ => ⟨_, rfl⟩⟩⟩
  · simp [firstRust, firstWgsl, Checked.comp, checkedPrune, hc, Except.bind]

/-- (a) The five programs of negative results (e), (h) and (i) are refused by both chains. -/
theorem first_refuses (name : String) :
    [trapping, emptyLoop, counterParam, counterKeyword, counterTwice].all
      (fun p => p.checked = false) = true ∧
    ∀ p ∈ [trapping, emptyLoop, counterParam, counterKeyword, counterTwice],
      (¬ ∃ f, (firstRust name).run p = .ok f) ∧ ¬ ∃ f, (firstWgsl name).run p = .ok f := by
  have hall : [trapping, emptyLoop, counterParam, counterKeyword, counterTwice].all
      (fun p => p.checked = false) = true := by decide
  refine ⟨hall, fun p hp => ?_⟩
  have hc : p.checked = false := by
    have := List.all_eq_true.1 hall p hp
    simpa using this
  rw [(first_ok_iff name p).1, (first_ok_iff name p).2, hc]
  exact ⟨by decide, by decide⟩

/-- (b) On a checked original whose pruned form is checked, the chains give what the third- and
fourth-round chains give. -/
theorem first_eq_safe {name : String} {p : Ir.Program} (hc : p.checked = true)
    (hp : p.prune.checked = true) :
    (firstRust name).run p = (safeRust name).run p ∧ (firstRust name).run p = (safeRust' name).run p ∧
    (firstWgsl name).run p = (safeWgsl name).run p ∧ (firstWgsl name).run p = (safeWgsl' name).run p := by
  have hb := (Program.checked_parts hc).1
  have he : p.pruneSafe = p.prune := (Program.pruneSafe_of_checked hb).2
  have he' : p.pruneSafe' = p.prune := by
    rw [Program.pruneSafe'_of_counts (countsChecked_of_checked _ hb), he]
  have hs := Program.scoped_of_checked hc
  rw [(first_run hc).1, (first_run hc).2]
  simp only [safeRust, safeWgsl, safeRust', safeWgsl', Checked.comp, pruneSafeChecked,
    pruneSafeChecked', hs, hp, he, he', ↓reduceIte]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- What the chains remove from a checked original has, where the execution starts it, a value
in the IR, Rust and WGSL: on a checked original `dead = deadSafe`. -/
theorem dead_runs_isSome_of_checked {p : Program} (hc : p.checked = true)
    {args : List (BitVec 32)} (hp : args.length = p.params.length) {F : Env} {t : Stmt}
    (h : Runs (paramEnv p.params args) p.body F t) {n : String} (hn : n ∈ p.dead) {e : Expr}
    (ht : t = .decl n e ∨ t = .assign n e) :
    ∃ w, e.eval F = some w ∧ Rust.Expr.eval F e.toRust = some w ∧
      Wgsl.Expr.eval F e.toWgsl = some w :=
  Program.deadSafe_runs_isSome (Program.scoped_of_checked hc) hp h
    (by rw [(Program.pruneSafe_of_checked (Program.checked_parts hc).1).1]; exact hn) ht

/-- Non-vacuity: `faint` is checked, its pruned form too, and the chains lower the pruned form. -/
theorem faint_first (name : String) :
    (firstRust name).run faint = ((rustLower name).toChecked Ir.Program.uncheckedMessage).run
      faint.prune ∧ ∃ f, (firstRust name).run faint = .ok f := by
  refine ⟨?_, (first_ok_iff name faint).1.2 faint_checked⟩
  rw [(first_run faint_checked).1]
  simp only [faint_pruned_checked, ↓reduceIte]

/-- (c) Control (f): the chains lower `partialProgram` unchanged, where the earlier chains refuse
it; the cost is the removal of `y` (5 statements kept where `prune` leaves 2). -/
theorem partial_first (name : String) :
    (firstRust name).run partialProgram = ((rustLower name).toChecked Ir.Program.uncheckedMessage).run
      partialProgram ∧ (∃ f, (firstRust name).run partialProgram = .ok f) ∧
    (¬ ∃ f, (safeRust name).run partialProgram = .ok f) ∧
    stmtsSize partialProgram.body = 5 ∧ stmtsSize partialProgram.prune.body = 2 := by
  refine ⟨?_, (first_ok_iff name _).1.2 partial_not_checked.1, fun h => ?_, by decide, by decide⟩
  · rw [(first_run partial_not_checked.1).1]
    simp only [partial_not_checked.2.2, Bool.false_eq_true, ↓reduceIte]
  · have := ((safeRust_ok_iff name partialProgram).1 h).2
    rw [(Program.pruneSafe_of_checked (Program.checked_parts partial_not_checked.1).1).2,
      partial_not_checked.2.2] at this
    cases this

/-! ## Sixth round: checking the wide program, then narrowing the observation -/

/-- The words at the positions `keep`, in that order; positions out of range are dropped. -/
def narrowWords (keep : List Nat) (ws : List (BitVec 32)) : List (BitVec 32) :=
  keep.filterMap (ws[·]?)

/-- The program observing only its results at the positions `keep`. -/
def narrow (keep : List Nat) (p : ArrayProgram) : ArrayProgram :=
  { p with results := keep.filterMap (p.results[·]?) }

theorem getElem?_bind_of_mapM {α β : Type} (f : α → Option β) :
    ∀ (l : List α) (ws : List β), l.mapM f = some ws → ∀ i : Nat, (l[i]?).bind f = ws[i]?
  | [], ws, h, i => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h; simp
  | a :: l, ws, h, i => by
    simp only [List.mapM_cons, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.some.injEq] at h
    obtain ⟨b, hb, bs, hbs, rfl⟩ := h
    cases i with
    | zero => simp [hb]
    | succ i => simpa using getElem?_bind_of_mapM f l bs hbs i

theorem mapM_filterMap {α β : Type} (f : α → Option β) {l : List α} {ws : List β}
    (h : l.mapM f = some ws) :
    ∀ keep : List Nat, (keep.filterMap (l[·]?)).mapM f = some (keep.filterMap (ws[·]?))
  | [] => rfl
  | k :: keep => by
    have hk := getElem?_bind_of_mapM f l ws h k
    have ih := mapM_filterMap f h keep
    cases hl : l[k]? with
    | none =>
      rw [hl] at hk
      simp only [List.filterMap_cons, hl, ← hk, Option.bind_none, ih]
    | some e =>
      rw [hl] at hk
      simp only [Option.bind_some] at hk
      simp only [List.filterMap_cons, hl, ← hk]
      cases hw : f e with
      | none =>
        rw [hw, eq_comm, List.getElem?_eq_none_iff, length_of_mapM_eq_some f l ws h,
          ← List.getElem?_eq_none_iff] at hk
        simp [hl] at hk
      | some w => simp [List.mapM_cons, hw, ih]

theorem inScope_after {after after' : List String → Bool}
    (h : ∀ vs, after vs = true → after' vs = true) :
    ∀ (ss : List Stmt) (vars muts : List String),
      inScope vars muts after ss = true → inScope vars muts after' ss = true
  | [], vars, _, hs => by simp only [inScope] at hs ⊢; exact h vars hs
  | s :: ss, vars, muts, hs => by
    cases s <;> simp only [inScope, Bool.and_eq_true] at hs ⊢ <;>
      exact ⟨hs.1, inScope_after h ss _ _ hs.2⟩

theorem mem_narrow {keep : List Nat} {p : ArrayProgram} {e : Expr}
    (he : e ∈ (narrow keep p).results) : e ∈ p.results := by
  obtain ⟨i, _, hi⟩ := List.mem_filterMap.1 he
  exact List.mem_of_getElem? hi

theorem narrow_scoped {keep : List Nat} {p : ArrayProgram} (hs : p.Scoped) :
    (narrow keep p).Scoped :=
  inScope_after (fun _ h => List.all_eq_true.2 fun e he => List.all_eq_true.1 h e (mem_narrow he))
    p.body p.params [] hs

/-- On a scoped program, the narrowed program returns the narrowed observation. -/
theorem narrow_eval {keep : List Nat} {p : ArrayProgram} (hs : p.Scoped) (args : List (BitVec 32)) :
    (narrow keep p).eval args = (p.eval args).map (narrowWords keep) := by
  by_cases hp : p.params.Nodup ∧ args.length = p.params.length
  · obtain ⟨ws, hws⟩ := ArrayProgram.eval_isSome_of_scoped hs hp
    rw [hws]
    revert hws
    simp only [ArrayProgram.eval, narrow, hp, and_self, ↓reduceIte, Option.bind_eq_bind,
      Option.bind_eq_some_iff, Option.map_some, narrowWords]
    rintro ⟨F, hF, hr⟩
    simp [hF, mapM_filterMap _ hr keep]
  · simp [ArrayProgram.eval, narrow, hp]

/-- Refuse a wide program that is not checked; otherwise keep the results at `keep` and remove
dead variables with `prune`. The target value is the narrowed observation of the source value. -/
def narrowPrune (keep : List Nat) : Checked irArray irArray where
  run p := if p.checked then .ok (narrow keep p).prune else .error ArrayProgram.uncheckedMessage
  inRel y x := y = x
  outRel a b := b = a.map (narrowWords keep)
  sound p q hq y x hyx := by
    subst hyx
    by_cases hc : p.checked = true
    · simp only [hc, ↓reduceIte, Except.ok.injEq] at hq
      subst hq
      have hs := ArrayProgram.scoped_of_checked hc
      show ArrayProgram.eval _ y = _
      rw [ArrayProgram.prune_eval (narrow_scoped hs), narrow_eval hs]
    · simp [hc] at hq

def narrowRust (keep : List Nat) (name : String) : Checked irArray rustArray :=
  (narrowPrune keep).comp (arrayRust name)

def narrowWgsl (keep : List Nat) (name : String) : Checked irArray wgslArray :=
  (narrowPrune keep).comp (arrayWgsl name)

/-- (a) What the chains emit returns, on every list of arguments, the narrowed observation of
the wide original. -/
theorem narrowRust_eval {keep : List Nat} {name : String} {p : ArrayProgram} {f : Rust.ArrayFnDef}
    (hf : (narrowRust keep name).run p = .ok f) (args : List (BitVec 32)) :
    f.eval args = (p.eval args).map (narrowWords keep) := by
  obtain ⟨b, hb, hbf⟩ := (narrowRust keep name).sound p f hf args args ⟨args, rfl, rfl⟩
  exact hbf.symm.trans hb

theorem narrowWgsl_eval {keep : List Nat} {name : String} {p : ArrayProgram} {f : Wgsl.ArrayFnDef}
    (hf : (narrowWgsl keep name).run p = .ok f) (args : List (BitVec 32)) :
    f.eval args = (p.eval args).map (narrowWords keep) := by
  obtain ⟨b, hb, hbf⟩ := (narrowWgsl keep name).sound p f hf args args ⟨args, rfl, rfl⟩
  exact hbf.symm.trans hb

/-- (a) The chains accept exactly the checked wide programs whose narrowed, pruned form is
checked. -/
theorem narrow_ok_iff (keep : List Nat) (name : String) (p : ArrayProgram) :
    ((∃ f, (narrowRust keep name).run p = .ok f) ↔
      p.checked = true ∧ (narrow keep p).prune.checked = true) ∧
    ((∃ f, (narrowWgsl keep name).run p = .ok f) ↔
      p.checked = true ∧ (narrow keep p).prune.checked = true) := by
  by_cases hc : p.checked = true
  · simp only [narrowRust, narrowWgsl, Checked.comp, narrowPrune, arrayRust, arrayWgsl, hc,
      ↓reduceIte, true_and]
    exact ⟨ArrayProgram.toRust?_ok_iff name _, ArrayProgram.toWgsl?_ok_iff name _⟩
  · simp [narrowRust, narrowWgsl, Checked.comp, narrowPrune, hc, Except.bind]

/-- (c) Justification: on a checked wide program, every expression that the chains remove has,
where the execution starts it, the same value in the IR, Rust and WGSL. -/
theorem narrow_runs_isSome {keep : List Nat} {p : ArrayProgram} (hc : p.checked = true)
    {args : List (BitVec 32)} (hp : args.length = p.params.length) {F : Env} {t : Stmt}
    (h : Runs (paramEnv p.params args) p.body F t) {n : String} (hn : n ∈ (narrow keep p).dead)
    {e : Expr} (ht : t = .decl n e ∨ t = .assign n e) :
    ∃ w, e.eval F = some w ∧ Rust.Expr.eval F e.toRust = some w ∧
      Wgsl.Expr.eval F e.toWgsl = some w :=
  ArrayProgram.deadSafe_runs_isSome (p := narrow keep p)
    (narrow_scoped (ArrayProgram.scoped_of_checked hc)) hp h
    (by rw [(ArrayProgram.pruneSafe_of_checked (p := narrow keep p)
      (ArrayProgram.checked_parts hc).1).1]; exact hn) ht

/-! ### (b) `program64` narrowed to its lower word -/

theorem program64_narrow : narrow [1] program64 = lowLane := rfl

/-- (b) On `program64` with `keep = [1]` the chains give what the first-round array chains give
on `lowLane`, accept it, and leave 6 of 13 statements. -/
theorem program64_narrowed (name : String) :
    (narrowRust [1] name).run program64 = (arrayPrunedRust name).run lowLane ∧
    (narrowWgsl [1] name).run program64 = (arrayPrunedWgsl name).run lowLane ∧
    (∃ f, (narrowRust [1] name).run program64 = .ok f) ∧
    (∃ f, (narrowWgsl [1] name).run program64 = .ok f) ∧
    stmtsSize program64.body = 13 ∧ stmtsSize (narrow [1] program64).prune.body = 6 := by
  have hr : (narrowRust [1] name).run program64 = (arrayPrunedRust name).run lowLane := by
    simp only [narrowRust, arrayPrunedRust, Checked.comp, narrowPrune, arrayPruneChecked,
      program64_checked, lowLane_scoped, ↓reduceIte, program64_narrow]
  have hw : (narrowWgsl [1] name).run program64 = (arrayPrunedWgsl name).run lowLane := by
    simp only [narrowWgsl, arrayPrunedWgsl, Checked.comp, narrowPrune, arrayPruneChecked,
      program64_checked, lowLane_scoped, ↓reduceIte, program64_narrow]
  refine ⟨hr, hw, by rw [hr]; exact lowLane_rust_ok name, by rw [hw]; exact lowLane_wgsl_ok name,
    lowLane_size.1, ?_⟩
  rw [program64_narrow]; exact lowLane_size.2

/-! ### (c) The escapes as wide programs -/

/-- A wide program with the parameters and body of `p` and the results `rs`. -/
abbrev widen (p : Program) (rs : List Expr) : ArrayProgram := ⟨p.params, p.body, rs⟩

/-- (c) For each of the five escapes, every wide program with its parameters and body is not
checked, whatever its results: each fails a rule on the body or the parameters. -/
theorem escapes_wide_unchecked (rs : List Expr) :
    ∀ p ∈ [trapping, emptyLoop, counterParam, counterKeyword, counterTwice],
      (widen p rs).checked = false := by
  have h1 : stmtsChecked trapping.body = false := by decide
  have h2 : stmtsChecked emptyLoop.body = false := by decide
  have h3 : (declNames counterParam.body).all (!Target.wordIn counterParam.params ·) = false := by
    decide
  have h4 : (counterKeyword.params ++ declNames counterKeyword.body).all Target.validName = false := by
    decide
  have h5 : decide ((declNames counterTwice.body).map Target.nameCode).Nodup = false := by decide
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> simp [ArrayProgram.checked, *]

/-- (c) Hence the chains refuse every wide form of the five escapes, for every `keep`. -/
theorem escapes_wide_refused (keep : List Nat) (name : String) (rs : List Expr) :
    ∀ p ∈ [trapping, emptyLoop, counterParam, counterKeyword, counterTwice],
      (¬ ∃ f, (narrowRust keep name).run (widen p rs) = .ok f) ∧
      ¬ ∃ f, (narrowWgsl keep name).run (widen p rs) = .ok f := by
  intro p hp
  rw [(narrow_ok_iff keep name _).1, (narrow_ok_iff keep name _).2, escapes_wide_unchecked rs p hp]
  simp

/-- (c) Attempted counterexample: the dead `a / 0` of `trapping` read only by a result that
narrowing drops. -/
def trappingWide : ArrayProgram := widen trapping [.var "a", .var "y"]

/-- (c) Attempted counterexample: the failing expression is itself a result that narrowing
drops. -/
def resultTrap : ArrayProgram where
  params := ["a"]
  body := []
  results := [.var "a", .div (.var "a") (.lit 0)]

/-- (c) Narrowing before the check re-opens the escape: the first-round array chain accepts the
narrowed `trappingWide` (it removes the `a / 0`), and the ordinary lowering accepts the narrowed
`resultTrap`. The chains of this round refuse both wide programs, for every `keep`. -/
theorem narrow_attempts (keep : List Nat) (name : String) :
    (∃ f, (arrayPrunedRust name).run (narrow [0] trappingWide) = .ok f) ∧
    (narrow [0] trappingWide).dead = ["y"] ∧
    (∃ f, (arrayRust name).run (narrow [0] resultTrap) = .ok f) ∧
    trappingWide.checked = false ∧ resultTrap.checked = false ∧
    (¬ ∃ f, (narrowRust keep name).run trappingWide = .ok f) ∧
    (¬ ∃ f, (narrowWgsl keep name).run trappingWide = .ok f) ∧
    (¬ ∃ f, (narrowRust keep name).run resultTrap = .ok f) ∧
    ¬ ∃ f, (narrowWgsl keep name).run resultTrap = .ok f := by
  have ht : trappingWide.checked = false := escapes_wide_unchecked _ trapping (by simp)
  have hr : resultTrap.checked = false := by decide
  refine ⟨(arrayPrunedRust_ok_iff name _).2 ⟨by decide, by decide⟩, by decide,
    (ArrayProgram.toRust?_ok_iff name (narrow [0] resultTrap)).2 (by decide), ht, hr, ?_, ?_, ?_, ?_⟩ <;>
    simp [(narrow_ok_iff keep name _).1, (narrow_ok_iff keep name _).2, ht, hr]

end Evidentc.Transform.Prune
