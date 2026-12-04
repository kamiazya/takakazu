import RefinedValues.U32

/-!
# Programs with explicit run-time checks, and their erasure

A small model of what a generator emits when values carry no evidence: straight-line programs
over named `u32` variables whose statements are operations (`dst := a + b`, `a * b`, `a % b`,
wrapping, with the IR's value `a` for `a % 0`) and explicit run-time checks (`check p x`: stop
with no result unless `p` holds of `x`). A program either rejects its input (`none`) or runs to
the end (`run`).

Evidence is a list of facts, each a property of one variable (`Facts`); it holds in an
environment when every fact does (`Facts.Hold`). Facts come from three places:

* the contract of the program: what the caller has established before the first statement;
* a check that passed (`Facts.step` adds its property);
* an operation, by the propagation rules of `RefinedValues.U32` (`infer`): the bounds of the
  operands bound a sum or a product that cannot wrap, a non-zero operand keeps such a sum
  non-zero, two non-zero operands keep such a product non-zero, and a remainder is below a
  non-zero divisor and never above its dividend. An assignment discards the old facts about its
  destination. `infer_sound` proves every inferred fact.

`erase Γ ss` removes each check that the evidence at that point entails and keeps every other
statement. **`erase_run`**: in every environment where `Γ` holds, the erased program rejects
exactly the inputs that `ss` rejects and otherwise ends in the same environment. Two readings:

* `Γ = []`, an untrusted boundary: nothing is assumed, so the theorem holds on **every** input
  (`erase_nil_run`). The first check of each property stays; a repeated check, and a check of a
  property that follows from earlier checks through the operations, goes.
* `Γ` = the contract: the erased program equals the checked one on every input **that
  satisfies the contract**, and the theorem says nothing about any other input.

**A program without checks cannot replace a program that rejects.** A program with no check
accepts every input (`checkFree_run`), so it differs from any program on every input that the
program rejects, wherever in the program the failing check is (`checkFree_ne_of_rejects`). In
particular it differs from a program that begins with a check on every input that violates the
check (`boundary_check_needed`), and each property other than the trivial bound `2^32` is
violated by some word (`Pred.violated`): no program without checks equals a program
that validates its input (`no_checkFree_equal`). A check can be removed only where the evidence
exists; at the place where unvalidated data enters, there is none.

The entailment is a syntactic test (`Pred.implies`, `Facts.entails`) that is sound and not
complete: a check that is in fact redundant may be kept. Predicates are properties of one
variable; a relation between two variables (such as `a + b < 2^32`) is expressed through bounds
on each.

Searched before defining: `Evidentc.Ir` has no statement that can fail (a `select` computes
both values), `OverflowPolicy.checkedWith` removes one comparison by a bound read off the syntax
of one expression (`OverflowPolicy.upper`), and no experiment has a program model with checks
and facts about variables.
-/

namespace RefinedValues

/-- A property of one word that a check can test. -/
inductive Pred where
  /-- The word is not zero. -/
  | nonzero
  /-- The word is below `n`. -/
  | below (n : Nat)
  deriving Repr, DecidableEq

def Pred.holds : Pred → BitVec 32 → Prop
  | .nonzero, x => NonZero x
  | .below n, x => Below n x

instance (p : Pred) : DecidablePred p.holds := fun x =>
  match p with
  | .nonzero => inferInstanceAs (Decidable (NonZero x))
  | .below n => inferInstanceAs (Decidable (Below n x))

/-- `p` entails `q`, by a test on the two properties alone. -/
def Pred.implies : Pred → Pred → Bool
  | .nonzero, .nonzero => true
  | .below m, .below n => decide (m ≤ n)
  | _, _ => false

theorem Pred.implies_sound {p q : Pred} (h : p.implies q = true) {x : BitVec 32}
    (hp : p.holds x) : q.holds x := by
  cases p <;> cases q <;> simp only [Pred.implies, decide_eq_true_eq, Bool.false_eq_true] at h
  · exact hp
  · exact below_weaken h hp

/-- Every property except a bound of `2^32` or more fails for some word. -/
theorem Pred.violated : ∀ p : Pred, (∀ n, p = .below n → n < 2 ^ 32) → ∃ v, ¬ p.holds v
  | .nonzero, _ => ⟨0, fun h => h rfl⟩
  | .below n, h => ⟨BitVec.ofNat 32 n, by
      have := h n rfl
      show ¬ (BitVec.ofNat 32 n).toNat < n
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt this]
      exact Nat.lt_irrefl n⟩

/-- The values of the variables. -/
abbrev Env := String → BitVec 32

def Env.set (env : Env) (x : String) (v : BitVec 32) : Env := fun y => if y = x then v else env y

inductive Op where
  | add
  | mul
  | rem
  deriving Repr, DecidableEq

/-- The wrapping operations of the IR; `a % 0` is `a`. -/
def Op.apply : Op → BitVec 32 → BitVec 32 → BitVec 32
  | .add, a, b => a + b
  | .mul, a, b => a * b
  | .rem, a, b => a % b

inductive Stmt where
  /-- Stop with no result unless `p` holds of `x`. -/
  | check (p : Pred) (x : String)
  /-- `dst := o a b`. -/
  | op (dst : String) (o : Op) (a b : String)
  deriving Repr, DecidableEq

def Stmt.run (env : Env) : Stmt → Option Env
  | .check p x => if p.holds (env x) then some env else none
  | .op dst o a b => some (env.set dst (o.apply (env a) (env b)))

/-- The environment at the end, or `none` if a check failed. -/
def run (env : Env) : List Stmt → Option Env
  | [] => some env
  | s :: ss => (s.run env).bind (run · ss)

/-! ## Evidence -/

/-- Facts: properties of variables. -/
abbrev Facts := List (String × Pred)

/-- Every fact holds in the environment. -/
def Facts.Hold (Γ : Facts) (env : Env) : Prop := ∀ f ∈ Γ, f.2.holds (env f.1)

theorem Facts.hold_nil (env : Env) : Facts.Hold [] env := fun _ h => nomatch h

/-- Some fact about `x` entails `p`. -/
def Facts.entails (Γ : Facts) (x : String) (p : Pred) : Bool :=
  Γ.any fun f => f.1 == x && f.2.implies p

theorem Facts.entails_sound {Γ : Facts} {env : Env} (h : Γ.Hold env) {x : String} {p : Pred}
    (he : Γ.entails x p = true) : p.holds (env x) := by
  simp only [Facts.entails, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at he
  obtain ⟨f, hf, rfl, hi⟩ := he
  exact Pred.implies_sound hi (h f hf)

/-- The least bound among the facts about `x`, or `2^32`. -/
def Facts.bound : Facts → String → Nat
  | [], _ => 2 ^ 32
  | (y, .below n) :: Γ, x => if y = x then min n (Facts.bound Γ x) else Facts.bound Γ x
  | (_, .nonzero) :: Γ, x => Facts.bound Γ x

theorem Facts.bound_sound {Γ : Facts} {env : Env} (h : Γ.Hold env) (x : String) :
    Below (Γ.bound x) (env x) := by
  induction Γ with
  | nil => exact below_top _
  | cons f Γ ih =>
    have ih := ih (fun g hg => h g (List.mem_cons_of_mem _ hg))
    obtain ⟨y, p⟩ := f
    cases p with
    | nonzero => exact ih
    | below n =>
      unfold Facts.bound
      split
      · next hy =>
        have hf : Below n (env y) := h (y, .below n) List.mem_cons_self
        rw [hy] at hf
        unfold Below at *
        exact Nat.lt_min.2 ⟨hf, ih⟩
      · exact ih

/-- The facts about the result of `o a b`, from the facts about `a` and `b`. -/
def infer (Γ : Facts) (o : Op) (a b : String) : List Pred :=
  match o with
  | .add =>
    if Γ.bound a + Γ.bound b ≤ 2 ^ 32 + 1 then
      .below (Γ.bound a + Γ.bound b - 1) ::
        (if Γ.entails a .nonzero || Γ.entails b .nonzero then [.nonzero] else [])
    else []
  | .mul =>
    if (Γ.bound a - 1) * (Γ.bound b - 1) < 2 ^ 32 then
      .below ((Γ.bound a - 1) * (Γ.bound b - 1) + 1) ::
        (if Γ.entails a .nonzero && Γ.entails b .nonzero then [.nonzero] else [])
    else []
  | .rem =>
    if Γ.entails b .nonzero then [.below (min (Γ.bound a) (Γ.bound b - 1))]
    else [.below (Γ.bound a)]

/-- **Every inferred fact holds of the result.** -/
theorem infer_sound {Γ : Facts} {env : Env} (h : Γ.Hold env) (o : Op) (a b : String) :
    ∀ p ∈ infer Γ o a b, p.holds (o.apply (env a) (env b)) := by
  have ha := Facts.bound_sound h a
  have hb := Facts.bound_sound h b
  intro p hp
  cases o with
  | add =>
    simp only [infer] at hp
    split at hp
    · next hfit =>
      rcases List.mem_cons.1 hp with rfl | hp
      · exact below_add ha hb hfit
      · split at hp
        · next hnz =>
          rw [List.mem_singleton.1 hp]
          have hs : (env a).toNat + (env b).toNat < 2 ^ 32 := by unfold Below at ha hb; omega
          rcases Bool.or_eq_true_iff.1 hnz with h1 | h1
          · exact nonZero_add (Facts.entails_sound h h1) hs
          · show NonZero (env a + env b)
            rw [BitVec.add_comm]
            exact nonZero_add (Facts.entails_sound h h1) (by omega)
        · cases hp
    · cases hp
  | mul =>
    simp only [infer] at hp
    split at hp
    · next hfit =>
      have ha' : Below (Γ.bound a - 1 + 1) (env a) := by unfold Below at *; omega
      have hb' : Below (Γ.bound b - 1 + 1) (env b) := by unfold Below at *; omega
      obtain ⟨he, hbel⟩ := below_mul ha' hb' hfit
      rcases List.mem_cons.1 hp with rfl | hp
      · exact hbel
      · split at hp
        · next hnz =>
          rw [List.mem_singleton.1 hp]
          obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 hnz
          refine nonZero_mul (Facts.entails_sound h h1) (Facts.entails_sound h h2) ?_
          have : Below ((Γ.bound a - 1) * (Γ.bound b - 1) + 1) (env a * env b) := hbel
          unfold Below at this
          omega
        · cases hp
    · cases hp
  | rem =>
    have hle := rem_le (env a) (env b)
    simp only [infer] at hp
    split at hp
    · next hnz =>
      rw [List.mem_singleton.1 hp]
      have hr := below_rem (env a) (Facts.entails_sound h hnz : NonZero (env b))
      show (env a % env b).toNat < min (Γ.bound a) (Γ.bound b - 1)
      unfold Below at *
      exact Nat.lt_min.2 ⟨by omega, by omega⟩
    · rw [List.mem_singleton.1 hp]
      show (env a % env b).toNat < Γ.bound a
      unfold Below at ha
      omega

/-- The facts after a statement that did not fail. -/
def Facts.step (Γ : Facts) : Stmt → Facts
  | .check p x => (x, p) :: Γ
  | .op dst o a b => (infer Γ o a b).map (dst, ·) ++ Γ.filter (·.1 != dst)

theorem Facts.step_sound {Γ : Facts} {env env' : Env} (h : Γ.Hold env) {s : Stmt}
    (hr : s.run env = some env') : (Γ.step s).Hold env' := by
  cases s with
  | check p x =>
    simp only [Stmt.run] at hr
    split at hr
    · next hp =>
      cases hr
      intro f hf
      rcases List.mem_cons.1 hf with rfl | hf
      · exact hp
      · exact h f hf
    · cases hr
  | op dst o a b =>
    simp only [Stmt.run, Option.some.injEq] at hr
    subst hr
    intro f hf
    rcases List.mem_append.1 hf with hf | hf
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hf
      show p.holds (Env.set env dst _ dst)
      simp only [Env.set, if_true]
      exact infer_sound h o a b p hp
    · obtain ⟨hf, hne⟩ := List.mem_filter.1 hf
      have hne : f.1 ≠ dst := by simpa using hne
      show f.2.holds (Env.set env dst _ f.1)
      simp only [Env.set, hne, if_false]
      exact h f hf

/-! ## Erasure -/

/-- Remove every check that the evidence at its place entails. -/
def erase (Γ : Facts) : List Stmt → List Stmt
  | [] => []
  | .check p x :: ss =>
    if Γ.entails x p then erase Γ ss else .check p x :: erase ((x, p) :: Γ) ss
  | .op dst o a b :: ss => .op dst o a b :: erase (Γ.step (.op dst o a b)) ss

/-- **Erasure is safe where the evidence holds**: in every environment that satisfies `Γ`, the
erased program rejects exactly when the program does, and otherwise ends in the same
environment. -/
theorem erase_run (Γ : Facts) (ss : List Stmt) (env : Env) (h : Γ.Hold env) :
    run env (erase Γ ss) = run env ss := by
  induction ss generalizing Γ env with
  | nil => rfl
  | cons s ss ih =>
    cases s with
    | check p x =>
      unfold erase
      split
      · next he =>
        have hp : p.holds (env x) := Facts.entails_sound h he
        rw [ih Γ env h]
        simp only [run, Stmt.run, hp, if_true, Option.some_bind]
      · simp only [run, Stmt.run]
        split
        · next hp =>
          simp only [Option.some_bind]
          exact ih _ env (Facts.step_sound (s := .check p x) h (by simp only [Stmt.run, hp, if_true]))
        · rfl
    | op dst o a b =>
      simp only [erase, run, Stmt.run, Option.some_bind]
      exact ih _ _ (Facts.step_sound (s := .op dst o a b) h rfl)

/-- **With no evidence assumed, erasure is safe on every input.** -/
theorem erase_nil_run (ss : List Stmt) (env : Env) : run env (erase [] ss) = run env ss :=
  erase_run [] ss env (Facts.hold_nil env)

/-- **The entailment is not complete**: `r := a % a` is `0` whatever `a` is, so the check
`r < 1` never fails, and `erase` keeps it. -/
theorem erase_incomplete :
    erase [] [.op "r" .rem "a" "a", .check (.below 1) "r"] =
        [.op "r" .rem "a" "a", .check (.below 1) "r"] ∧
      ∀ env, run env [.op "r" .rem "a" "a", .check (.below 1) "r"] =
        run env [.op "r" .rem "a" "a"] := by
  refine ⟨by decide +kernel, fun env => ?_⟩
  simp [run, Stmt.run, Pred.holds, Env.set, Op.apply]
  decide

/-! ## A program without checks cannot replace a program that rejects -/

/-- The program has no check. -/
def checkFree : List Stmt → Bool
  | [] => true
  | .check _ _ :: _ => false
  | .op _ _ _ _ :: ss => checkFree ss

/-- A program with no check accepts every input. -/
theorem checkFree_run {ss : List Stmt} (h : checkFree ss = true) (env : Env) :
    (run env ss).isSome = true := by
  induction ss generalizing env with
  | nil => rfl
  | cons s ss ih =>
    cases s with
    | check p x => cases h
    | op dst o a b => exact ih h _

/-- **A program without checks differs from any program on every input that the program
rejects**, wherever the failing check is. -/
theorem checkFree_ne_of_rejects {ss' : List Stmt} (h : checkFree ss' = true) {ss : List Stmt}
    {env : Env} (hr : run env ss = none) : run env ss' ≠ run env ss := by
  have hs := checkFree_run h env
  intro heq
  rw [heq, hr] at hs
  cases hs

/-- **A program without checks differs from a program that begins with a check, on every input
that violates the check.** -/
theorem boundary_check_needed {ss' : List Stmt} (h : checkFree ss' = true) (p : Pred) (x : String)
    (ss : List Stmt) (env : Env) (hv : ¬ p.holds (env x)) :
    run env ss' ≠ run env (.check p x :: ss) := by
  have hs := checkFree_run h env
  intro heq
  rw [heq] at hs
  simp only [run, Stmt.run, hv, if_false, Option.none_bind] at hs
  cases hs

/-- **No program without checks equals a program that validates its input**, unless the property
validated is a bound of `2^32` or more, which every word satisfies. -/
theorem no_checkFree_equal {ss' : List Stmt} (h : checkFree ss' = true) (p : Pred) (x : String)
    (ss : List Stmt) (hp : ∀ n, p = .below n → n < 2 ^ 32) :
    ∃ env, run env ss' ≠ run env (.check p x :: ss) := by
  obtain ⟨v, hv⟩ := Pred.violated p hp
  exact ⟨fun _ => v, boundary_check_needed h p x ss _ hv⟩

end RefinedValues
