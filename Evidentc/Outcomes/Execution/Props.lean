import Evidentc.Outcomes.Execution.Lang

/-!
# Properties of the semantics: fuel, policies, and the separate execution properties

* The semantics is a function, so it is deterministic. It is monotone in the fuel: a result
  other than `fuel` stays the same with more fuel (`exec_mono`, `run_mono`).
* Policy independence: where the strict semantics has no abnormal event, every policy gives
  the same result (`exec_policy`, `run_policy`). A policy is consulted only at an event, so a
  run without events does not depend on how a target treats one.
* The execution properties, kept apart:
  - `Safe p pre`: from every input that meets `pre`, no fuel gives an abnormal event;
  - `Terminates p pre`: from every such input some fuel gives a result other than `fuel`;
  - `FuelBound p pre B`: from every such input every fuel at least `B` gives a result other
    than `fuel` (a uniform resource bound; it implies `Terminates`, `terminates_of_fuelBound`);
  - `Diverges p inp`: every fuel gives `fuel`.
  Safety says nothing of termination and the bound nothing of safety; the controls that show
  programs with one and not the other are not in this library; they are in
  failure-execution-kernels, retained in kamiazya/takakazu-retained.
-/

namespace Evidentc.Outcomes.Execution

open Evidentc Evidentc.Outcomes

/-! ## Policy independence -/

theorem Ex.eval_strict (p : Policy) (st : State) :
    ∀ (e : Ex) (v : U32), e.eval Policy.strict st = .ok v → e.eval p st = .ok v
  | .var x, v, h => by
    simp only [Ex.eval, Policy.strict] at h ⊢
    cases hx : look st.vars x <;> simp_all
  | .lit _, v, h => h
  | .add a b, v, h | .sub a b, v, h => by
    simp only [Ex.eval, bind, Except.bind, pure, Except.pure] at h ⊢
    cases ha : a.eval Policy.strict st <;> simp only [ha, reduceCtorEq] at h
    cases hb : b.eval Policy.strict st <;> simp only [hb, reduceCtorEq] at h
    simp [Ex.eval_strict p st a _ ha, Ex.eval_strict p st b _ hb, h]
  | .addC a b, v, h => by
    simp only [Ex.eval, bind, Except.bind, pure, Except.pure] at h ⊢
    cases ha : a.eval Policy.strict st <;> simp only [ha, reduceCtorEq] at h
    cases hb : b.eval Policy.strict st <;> simp only [hb, reduceCtorEq] at h
    simp only [Ex.eval_strict p st a _ ha, Ex.eval_strict p st b _ hb]
    split at h
    · simp_all
    · simp [Policy.strict, throw, throwThe, MonadExceptOf.throw] at h
  | .div a b, v, h => by
    simp only [Ex.eval, bind, Except.bind, pure, Except.pure] at h ⊢
    cases ha : a.eval Policy.strict st <;> simp only [ha, reduceCtorEq] at h
    cases hb : b.eval Policy.strict st <;> simp only [hb, reduceCtorEq] at h
    simp only [Ex.eval_strict p st a _ ha, Ex.eval_strict p st b _ hb]
    split at h
    · simp [Policy.strict, throw, throwThe, MonadExceptOf.throw] at h
    · simp_all
  | .load arr i, v, h => by
    simp only [Ex.eval, bind, Except.bind, pure, Except.pure] at h ⊢
    cases hi : i.eval Policy.strict st with
    | error e => simp only [hi, reduceCtorEq] at h
    | ok k =>
      simp only [hi] at h
      simp only [Ex.eval_strict p st i _ hi]
      cases hl : look st.arrs arr with
      | none => simp [hl, throw, throwThe, MonadExceptOf.throw] at h
      | some a =>
        simp only [hl] at h ⊢
        cases hk : Oob.load Policy.strict.oob a k with
        | none => simp [hk, throw, throwThe, MonadExceptOf.throw] at h
        | some w =>
          have hlt : k.toNat < a.length := by
            rcases Nat.lt_or_ge k.toNat a.length with hlt | hge
            · exact hlt
            · simp [Policy.strict, Oob.load, Nat.not_lt.2 hge, Oob.trap] at hk
          rw [Oob.load_of_lt p.oob Policy.strict.oob hlt, hk]
          simpa [hk] using h
  | .len arr, v, h => h
  | .select op a b t f, v, h => by
    simp only [Ex.eval, bind, Except.bind, pure, Except.pure] at h ⊢
    cases ha : a.eval Policy.strict st <;> simp only [ha, reduceCtorEq] at h
    cases hb : b.eval Policy.strict st <;> simp only [hb, reduceCtorEq] at h
    cases ht : t.eval Policy.strict st <;> simp only [ht, reduceCtorEq] at h
    cases hf : f.eval Policy.strict st <;> simp only [hf, reduceCtorEq] at h
    simp [Ex.eval_strict p st a _ ha, Ex.eval_strict p st b _ hb, Ex.eval_strict p st t _ ht,
      Ex.eval_strict p st f _ hf, h]
  | .ite op a b t f, v, h => by
    simp only [Ex.eval, bind, Except.bind] at h ⊢
    cases ha : a.eval Policy.strict st <;> simp only [ha, reduceCtorEq] at h
    cases hb : b.eval Policy.strict st <;> simp only [hb, reduceCtorEq] at h
    simp only [Ex.eval_strict p st a _ ha, Ex.eval_strict p st b _ hb]
    split at h
    · simp_all [Ex.eval_strict p st t _ h]
    · simp_all [Ex.eval_strict p st f _ h]

theorem Ex.evalAll_strict (p : Policy) (st : State) :
    ∀ (es : List Ex) (vs : List U32), Ex.evalAll Policy.strict st es = .ok vs →
      Ex.evalAll p st es = .ok vs
  | [], _, h => h
  | e :: es, vs, h => by
    simp only [Ex.evalAll, bind, Except.bind, pure, Except.pure] at h ⊢
    cases he : e.eval Policy.strict st <;> simp only [he, reduceCtorEq] at h
    cases hs : Ex.evalAll Policy.strict st es <;> simp only [hs, reduceCtorEq] at h
    simp [Ex.eval_strict p st e _ he, Ex.evalAll_strict p st es _ hs, h]

theorem Next.of_strict {α : Type} {es ep : Except Abn α} {ks kp : α → Next}
    (he : ∀ v, es = .ok v → ep = .ok v)
    (hk : ∀ v, (∀ a, ks v ≠ .done (.abn a)) → kp v = ks v)
    (h : ∀ a, Next.of es ks ≠ .done (.abn a)) : Next.of ep kp = Next.of es ks := by
  cases hs : es with
  | error a => simp [hs, Next.of] at h
  | ok v =>
    rw [he v hs]
    simp only [Next.of]
    simp only [hs, Next.of] at h
    exact hk v h

/-- One statement without an abnormal event in the strict semantics steps the same way under
every policy. -/
theorem step_policy (p : Policy) (st : State) (s : St) (ss : List St)
    (h : ∀ a, step Policy.strict st s ss ≠ .done (.abn a)) :
    step p st s ss = step Policy.strict st s ss := by
  have ev := Ex.eval_strict p st
  cases s with
  | set x e => exact Next.of_strict (ev e) (fun _ _ => rfl) h
  | store arr i e =>
    refine Next.of_strict (ev i) (fun k hk => Next.of_strict (ev e) (fun v hv => ?_) hk) h
    cases hl : look st.arrs arr with
    | none => rfl
    | some a =>
      simp only [hl] at hv ⊢
      cases hs : (Policy.strict.oob).store a k v with
      | none => simp [hs] at hv
      | some a' =>
        have hlt : k.toNat < a.length := by
          rcases Nat.lt_or_ge k.toNat a.length with hlt | hge
          · exact hlt
          · simp [Policy.strict, Oob.store, Nat.not_lt.2 hge, Oob.trap] at hs
        rw [Oob.store_of_lt p.oob Policy.strict.oob hlt, hs]
  | cond op a b th el =>
    exact Next.of_strict (ev a) (fun _ hx => Next.of_strict (ev b) (fun _ _ => rfl) hx) h
  | fail name ps => exact Next.of_strict (Ex.evalAll_strict p st ps) (fun _ _ => rfl) h
  | abort => rfl
  | loop i k m body => cases m <;> rfl
  | budget op a b m name body =>
    exact Next.of_strict (ev a) (fun _ hx => Next.of_strict (ev b) (fun _ _ => rfl) hx) h
  | whileLoop op a b body =>
    exact Next.of_strict (ev a) (fun _ hx => Next.of_strict (ev b) (fun _ _ => rfl) hx) h

/-- Where the strict run has no abnormal event, every policy gives the same result. -/
theorem exec_policy (p : Policy) :
    ∀ (n : Nat) (st : State) (ss : List St), (∀ a, exec Policy.strict n st ss ≠ .abn a) →
      exec p n st ss = exec Policy.strict n st ss
  | 0, _, _, _ => rfl
  | _ + 1, _, [], _ => rfl
  | n + 1, st, s :: ss, h => by
    simp only [exec] at h ⊢
    cases hs : step Policy.strict st s ss with
    | done r =>
      rw [hs] at h
      rw [step_policy p st s ss (by rw [hs]; intro a ha; cases ha; exact h a rfl), hs]
    | go st' l =>
      rw [hs] at h
      rw [step_policy p st s ss (by rw [hs]; intro a ha; cases ha), hs]
      exact exec_policy p n st' l h

/-! ## Fuel -/

theorem exec_mono_succ (p : Policy) :
    ∀ (n : Nat) (st : State) (ss : List St), exec p n st ss ≠ .fuel →
      exec p (n + 1) st ss = exec p n st ss
  | 0, _, _, h => absurd rfl h
  | _ + 1, _, [], _ => rfl
  | n + 1, st, s :: ss, h => by
    simp only [exec] at h ⊢
    cases hs : step p st s ss with
    | done r => rfl
    | go st' l =>
      rw [hs] at h
      exact exec_mono_succ p n st' l h

/-- A result other than `fuel` does not change with more fuel. -/
theorem exec_mono (p : Policy) (st : State) (ss : List St) {n m : Nat} (hnm : n ≤ m)
    (h : exec p n st ss ≠ .fuel) : exec p m st ss = exec p n st ss := by
  induction m with
  | zero => rw [Nat.le_zero.1 hnm]
  | succ m ih =>
    rcases Nat.lt_or_eq_of_le hnm with hlt | heq
    · have ih' := ih (Nat.le_of_lt_succ hlt)
      rw [exec_mono_succ p m st ss (by rw [ih']; exact h), ih']
    · rw [heq]

/-! ## Programs -/

theorem run_eq (pol : Policy) (n : Nat) (p : Program) (inp : Input) :
    p.run pol n inp =
      match exec pol n (p.init inp) p.body with
      | .ok (.next st) => match p.result.eval pol st with
        | .ok v => .ok (.ok v)
        | .error a => .abn a
      | .ok (.exit o) => .ok o
      | .abn a => .abn a
      | .fuel => .fuel := rfl

theorem run_policy (pol : Policy) (n : Nat) (p : Program) (inp : Input)
    (h : ∀ a, p.run Policy.strict n inp ≠ .abn a) :
    p.run pol n inp = p.run Policy.strict n inp := by
  have hx : ∀ a, exec Policy.strict n (p.init inp) p.body ≠ .abn a := by
    intro a ha
    exact h a (by rw [run_eq, ha])
  rw [run_eq, run_eq, exec_policy pol n _ _ hx]
  cases hr : exec Policy.strict n (p.init inp) p.body with
  | ok f =>
    cases f with
    | exit o => rfl
    | next st =>
      cases hv : p.result.eval Policy.strict st with
      | error a => exact absurd (by rw [run_eq, hr]; simp only [hv]) (h a)
      | ok v => simp only [Ex.eval_strict pol st _ v hv, hv]
  | abn a => rfl
  | fuel => rfl

theorem run_ne_fuel_iff (pol : Policy) (n : Nat) (p : Program) (inp : Input) :
    p.run pol n inp ≠ .fuel ↔ exec pol n (p.init inp) p.body ≠ .fuel := by
  rw [run_eq]
  cases exec pol n (p.init inp) p.body with
  | ok f =>
    cases f with
    | next st => cases hv : Ex.eval pol st p.result <;> simp [hv]
    | exit o => simp
  | abn a => simp
  | fuel => simp

theorem run_mono (pol : Policy) (p : Program) (inp : Input) {n m : Nat} (hnm : n ≤ m)
    (h : p.run pol n inp ≠ .fuel) : p.run pol m inp = p.run pol n inp := by
  rw [run_eq, run_eq, exec_mono pol _ _ hnm ((run_ne_fuel_iff pol n p inp).1 h)]

/-! ## The execution properties -/

/-- No abnormal event from any input that meets `pre`, for any fuel. -/
def Safe (p : Program) (pre : Input → Prop) : Prop :=
  ∀ inp, pre inp → ∀ n a, p.run Policy.strict n inp ≠ .abn a

/-- Some fuel gives a result other than `fuel`, from every input that meets `pre`. -/
def Terminates (p : Program) (pre : Input → Prop) : Prop :=
  ∀ inp, pre inp → ∃ n, p.run Policy.strict n inp ≠ .fuel

/-- Every fuel at least `B` gives a result other than `fuel`, from every input that meets `pre`. -/
def FuelBound (p : Program) (pre : Input → Prop) (B : Nat) : Prop :=
  ∀ inp, pre inp → ∀ n, B ≤ n → p.run Policy.strict n inp ≠ .fuel

/-- Every fuel gives `fuel`. -/
def Diverges (p : Program) (inp : Input) : Prop :=
  ∀ n, p.run Policy.strict n inp = .fuel

theorem terminates_of_fuelBound {p : Program} {pre : Input → Prop} {B : Nat}
    (h : FuelBound p pre B) : Terminates p pre :=
  fun inp hp => ⟨B, h inp hp B (Nat.le_refl B)⟩

theorem not_terminates_of_diverges {p : Program} {pre : Input → Prop} {inp : Input}
    (hp : pre inp) (h : Diverges p inp) : ¬ Terminates p pre := by
  intro ht
  obtain ⟨n, hn⟩ := ht inp hp
  exact hn (h n)

/-- A safe program that stops within the bound returns an outcome, the same under every policy
and every fuel at least the bound. -/
theorem returns_of_safe {p : Program} {pre : Input → Prop} {B : Nat} (hs : Safe p pre)
    (hb : FuelBound p pre B) (inp : Input) (hp : pre inp) :
    ∃ o, ∀ pol n, B ≤ n → p.run pol n inp = .ok o := by
  cases hr : p.run Policy.strict B inp with
  | ok o =>
    refine ⟨o, fun pol n hn => ?_⟩
    have hne : p.run Policy.strict B inp ≠ .fuel := by rw [hr]; simp
    rw [run_policy pol n p inp (hs inp hp n), run_mono _ p inp hn hne, hr]
  | abn a => exact absurd hr (hs inp hp B a)
  | fuel => exact absurd hr (hb inp hp B (Nat.le_refl B))

end Evidentc.Outcomes.Execution
