import Evidentc.Outcomes.Execution.Facts

/-!
# The analysis of statements, and its soundness

`ana F ss` runs over the statements with the facts `F` known before them. It returns `none`
when it rejects, and otherwise a `Post`: `some P`, the facts known after the statements, or
`none` when no execution reaches their end (after a `fail`, which exits). Per statement
(`anaSt`):

* `set x e`: `e` is safe; after it, `x` is initialized and the facts about `x` are dropped;
* `store a i e`: `i` and `e` are safe and `i` is in range of `a`;
* `cond op a b th el`: the comparison is safe; each branch is analysed with what it learns;
  after it, the facts known after both branches (`join`; a branch that does not reach its end
  does not count);
* `fail name ps`: the payload is safe; nothing after it is reached;
* `abort`: rejected;
* `loop i k m body`: the counter does not wrap (`k + m ≤ 2^32`) and the body does not assign
  it; the body is analysed with the facts that no assignment of the body or of the counter can
  invalidate, and with `i < k + m`; after it, those facts;
* `budget` and `whileLoop`: the comparison is safe under the facts that the body cannot
  invalidate; the body is analysed with what the comparison learns when it holds; after it,
  what it learns when it fails.

The analysis checks safety only. It accepts `whileLoop`, which may not terminate:
termination and the fuel bound are a separate analysis (`Evidentc.Outcomes.Execution.Bound`).

`exec_sound`: when `ana F ss` accepts and the state meets `F`, no fuel gives an abnormal event,
and when the statements end, the state meets the facts after them. `run_safe` lifts this to
programs: `Program.safeUnder pre p` accepts the body and the result expression under the host
precondition `pre`.
-/

namespace Evidentc.Outcomes.Execution

open Evidentc Evidentc.Outcomes

mutual
/-- The variables that a statement assigns, loop counters included. -/
def St.assigns : St → List String
  | .set x _ => [x]
  | .store _ _ _ | .fail _ _ | .abort => []
  | .cond _ _ _ th el => assignsL th ++ assignsL el
  | .loop i _ _ body => i :: assignsL body
  | .budget _ _ _ _ _ body => assignsL body
  | .whileLoop _ _ _ body => assignsL body

def assignsL : List St → List String
  | [] => []
  | s :: ss => s.assigns ++ assignsL ss
end

/-- The facts after statements: `some P`, or `none` when their end is not reached. -/
abbrev Post := Option (List Fact)

/-- The facts after an `if`: those after both branches, or after the one that reaches its end. -/
def join : Post → Post → Post
  | some P, some Q => some (P.filter (Q.contains ·))
  | none, q => q
  | p, none => p

/-- The facts of the loop body: those no assignment of the body or of the counter invalidates,
the counter initialized and below `k + m`. -/
def loopFacts (F : List Fact) (i : String) (bound : Nat) (body : List St) : List Fact :=
  .ltNat i bound :: .init i :: kill F (i :: assignsL body)

mutual
def anaSt : List Fact → St → Option Post
  | F, .set x e => if safeE F e then some (some (.init x :: kill F [x])) else none
  | F, .store a i e => if safeE F i && safeE F e && inRange F a i then some (some F) else none
  | F, .cond op a b th el =>
    if safeE F a && safeE F b then
      match ana (learn F op a b true) th, ana (learn F op a b false) el with
      | some p, some q => some (join p q)
      | _, _ => none
    else none
  | F, .fail _ ps => if ps.all (safeE F) then some none else none
  | _, .abort => none
  | F, .loop i k m body =>
    if k + m ≤ 2 ^ 32 ∧ i ∉ assignsL body then
      match ana (.ltNat i (k + m) :: .init i :: kill F (i :: assignsL body)) body with
      | some _ => some (some (kill F (i :: assignsL body)))
      | none => none
    else none
  | F, .budget op a b _ _ body | F, .whileLoop op a b body =>
    if safeE (kill F (assignsL body)) a && safeE (kill F (assignsL body)) b then
      match ana (learn (kill F (assignsL body)) op a b true) body with
      | some _ => some (some (learn (kill F (assignsL body)) op a b false))
      | none => none
    else none

def ana : List Fact → List St → Option Post
  | F, [] => some (some F)
  | F, s :: ss => match anaSt F s with
    | some (some F') => ana F' ss
    | some none => some none
    | none => none
end

/-- `r'` has at least the facts of `r`, or its end is not reached. -/
def PostLe (r r' : Post) : Prop := ∀ Q, r' = some Q → ∃ P, r = some P ∧ Sub P Q

theorem PostLe.refl (r : Post) : PostLe r r := fun Q h => ⟨Q, h, Sub.refl Q⟩

theorem PostLe.none (r : Post) : PostLe r none := fun _ h => by cases h

theorem PostLe.trans {r r' r'' : Post} (h1 : PostLe r r') (h2 : PostLe r' r'') : PostLe r r'' := by
  intro Q hQ
  obtain ⟨P', hP', hs'⟩ := h2 Q hQ
  obtain ⟨P, hP, hs⟩ := h1 P' hP'
  exact ⟨P, hP, Sub.trans hs hs'⟩

theorem join_mono {p q p' q' : Post} (hp : PostLe p p') (hq : PostLe q q') :
    PostLe (join p q) (join p' q') := by
  intro J hJ
  cases p' with
  | none =>
    cases q' with
    | none => cases hJ
    | some Q' =>
      simp only [join, Option.some.injEq] at hJ
      subst hJ
      obtain ⟨Q, hQ, hs⟩ := hq Q' rfl
      subst hQ
      cases p with
      | none => exact ⟨Q, rfl, hs⟩
      | some P => exact ⟨_, rfl, fun f hf => hs f (List.contains_iff_mem.1 (List.mem_filter.1 hf).2)⟩
  | some P' =>
    obtain ⟨P, hP, hsp⟩ := hp P' rfl
    subst hP
    cases q' with
    | none =>
      simp only [join, Option.some.injEq] at hJ
      subst hJ
      cases q with
      | none => exact ⟨P, rfl, hsp⟩
      | some Q => exact ⟨_, rfl, fun f hf => hsp f (List.mem_filter.1 hf).1⟩
    | some Q' =>
      simp only [join, Option.some.injEq] at hJ
      subst hJ
      obtain ⟨Q, hQ, hsq⟩ := hq Q' rfl
      subst hQ
      refine ⟨_, rfl, fun f hf => ?_⟩
      have hm := List.mem_filter.1 hf
      refine List.mem_filter.2 ⟨hsp f hm.1, ?_⟩
      exact List.contains_iff_mem.2 (hsq f (List.contains_iff_mem.1 (by simpa using hm.2)))

theorem join_left {P : List Fact} {q : Post} {J : List Fact} (h : join (some P) q = some J) :
    Sub J P := by
  cases q with
  | none => simp only [join, Option.some.injEq] at h; subst h; exact Sub.refl _
  | some Q =>
    simp only [join, Option.some.injEq] at h
    subst h
    exact fun f hf => (List.mem_filter.1 hf).1

theorem join_right {p : Post} {Q : List Fact} {J : List Fact} (h : join p (some Q) = some J) :
    Sub J Q := by
  cases p with
  | none => simp only [join, Option.some.injEq] at h; subst h; exact Sub.refl _
  | some P =>
    simp only [join, Option.some.injEq] at h
    subst h
    exact fun f hf => List.contains_iff_mem.1 (by simpa using (List.mem_filter.1 hf).2)

/-! ## Unfolding -/

theorem ana_nil (F : List Fact) : ana F [] = some (some F) := by simp [ana]

theorem ana_cons (F : List Fact) (s : St) (ss : List St) :
    ana F (s :: ss) = match anaSt F s with
      | some (some F') => ana F' ss
      | some none => some none
      | none => none := by
  simp [ana]

theorem ana_cons_inv {F : List Fact} {s : St} {ss : List St} {r : Post}
    (h : ana F (s :: ss) = some r) :
    (∃ F', anaSt F s = some (some F') ∧ ana F' ss = some r) ∨ (anaSt F s = some none ∧ r = none) := by
  rw [ana_cons] at h
  cases hs : anaSt F s with
  | none => simp [hs] at h
  | some p =>
    cases p with
    | none => simp only [hs, Option.some.injEq] at h; exact Or.inr ⟨rfl, h.symm⟩
    | some F' => simp only [hs] at h; exact Or.inl ⟨F', rfl, h⟩

theorem ana_append (F : List Fact) (l₁ l₂ : List St) :
    ana F (l₁ ++ l₂) = match ana F l₁ with
      | some (some P) => ana P l₂
      | some none => some none
      | none => none := by
  induction l₁ generalizing F with
  | nil => simp [ana_nil]
  | cons s l₁ ih =>
    simp only [List.cons_append, ana_cons]
    cases anaSt F s with
    | none => rfl
    | some p =>
      cases p with
      | none => rfl
      | some F' => exact ih F'

theorem anaSt_set {F : List Fact} {x : String} {e : Ex} {r : Post} (h : anaSt F (.set x e) = some r) :
    safeE F e = true ∧ r = some (.init x :: kill F [x]) := by
  simp only [anaSt] at h
  split at h
  · next he => simp only [Option.some.injEq] at h; exact ⟨he, h.symm⟩
  · cases h

theorem anaSt_store {F : List Fact} {a : String} {i e : Ex} {r : Post}
    (h : anaSt F (.store a i e) = some r) :
    safeE F i = true ∧ safeE F e = true ∧ inRange F a i = true ∧ r = some F := by
  simp only [anaSt] at h
  split at h
  · next he =>
    simp only [Bool.and_eq_true] at he
    simp only [Option.some.injEq] at h
    exact ⟨he.1.1, he.1.2, he.2, h.symm⟩
  · cases h

theorem anaSt_cond {F : List Fact} {op : Ir.CmpOp} {a b : Ex} {th el : List St} {r : Post}
    (h : anaSt F (.cond op a b th el) = some r) :
    safeE F a = true ∧ safeE F b = true ∧ ∃ p q, ana (learn F op a b true) th = some p ∧
      ana (learn F op a b false) el = some q ∧ r = join p q := by
  simp only [anaSt] at h
  split at h
  · next he =>
    simp only [Bool.and_eq_true] at he
    refine ⟨he.1, he.2, ?_⟩
    cases hp : ana (learn F op a b true) th <;> cases hq : ana (learn F op a b false) el <;>
      simp only [hp, hq, reduceCtorEq, Option.some.injEq] at h
    exact ⟨_, _, rfl, rfl, h.symm⟩
  · cases h

theorem anaSt_fail {F : List Fact} {n : String} {ps : List Ex} {r : Post}
    (h : anaSt F (.fail n ps) = some r) : ps.all (safeE F) = true ∧ r = none := by
  simp only [anaSt] at h
  split at h
  · next he => simp only [Option.some.injEq] at h; exact ⟨he, h.symm⟩
  · cases h

theorem anaSt_loop {F : List Fact} {i : String} {k m : Nat} {body : List St} {r : Post}
    (h : anaSt F (.loop i k m body) = some r) :
    k + m ≤ 2 ^ 32 ∧ i ∉ assignsL body ∧ (∃ pb, ana (loopFacts F i (k + m) body) body = some pb) ∧
      r = some (kill F (i :: assignsL body)) := by
  simp only [anaSt] at h
  split at h
  · next hc =>
    cases hb : ana (.ltNat i (k + m) :: .init i :: kill F (i :: assignsL body)) body <;>
      simp only [hb, reduceCtorEq, Option.some.injEq] at h
    exact ⟨hc.1, hc.2, ⟨_, hb⟩, h.symm⟩
  · cases h

theorem anaSt_loop_of {F : List Fact} {i : String} {k m : Nat} {body : List St} {pb : Post}
    (hk : k + m ≤ 2 ^ 32) (hi : i ∉ assignsL body) (hb : ana (loopFacts F i (k + m) body) body = some pb) :
    anaSt F (.loop i k m body) = some (some (kill F (i :: assignsL body))) := by
  simp only [anaSt, loopFacts] at hb ⊢
  rw [if_pos ⟨hk, hi⟩, hb]

/-- `budget` and `whileLoop` are analysed alike. -/
theorem anaSt_guarded {F : List Fact} {s : St} {op : Ir.CmpOp} {a b : Ex} {body : List St}
    {r : Post}
    (hs : s = .whileLoop op a b body ∨ ∃ m n, s = .budget op a b m n body)
    (h : anaSt F s = some r) :
    safeE (kill F (assignsL body)) a = true ∧ safeE (kill F (assignsL body)) b = true ∧
      (∃ pb, ana (learn (kill F (assignsL body)) op a b true) body = some pb) ∧
      r = some (learn (kill F (assignsL body)) op a b false) := by
  rcases hs with rfl | ⟨m, n, rfl⟩ <;> simp only [anaSt] at h <;> split at h <;>
    (try cases h) <;>
    next he =>
      simp only [Bool.and_eq_true] at he
      cases hb : ana (learn (kill F (assignsL body)) op a b true) body <;>
        simp only [hb, reduceCtorEq, Option.some.injEq] at h
      exact ⟨he.1, he.2, ⟨_, by first | exact hb | rfl⟩, h.symm⟩

theorem anaSt_guarded_of {F : List Fact} {s : St} {op : Ir.CmpOp} {a b : Ex} {body : List St}
    {pb : Post}
    (hs : s = .whileLoop op a b body ∨ ∃ m n, s = .budget op a b m n body)
    (ha : safeE (kill F (assignsL body)) a = true) (hb' : safeE (kill F (assignsL body)) b = true)
    (hb : ana (learn (kill F (assignsL body)) op a b true) body = some pb) :
    anaSt F s = some (some (learn (kill F (assignsL body)) op a b false)) := by
  rcases hs with rfl | ⟨m, n, rfl⟩ <;> simp only [anaSt, ha, hb', Bool.and_self, if_true, hb]

/-! ## Monotonicity and what statements keep -/

mutual
/-- More facts before a statement: still accepted, with at least as many facts after it. -/
theorem anaSt_mono : ∀ (s : St) {F G : List Fact} {r : Post}, Sub F G → anaSt F s = some r →
    ∃ r', anaSt G s = some r' ∧ PostLe r r'
  | .set x e, F, G, r, hs, h => by
    obtain ⟨he, rfl⟩ := anaSt_set h
    refine ⟨some (.init x :: kill G [x]), by simp [anaSt, safeE_mono e hs he], fun Q hQ => ?_⟩
    simp only [Option.some.injEq] at hQ
    subst hQ
    refine ⟨_, rfl, fun f hf => ?_⟩
    rcases List.mem_cons.1 hf with rfl | hf
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (kill_mono _ hs f hf)
  | .store arr i e, F, G, r, hs, h => by
    obtain ⟨hi, he, hr, rfl⟩ := anaSt_store h
    refine ⟨some G, ?_, fun Q hQ => ?_⟩
    · simp only [anaSt, safeE_mono i hs hi, safeE_mono e hs he, inRange_mono hs arr i hr,
        Bool.and_self, if_true]
    · simp only [Option.some.injEq] at hQ
      subst hQ
      exact ⟨F, rfl, hs⟩
  | .cond op a b th el, F, G, r, hs, h => by
    obtain ⟨ha, hb, p, q, hp, hq, rfl⟩ := anaSt_cond h
    obtain ⟨p', hp', hpp⟩ := ana_mono th (learn_mono op a b true hs) hp
    obtain ⟨q', hq', hqq⟩ := ana_mono el (learn_mono op a b false hs) hq
    refine ⟨join p' q', ?_, join_mono hpp hqq⟩
    simp only [anaSt, safeE_mono a hs ha, safeE_mono b hs hb, Bool.and_self, if_true, hp', hq']
  | .fail n ps, F, G, r, hs, h => by
    obtain ⟨hp, rfl⟩ := anaSt_fail h
    refine ⟨none, ?_, PostLe.none _⟩
    have : ps.all (safeE G) = true := by
      simp only [List.all_eq_true] at hp ⊢
      exact fun e he => safeE_mono e hs (hp e he)
    simp only [anaSt, this, if_true]
  | .abort, _, _, _, _, h => by simp [anaSt] at h
  | .loop i k m body, F, G, r, hs, h => by
    obtain ⟨hk, hi, ⟨pb, hb⟩, rfl⟩ := anaSt_loop h
    have hsub : Sub (loopFacts F i (k + m) body) (loopFacts G i (k + m) body) := by
      intro f hf
      simp only [loopFacts, List.mem_cons] at hf ⊢
      rcases hf with h1 | h1 | h1
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (kill_mono _ hs f h1))
    obtain ⟨pb', hb', _⟩ := ana_mono body hsub hb
    refine ⟨_, anaSt_loop_of hk hi hb', fun Q hQ => ?_⟩
    simp only [Option.some.injEq] at hQ
    subst hQ
    exact ⟨_, rfl, kill_mono _ hs⟩
  | .budget op a b m n body, F, G, r, hs, h | .whileLoop op a b body, F, G, r, hs, h => by
    first
      | have hsh : St.budget op a b m n body = .whileLoop op a b body ∨
            ∃ m' n', St.budget op a b m n body = .budget op a b m' n' body := Or.inr ⟨m, n, rfl⟩
        obtain ⟨ha, hb, ⟨pb, hpb⟩, rfl⟩ := anaSt_guarded hsh h
        have hk := kill_mono (assignsL body) hs
        obtain ⟨pb', hpb', _⟩ := ana_mono body (learn_mono op a b true hk) hpb
        refine ⟨_, anaSt_guarded_of hsh (safeE_mono a hk ha) (safeE_mono b hk hb) hpb',
          fun Q hQ => ?_⟩
        simp only [Option.some.injEq] at hQ
        subst hQ
        exact ⟨_, rfl, learn_mono op a b false hk⟩
      | have hsh : St.whileLoop op a b body = .whileLoop op a b body ∨
            ∃ m' n', St.whileLoop op a b body = .budget op a b m' n' body := Or.inl rfl
        obtain ⟨ha, hb, ⟨pb, hpb⟩, rfl⟩ := anaSt_guarded hsh h
        have hk := kill_mono (assignsL body) hs
        obtain ⟨pb', hpb', _⟩ := ana_mono body (learn_mono op a b true hk) hpb
        refine ⟨_, anaSt_guarded_of hsh (safeE_mono a hk ha) (safeE_mono b hk hb) hpb',
          fun Q hQ => ?_⟩
        simp only [Option.some.injEq] at hQ
        subst hQ
        exact ⟨_, rfl, learn_mono op a b false hk⟩

theorem ana_mono : ∀ (ss : List St) {F G : List Fact} {r : Post}, Sub F G → ana F ss = some r →
    ∃ r', ana G ss = some r' ∧ PostLe r r'
  | [], F, G, r, hs, h => by
    rw [ana_nil, Option.some.injEq] at h
    subst h
    refine ⟨some G, ana_nil G, fun Q hQ => ?_⟩
    simp only [Option.some.injEq] at hQ
    subst hQ
    exact ⟨F, rfl, hs⟩
  | s :: ss, F, G, r, hs, h => by
    rcases ana_cons_inv h with ⟨F', h1, h2⟩ | ⟨h1, rfl⟩
    · obtain ⟨r1, hr1, hle⟩ := anaSt_mono s hs h1
      cases r1 with
      | none => exact ⟨none, by rw [ana_cons, hr1], PostLe.none _⟩
      | some G' =>
        obtain ⟨P, hP, hsub⟩ := hle G' rfl
        simp only [Option.some.injEq] at hP
        subst hP
        obtain ⟨r', hr', hle'⟩ := ana_mono ss hsub h2
        exact ⟨r', by rw [ana_cons, hr1]; exact hr', hle'⟩
    · obtain ⟨r1, hr1, hle⟩ := anaSt_mono s hs h1
      cases r1 with
      | none => exact ⟨none, by rw [ana_cons, hr1], PostLe.none _⟩
      | some G' =>
        obtain ⟨P, hP, _⟩ := hle G' rfl
        cases hP
end

/-- The variables of `xs` that a fact does not depend on. -/
abbrev Indep (f : Fact) (xs : List String) : Prop := (xs.all fun x => !f.about x) = true

theorem indep_append {f : Fact} {xs ys : List String} :
    Indep f (xs ++ ys) ↔ Indep f xs ∧ Indep f ys := by
  simp [Indep, List.all_append]

mutual
/-- A fact that a statement's assignments cannot invalidate is still known after it. -/
theorem anaSt_keep : ∀ (s : St) {F P : List Fact} {f : Fact}, anaSt F s = some (some P) →
    f ∈ F → Indep f s.assigns → f ∈ P
  | .set x e, F, P, f, h, hf, hi => by
    obtain ⟨_, hr⟩ := anaSt_set h
    simp only [Option.some.injEq] at hr
    subst hr
    exact List.mem_cons_of_mem _ (mem_kill.2 ⟨hf, hi⟩)
  | .store _ _ _, F, P, f, h, hf, _ => by
    obtain ⟨_, _, _, hr⟩ := anaSt_store h
    simp only [Option.some.injEq] at hr
    subst hr
    exact hf
  | .cond op a b th el, F, P, f, h, hf, hi => by
    obtain ⟨_, _, p, q, hp, hq, hr⟩ := anaSt_cond h
    simp only [St.assigns] at hi
    have hi' := indep_append.1 hi
    have hfl : ∀ c, f ∈ learn F op a b c := fun c => learn_sub F op a b c f hf
    cases p with
    | none =>
      cases q with
      | none => cases hr
      | some Q =>
        simp only [join, Option.some.injEq] at hr
        subst hr
        exact ana_keep el hq (hfl false) hi'.2
    | some P1 =>
      have h1 := ana_keep th hp (hfl true) hi'.1
      cases q with
      | none =>
        simp only [join, Option.some.injEq] at hr
        subst hr
        exact h1
      | some Q =>
        simp only [join, Option.some.injEq] at hr
        subst hr
        exact List.mem_filter.2 ⟨h1, by simpa using ana_keep el hq (hfl false) hi'.2⟩
  | .fail _ _, F, P, f, h, _, _ => by
    obtain ⟨_, hr⟩ := anaSt_fail h
    cases hr
  | .abort, _, _, _, h, _, _ => by simp [anaSt] at h
  | .loop i k m body, F, P, f, h, hf, hi => by
    obtain ⟨_, _, _, hr⟩ := anaSt_loop h
    simp only [Option.some.injEq] at hr
    subst hr
    exact mem_kill.2 ⟨hf, hi⟩
  | .budget op a b m n body, F, P, f, h, hf, hi => by
    obtain ⟨_, _, _, hr⟩ := anaSt_guarded (Or.inr ⟨m, n, rfl⟩) h
    simp only [Option.some.injEq] at hr
    subst hr
    exact learn_sub _ op a b false f (mem_kill.2 ⟨hf, hi⟩)
  | .whileLoop op a b body, F, P, f, h, hf, hi => by
    obtain ⟨_, _, _, hr⟩ := anaSt_guarded (Or.inl rfl) h
    simp only [Option.some.injEq] at hr
    subst hr
    exact learn_sub _ op a b false f (mem_kill.2 ⟨hf, hi⟩)

theorem ana_keep : ∀ (ss : List St) {F P : List Fact} {f : Fact}, ana F ss = some (some P) →
    f ∈ F → Indep f (assignsL ss) → f ∈ P
  | [], F, P, f, h, hf, _ => by
    rw [ana_nil, Option.some.injEq, Option.some.injEq] at h
    subst h
    exact hf
  | s :: ss, F, P, f, h, hf, hi => by
    simp only [assignsL] at hi
    have hi' := indep_append.1 hi
    rcases ana_cons_inv h with ⟨F', h1, h2⟩ | ⟨_, hr⟩
    · exact ana_keep ss h2 (anaSt_keep s h1 hf hi'.1) hi'.2
    · cases hr
end

/-! ## Soundness -/

/-- One statement, from a state that meets the facts: either a final result that is neither
abnormal nor the end of the statements, or the next statements, accepted under facts that the
next state meets, with at least the facts after the original statements. -/
theorem step_sound {F : List Fact} {st : State} {s : St} {ss : List St} {r : Post}
    (h : ana F (s :: ss) = some r) (hinv : Inv F st) :
    (∃ res, step Policy.strict st s ss = .done res ∧ (∀ a, res ≠ .abn a) ∧
        ∀ st', res ≠ .ok (.next st')) ∨
      (∃ st' l G r', step Policy.strict st s ss = .go st' l ∧ Inv G st' ∧ ana G l = some r' ∧
        PostLe r r') := by
  rcases ana_cons_inv h with ⟨F', hs, hss⟩ | ⟨hs, rfl⟩
  · cases s with
    | set x e =>
      obtain ⟨he, hr⟩ := anaSt_set hs
      simp only [Option.some.injEq] at hr
      subst hr
      obtain ⟨v, hv⟩ := eval_sound e hinv he
      exact Or.inr ⟨_, _, _, r, by simp [step, hv, Next.of], inv_setVar hinv x v, hss,
        PostLe.refl r⟩
    | store arr i e =>
      obtain ⟨hi, he, hrg, hr⟩ := anaSt_store hs
      simp only [Option.some.injEq] at hr
      subst hr
      obtain ⟨k, hk⟩ := eval_sound i hinv hi
      obtain ⟨v, hv⟩ := eval_sound e hinv he
      obtain ⟨A, hA, hlt⟩ := inRange_sound hinv i k hrg hk
      refine Or.inr ⟨⟨st.vars, put st.arrs arr (A.set k.toNat v)⟩, ss, _, r, ?_,
        inv_store hinv hA (List.length_set ..), hss, PostLe.refl r⟩
      simp [step, hk, hv, Next.of, hA, Oob.store_eq _ hlt]
    | cond op a b th el =>
      obtain ⟨ha, hb, p, q, hp, hq, hr⟩ := anaSt_cond hs
      obtain ⟨x, hx⟩ := eval_sound a hinv ha
      obtain ⟨y, hy⟩ := eval_sound b hinv hb
      have hl := learn_sound hinv op a b x y hx hy
      suffices hsuf : ∃ r', ana (learn F op a b (op.apply x y))
          ((if op.apply x y then th else el) ++ ss) = some r' ∧ PostLe r r' by
        obtain ⟨r', h1, h2⟩ := hsuf
        exact Or.inr ⟨st, _, _, r', by simp [step, hx, hy, Next.of], hl, h1, h2⟩
      cases hc : op.apply x y
      · simp only [hc, if_false, Bool.false_eq_true]
        rw [ana_append, hq]
        cases q with
        | none => exact ⟨_, rfl, PostLe.none _⟩
        | some Q =>
          dsimp only
          have hsub := join_right (show join p (some Q) = some F' from hr.symm)
          obtain ⟨r', hr', hle⟩ := ana_mono ss hsub hss
          exact ⟨r', hr', hle⟩
      · simp only [hc, if_true]
        rw [ana_append, hp]
        cases p with
        | none => exact ⟨_, rfl, PostLe.none _⟩
        | some P =>
          dsimp only
          have hsub := join_left (show join (some P) q = some F' from hr.symm)
          obtain ⟨r', hr', hle⟩ := ana_mono ss hsub hss
          exact ⟨r', hr', hle⟩
    | fail n ps =>
      obtain ⟨_, hr⟩ := anaSt_fail hs
      cases hr
    | abort => simp [anaSt] at hs
    | loop i k m body =>
      obtain ⟨hk, hi, ⟨pb, hpb⟩, hr⟩ := anaSt_loop hs
      simp only [Option.some.injEq] at hr
      subst hr
      cases m with
      | zero =>
        exact Or.inr ⟨st, ss, _, r, rfl, Inv.mono (kill_sub _ _) hinv, hss, PostLe.refl r⟩
      | succ m =>
        have hk32 : k < 2 ^ 32 := by omega
        have hinvb : Inv (loopFacts F i (k + (m + 1)) body) (st.setVar i (BitVec.ofNat 32 k)) := by
          intro f hf
          simp only [loopFacts, List.mem_cons] at hf
          rcases hf with rfl | rfl | hf
          · exact ⟨_, look_cons_self _ _ _, by simp [Nat.mod_eq_of_lt hk32]⟩
          · exact ⟨_, look_cons_self _ _ _⟩
          · exact inv_kill_setVar hinv i _ _ f hf
        suffices hsuf : ∃ r', ana (loopFacts F i (k + (m + 1)) body)
            (body ++ .loop i (k + 1) m body :: ss) = some r' ∧ PostLe r r' by
          obtain ⟨r', h1, h2⟩ := hsuf
          exact Or.inr ⟨_, _, _, r', rfl, hinvb, h1, h2⟩
        rw [ana_append, hpb]
        cases pb with
        | none => exact ⟨_, rfl, PostLe.none _⟩
        | some Pb =>
          dsimp only
          have hsub : Sub (kill F (i :: assignsL body)) (kill Pb (i :: assignsL body)) := by
            intro f hf
            have hk' := mem_kill.1 hf
            refine mem_kill.2 ⟨ana_keep body hpb ?_ ?_, hk'.2⟩
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hf)
            · simp only [List.all_cons, Bool.and_eq_true] at hk'
              exact hk'.2.2
          have hsub2 : Sub (loopFacts F i (k + (m + 1)) body) (loopFacts Pb i (k + 1 + m) body) := by
            intro f hf
            simp only [loopFacts, List.mem_cons] at hf ⊢
            rcases hf with h1 | h1 | h1
            · exact Or.inl (by rw [h1]; congr 1; omega)
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr (hsub f h1))
          obtain ⟨pb', hpb', _⟩ := ana_mono body hsub2 hpb
          have hl := anaSt_loop_of (show k + 1 + m ≤ 2 ^ 32 by omega) hi hpb'
          obtain ⟨r', hr', hle⟩ := ana_mono ss hsub hss
          exact ⟨r', by rw [ana_cons, hl]; exact hr', hle⟩
    | budget op a b m n body =>
      obtain ⟨ha, hb, ⟨pb, hpb⟩, hr⟩ := anaSt_guarded (Or.inr ⟨m, n, rfl⟩) hs
      simp only [Option.some.injEq] at hr
      subst hr
      have hinv0 := Inv.mono (kill_sub F (assignsL body)) hinv
      obtain ⟨x, hx⟩ := eval_sound a hinv0 ha
      obtain ⟨y, hy⟩ := eval_sound b hinv0 hb
      have hl := learn_sound hinv0 op a b x y hx hy
      cases hc : op.apply x y
      · rw [hc] at hl
        exact Or.inr ⟨st, ss, _, r, by simp [step, hx, hy, Next.of, hc], hl, hss, PostLe.refl r⟩
      · rw [hc] at hl
        cases m with
        | zero =>
          exact Or.inl ⟨.ok (.exit (.err n [])), by simp [step, hx, hy, Next.of, hc], by simp,
            by simp⟩
        | succ m =>
          suffices hsuf : ∃ r', ana (learn (kill F (assignsL body)) op a b true)
              (body ++ .budget op a b m n body :: ss) = some r' ∧ PostLe r r' by
            obtain ⟨r', h1, h2⟩ := hsuf
            exact Or.inr ⟨st, _, _, r', by simp [step, hx, hy, Next.of, hc], hl, h1, h2⟩
          rw [ana_append, hpb]
          cases pb with
          | none => exact ⟨_, rfl, PostLe.none _⟩
          | some Pb =>
            dsimp only
            have hsub : Sub (kill F (assignsL body)) (kill Pb (assignsL body)) := fun f hf =>
              mem_kill.2 ⟨ana_keep body hpb (learn_sub _ op a b true f hf) (mem_kill.1 hf).2,
                (mem_kill.1 hf).2⟩
            obtain ⟨pb', hpb', _⟩ := ana_mono body (learn_mono op a b true hsub) hpb
            have hg := anaSt_guarded_of (s := .budget op a b m n body) (Or.inr ⟨m, n, rfl⟩)
              (safeE_mono a hsub ha) (safeE_mono b hsub hb) hpb'
            obtain ⟨r', hr', hle⟩ := ana_mono ss (learn_mono op a b false hsub) hss
            exact ⟨r', by rw [ana_cons, hg]; exact hr', hle⟩
    | whileLoop op a b body =>
      obtain ⟨ha, hb, ⟨pb, hpb⟩, hr⟩ := anaSt_guarded (Or.inl rfl) hs
      simp only [Option.some.injEq] at hr
      subst hr
      have hinv0 := Inv.mono (kill_sub F (assignsL body)) hinv
      obtain ⟨x, hx⟩ := eval_sound a hinv0 ha
      obtain ⟨y, hy⟩ := eval_sound b hinv0 hb
      have hl := learn_sound hinv0 op a b x y hx hy
      cases hc : op.apply x y
      · rw [hc] at hl
        exact Or.inr ⟨st, ss, _, r, by simp [step, hx, hy, Next.of, hc], hl, hss, PostLe.refl r⟩
      · rw [hc] at hl
        suffices hsuf : ∃ r', ana (learn (kill F (assignsL body)) op a b true)
            (body ++ .whileLoop op a b body :: ss) = some r' ∧ PostLe r r' by
          obtain ⟨r', h1, h2⟩ := hsuf
          exact Or.inr ⟨st, _, _, r', by simp [step, hx, hy, Next.of, hc], hl, h1, h2⟩
        rw [ana_append, hpb]
        cases pb with
        | none => exact ⟨_, rfl, PostLe.none _⟩
        | some Pb =>
          dsimp only
          have hsub : Sub (kill F (assignsL body)) (kill Pb (assignsL body)) := fun f hf =>
            mem_kill.2 ⟨ana_keep body hpb (learn_sub _ op a b true f hf) (mem_kill.1 hf).2,
              (mem_kill.1 hf).2⟩
          obtain ⟨pb', hpb', _⟩ := ana_mono body (learn_mono op a b true hsub) hpb
          have hg := anaSt_guarded_of (s := .whileLoop op a b body) (Or.inl rfl)
            (safeE_mono a hsub ha) (safeE_mono b hsub hb) hpb'
          obtain ⟨r', hr', hle⟩ := ana_mono ss (learn_mono op a b false hsub) hss
          exact ⟨r', by rw [ana_cons, hg]; exact hr', hle⟩
  · -- The statement does not reach its end: a `fail`, or an `if` whose branches both exit.
    cases s with
    | fail n ps =>
      obtain ⟨hp, _⟩ := anaSt_fail hs
      obtain ⟨vs, hvs⟩ := evalAll_sound hinv ps hp
      exact Or.inl ⟨.ok (.exit (.err n vs)), by simp [step, hvs, Next.of], by simp, by simp⟩
    | cond op a b th el =>
      obtain ⟨ha, hb, p, q, hp, hq, hr⟩ := anaSt_cond hs
      obtain ⟨x, hx⟩ := eval_sound a hinv ha
      obtain ⟨y, hy⟩ := eval_sound b hinv hb
      have hl := learn_sound hinv op a b x y hx hy
      have hpq : p = none ∧ q = none := by
        cases p <;> cases q <;> simp [join] at hr <;> exact ⟨rfl, rfl⟩
      obtain ⟨rfl, rfl⟩ := hpq
      refine Or.inr ⟨st, (if op.apply x y then th else el) ++ ss, _, none,
        by simp [step, hx, hy, Next.of], hl, ?_, PostLe.refl _⟩
      cases hc : op.apply x y
      · simp only [if_false, Bool.false_eq_true]; rw [ana_append, hq]
      · simp only [if_true]; rw [ana_append, hp]
    | set x e => obtain ⟨_, hr⟩ := anaSt_set hs; cases hr
    | store _ _ _ => obtain ⟨_, _, _, hr⟩ := anaSt_store hs; cases hr
    | abort => simp [anaSt] at hs
    | loop _ _ _ _ => obtain ⟨_, _, _, hr⟩ := anaSt_loop hs; cases hr
    | budget op a b m n body =>
      obtain ⟨_, _, _, hr⟩ := anaSt_guarded (Or.inr ⟨m, n, rfl⟩) hs; cases hr
    | whileLoop op a b body => obtain ⟨_, _, _, hr⟩ := anaSt_guarded (Or.inl rfl) hs; cases hr

/-- Accepted statements, from a state that meets the facts: no fuel gives an abnormal event, and
when they end, the state meets the facts after them. -/
theorem exec_sound : ∀ (n : Nat) (F : List Fact) (ss : List St) (st : State) (r : Post),
    ana F ss = some r → Inv F st →
    (∀ a, exec Policy.strict n st ss ≠ .abn a) ∧
      (∀ st', exec Policy.strict n st ss = .ok (.next st') → ∃ P, r = some P ∧ Inv P st')
  | 0, _, _, _, _, _, _ => ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩
  | _ + 1, F, [], st, r, h, hinv => by
    rw [ana_nil, Option.some.injEq] at h
    subst h
    refine ⟨fun _ h => (by cases h), fun st' h' => ?_⟩
    simp only [exec, Res.ok.injEq, Flow.next.injEq] at h'
    subst h'
    exact ⟨F, rfl, hinv⟩
  | n + 1, F, s :: ss, st, r, h, hinv => by
    rcases step_sound h hinv with ⟨res, hs, hna, hnn⟩ | ⟨st', l, G, r', hs, hg, hl, hle⟩
    · simp only [exec, hs]
      exact ⟨hna, fun st' h' => absurd h' (hnn st')⟩
    · simp only [exec, hs]
      obtain ⟨h1, h2⟩ := exec_sound n G l st' r' hl hg
      refine ⟨h1, fun st'' h' => ?_⟩
      obtain ⟨P', hP', hinv'⟩ := h2 st'' h'
      obtain ⟨P, hP, hsub⟩ := hle P' hP'
      exact ⟨P, hP, Inv.mono hsub hinv'⟩

/-! ## Programs -/

/-- The safety analysis of a program under the host precondition `pre`: the body is accepted
and, where its end is reached, the result expression is safe. -/
def Program.safeUnder (pre : List Fact) (p : Program) : Bool :=
  match ana pre p.body with
  | some (some P) => safeE P p.result
  | some none => true
  | none => false

/-- Safety: a program accepted under `pre`, from every input whose initial state meets `pre`,
has no abnormal event for any fuel. -/
theorem run_safe {pre : List Fact} {p : Program} (h : p.safeUnder pre = true) :
    Safe p (fun inp => Inv pre (p.init inp)) := by
  intro inp hinv n a ha
  unfold Program.safeUnder at h
  cases hb : ana pre p.body with
  | none => simp [hb] at h
  | some r =>
    obtain ⟨h1, h2⟩ := exec_sound n pre p.body (p.init inp) r hb hinv
    rw [run_eq] at ha
    cases he : exec Policy.strict n (p.init inp) p.body with
    | ok fl =>
      cases fl with
      | exit o => simp [he] at ha
      | next st =>
        obtain ⟨P, rfl, hP⟩ := h2 st he
        simp only [hb] at h
        obtain ⟨v, hv⟩ := eval_sound p.result hP h
        simp [he, hv] at ha
    | abn a' => exact h1 a' he
    | fuel => simp [he] at ha

end Evidentc.Outcomes.Execution
