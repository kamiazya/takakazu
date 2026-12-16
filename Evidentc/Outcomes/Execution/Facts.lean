import Evidentc.Outcomes.Execution.Props

/-!
# Facts and the analysis of expressions

A fact (`Fact`) is a property of the state that the analysis tracks: a variable holds a value
(`init`), is not zero (`ne0`), is below a constant (`ltNat`) or below the length of an array
(`ltLen`); two variables have a sum that fits in 32 bits (`fits`); an array is bound, with a
length at least a constant and below `2^32` (`arr`). `Fact.Holds st f` is its meaning and
`Inv F st` says that every fact of the list `F` holds.

Facts come from host preconditions (the facts a program is analysed under, which a caller
must establish), from assignments (`init`), from loop counters, and from comparisons
(`learn`): the branch of `b == 0` that is not taken gives `ne0 b`, the branch of `i < len(a)`
that is taken gives `ltLen i a`, `i < k` gives `ltNat i k`, and the branch of the carry test
`x + y < x` (wrapping sum) that is not taken gives `fits x y`. Nothing else is learned; a guard of
another form is valid code that the analysis does not use (it is incomplete, not unsound).

`safeE F e` accepts an expression when every partial operation in it is defined under `F`:
every variable read is `init`; a divisor is non-zero (`nonZero`: a non-zero literal, a
variable with `ne0`, or the substitution `select(b == 0, t, b)` with `t` non-zero); an index is
in range (`inRange`); a checked sum fits (`fitsE`); an array whose length is read is bound.
For the eager `select` all four operands must be safe, with no fact from the comparison, since
all four are evaluated; for the lazy `ite`, each value is checked under what its branch learns.
`eval_sound` proves that an accepted expression has a value in the strict semantics.
-/

namespace Evidentc.Outcomes.Execution

open Evidentc Evidentc.Outcomes

inductive Fact where
  | init (x : String)
  | ne0 (x : String)
  | ltNat (x : String) (b : Nat)
  | ltLen (x arr : String)
  | fits (x y : String)
  | arr (a : String) (b : Nat)
  deriving DecidableEq, Repr

/-- The length of array `a`, if it is bound. -/
def lenOf (st : State) (a : String) : Option Nat := (look st.arrs a).map List.length

def Fact.Holds (st : State) : Fact → Prop
  | .init x => ∃ v, look st.vars x = some v
  | .ne0 x => ∃ v, look st.vars x = some v ∧ v ≠ 0
  | .ltNat x b => ∃ v, look st.vars x = some v ∧ v.toNat < b
  | .ltLen x a => ∃ v l, look st.vars x = some v ∧ lenOf st a = some l ∧ v.toNat < l
  | .fits x y => ∃ v w, look st.vars x = some v ∧ look st.vars y = some w ∧
      v.toNat + w.toNat < 2 ^ 32
  | .arr a b => ∃ l, lenOf st a = some l ∧ b ≤ l ∧ l < 2 ^ 32

def Inv (F : List Fact) (st : State) : Prop := ∀ f ∈ F, f.Holds st

/-- `F` is contained in `G`. -/
def Sub (F G : List Fact) : Prop := ∀ f ∈ F, f ∈ G

/-- The fact depends on the value of variable `x`. -/
def Fact.about (x : String) : Fact → Bool
  | .init _ | .arr _ _ => false
  | .ne0 y | .ltNat y _ | .ltLen y _ => y == x
  | .fits y z => y == x || z == x

/-- The facts that do not depend on any of the variables `xs` (an `init` fact never does: a
variable, once assigned, holds a value). -/
def kill (F : List Fact) (xs : List String) : List Fact :=
  F.filter fun f => xs.all fun x => !f.about x

/-- `a == b` is false, with `b` the literal `0`: `a` is a non-zero variable. -/
def neFact : Ex → Ex → List Fact
  | .var x, .lit v => if v = 0 then [.ne0 x] else []
  | _, _ => []

/-- `a < b` holds, with `b` a literal or an array length. -/
def ltFact : Ex → Ex → List Fact
  | .var x, .len a => [.ltLen x a]
  | .var x, .lit k => [.ltNat x k.toNat]
  | _, _ => []

/-- `x + y < x` (the wrapped sum below an operand: the carry) is false: `x + y` fits. -/
def fitsFact : Ex → Ex → List Fact
  | .add (.var x) (.var y), .var z => if z = x then [.fits x y] else []
  | _, _ => []

/-- What the comparison `a op b` with result `c` adds. -/
def learnNew (op : Ir.CmpOp) (a b : Ex) (c : Bool) : List Fact :=
  match op, c with
  | .eq, false => neFact a b
  | .lt, true => ltFact a b
  | .lt, false => fitsFact a b
  | _, _ => []

def learn (F : List Fact) (op : Ir.CmpOp) (a b : Ex) (c : Bool) : List Fact :=
  F ++ learnNew op a b c

/-- Array `a` is bound with a length at least `b` (and below `2^32`). -/
def arrGe (F : List Fact) (a : String) (b : Nat) : Bool :=
  F.any fun f => match f with
    | .arr a' b' => a' == a && decide (b ≤ b')
    | _ => false

def nonZero (F : List Fact) : Ex → Bool
  | .lit v => v != 0
  | .var x => F.contains (.ne0 x)
  | .select op a b t f => nonZero F t && (nonZero F f || (op == .eq && b == .lit 0 && f == a))
  | _ => false

def inRange (F : List Fact) (a : String) : Ex → Bool
  | .lit k => arrGe F a (k.toNat + 1)
  | .var x => F.contains (.ltLen x a) || F.any fun f => match f with
    | .ltNat y b => y == x && arrGe F a b
    | _ => false
  | _ => false

def fitsE (F : List Fact) : Ex → Ex → Bool
  | .var x, .var y => F.contains (.fits x y)
  | .lit u, .lit v => decide (u.toNat + v.toNat < 2 ^ 32)
  | _, _ => false

def safeE : List Fact → Ex → Bool
  | F, .var x => F.contains (.init x)
  | _, .lit _ => true
  | F, .add a b | F, .sub a b => safeE F a && safeE F b
  | F, .addC a b => safeE F a && safeE F b && fitsE F a b
  | F, .div a b => safeE F a && safeE F b && nonZero F b
  | F, .load a i => safeE F i && inRange F a i
  | F, .len a => arrGe F a 0
  | F, .select _ a b t f => safeE F a && safeE F b && safeE F t && safeE F f
  | F, .ite op a b t f => safeE F a && safeE F b && safeE (learn F op a b true) t &&
      safeE (learn F op a b false) f

/-! ## Containment -/

theorem Sub.refl (F : List Fact) : Sub F F := fun _ h => h

theorem Sub.trans {F G H : List Fact} (h1 : Sub F G) (h2 : Sub G H) : Sub F H :=
  fun f hf => h2 f (h1 f hf)

theorem Inv.mono {F G : List Fact} {st : State} (h : Sub F G) (hg : Inv G st) : Inv F st :=
  fun f hf => hg f (h f hf)

theorem mem_kill {F : List Fact} {xs : List String} {f : Fact} :
    f ∈ kill F xs ↔ f ∈ F ∧ xs.all (fun x => !f.about x) = true := by
  simp [kill]

theorem kill_sub (F : List Fact) (xs : List String) : Sub (kill F xs) F :=
  fun _ hf => (mem_kill.1 hf).1

theorem kill_mono {F G : List Fact} (xs : List String) (h : Sub F G) : Sub (kill F xs) (kill G xs) :=
  fun _ hf => mem_kill.2 ⟨h _ (mem_kill.1 hf).1, (mem_kill.1 hf).2⟩

theorem learn_sub (F : List Fact) (op : Ir.CmpOp) (a b : Ex) (c : Bool) :
    Sub F (learn F op a b c) :=
  fun _ hf => List.mem_append_left _ hf

theorem learn_mono {F G : List Fact} (op : Ir.CmpOp) (a b : Ex) (c : Bool) (h : Sub F G) :
    Sub (learn F op a b c) (learn G op a b c) := by
  intro f hf
  rcases List.mem_append.1 hf with h1 | h1
  · exact List.mem_append_left _ (h f h1)
  · exact List.mem_append_right _ h1

theorem contains_mono {F G : List Fact} (h : Sub F G) {f : Fact} (hf : F.contains f = true) :
    G.contains f = true :=
  List.contains_iff_mem.2 (h f (List.contains_iff_mem.1 hf))

theorem any_mono {F G : List Fact} (h : Sub F G) {q : Fact → Bool} (hf : F.any q = true) :
    G.any q = true := by
  obtain ⟨f, hm, hq⟩ := List.any_eq_true.1 hf
  exact List.any_eq_true.2 ⟨f, h f hm, hq⟩

theorem arrGe_mono {F G : List Fact} (h : Sub F G) {a : String} {b : Nat}
    (hf : arrGe F a b = true) : arrGe G a b = true := any_mono h hf

theorem nonZero_mono {F G : List Fact} (h : Sub F G) : ∀ e, nonZero F e = true → nonZero G e = true
  | .lit _, hf => hf
  | .var _, hf => contains_mono h hf
  | .select op a b t f, hf => by
    simp only [nonZero, Bool.and_eq_true, Bool.or_eq_true] at hf ⊢
    exact ⟨nonZero_mono h t hf.1, hf.2.imp (nonZero_mono h f) id⟩
  | .add _ _, hf | .sub _ _, hf | .addC _ _, hf | .div _ _, hf | .load _ _, hf | .len _, hf
  | .ite _ _ _ _ _, hf => hf

theorem inRange_mono {F G : List Fact} (h : Sub F G) (a : String) :
    ∀ e, inRange F a e = true → inRange G a e = true
  | .lit _, hf => arrGe_mono h hf
  | .var x, hf => by
    simp only [inRange, Bool.or_eq_true] at hf ⊢
    rcases hf with hf | hf
    · exact Or.inl (contains_mono h hf)
    · obtain ⟨f, hm, hq⟩ := List.any_eq_true.1 hf
      refine Or.inr (List.any_eq_true.2 ⟨f, h f hm, ?_⟩)
      cases f with
      | ltNat y b =>
        simp only [Bool.and_eq_true] at hq ⊢
        exact ⟨hq.1, arrGe_mono h hq.2⟩
      | _ => simp at hq
  | .add _ _, hf | .sub _ _, hf | .addC _ _, hf | .div _ _, hf | .load _ _, hf | .len _, hf
  | .select _ _ _ _ _, hf | .ite _ _ _ _ _, hf => hf

theorem fitsE_mono {F G : List Fact} (h : Sub F G) (a b : Ex) (hf : fitsE F a b = true) :
    fitsE G a b = true := by
  cases a <;> cases b <;> simp only [fitsE] at hf ⊢ <;> first | exact hf | exact contains_mono h hf

theorem safeE_mono : ∀ (e : Ex) {F G : List Fact}, Sub F G → safeE F e = true → safeE G e = true
  | .var _, _, _, h, hf => contains_mono h hf
  | .lit _, _, _, _, _ => rfl
  | .add a b, _, _, h, hf | .sub a b, _, _, h, hf => by
    simp only [safeE, Bool.and_eq_true] at hf ⊢
    exact ⟨safeE_mono a h hf.1, safeE_mono b h hf.2⟩
  | .addC a b, _, _, h, hf => by
    simp only [safeE, Bool.and_eq_true] at hf ⊢
    exact ⟨⟨safeE_mono a h hf.1.1, safeE_mono b h hf.1.2⟩, fitsE_mono h a b hf.2⟩
  | .div a b, _, _, h, hf => by
    simp only [safeE, Bool.and_eq_true] at hf ⊢
    exact ⟨⟨safeE_mono a h hf.1.1, safeE_mono b h hf.1.2⟩, nonZero_mono h b hf.2⟩
  | .load arr i, _, _, h, hf => by
    simp only [safeE, Bool.and_eq_true] at hf ⊢
    exact ⟨safeE_mono i h hf.1, inRange_mono h arr i hf.2⟩
  | .len _, _, _, h, hf => arrGe_mono h hf
  | .select _ a b t f, _, _, h, hf => by
    simp only [safeE, Bool.and_eq_true] at hf ⊢
    exact ⟨⟨⟨safeE_mono a h hf.1.1.1, safeE_mono b h hf.1.1.2⟩, safeE_mono t h hf.1.2⟩,
      safeE_mono f h hf.2⟩
  | .ite op a b t f, _, _, h, hf => by
    simp only [safeE, Bool.and_eq_true] at hf ⊢
    exact ⟨⟨⟨safeE_mono a h hf.1.1.1, safeE_mono b h hf.1.1.2⟩,
      safeE_mono t (learn_mono op a b true h) hf.1.2⟩, safeE_mono f (learn_mono op a b false h) hf.2⟩

/-! ## Soundness for expressions -/

theorem lookup_of_init {F : List Fact} {st : State} (hi : Inv F st) {x : String}
    (h : F.contains (.init x) = true) : ∃ v, look st.vars x = some v :=
  hi _ (List.contains_iff_mem.1 h)

theorem eval_var {st : State} {x : String} {v : U32} (h : look st.vars x = some v) :
    (Ex.var x).eval Policy.strict st = .ok v := by
  simp [Ex.eval, h]

theorem eval_var_inv {st : State} {x : String} {v : U32}
    (h : (Ex.var x).eval Policy.strict st = .ok v) : look st.vars x = some v := by
  simp only [Ex.eval, Policy.strict] at h
  cases hx : look st.vars x <;> simp_all

theorem lenOf_some {st : State} {a : String} {l : Nat} (h : lenOf st a = some l) :
    ∃ A, look st.arrs a = some A ∧ A.length = l := by
  unfold lenOf at h
  cases hA : look st.arrs a <;> simp [hA] at h
  exact ⟨_, rfl, h⟩

theorem arrGe_sound {F : List Fact} {st : State} (hi : Inv F st) {a : String} {b : Nat}
    (h : arrGe F a b = true) : ∃ A, look st.arrs a = some A ∧ b ≤ A.length ∧ A.length < 2 ^ 32 := by
  obtain ⟨f, hm, hq⟩ := List.any_eq_true.1 h
  cases f with
  | arr a' b' =>
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hq
    obtain ⟨rfl, hb⟩ := hq
    obtain ⟨l, hl, hbl, hl32⟩ := hi _ hm
    obtain ⟨A, hA, rfl⟩ := lenOf_some hl
    exact ⟨A, hA, Nat.le_trans hb hbl, hl32⟩
  | _ => simp at hq

theorem inRange_sound {F : List Fact} {st : State} (hi : Inv F st) {a : String} :
    ∀ (e : Ex) (k : U32), inRange F a e = true → e.eval Policy.strict st = .ok k →
      ∃ A, look st.arrs a = some A ∧ k.toNat < A.length
  | .lit v, k, h, he => by
    simp only [Ex.eval, Except.ok.injEq] at he
    subst he
    obtain ⟨A, hA, hb, _⟩ := arrGe_sound hi h
    exact ⟨A, hA, hb⟩
  | .var x, k, h, he => by
    have hk := eval_var_inv he
    simp only [inRange, Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨v, l, hv, hl, hlt⟩ := hi _ (List.contains_iff_mem.1 h)
      rw [hk, Option.some.injEq] at hv
      subst hv
      obtain ⟨A, hA, rfl⟩ := lenOf_some hl
      exact ⟨A, hA, hlt⟩
    · obtain ⟨f, hm, hq⟩ := List.any_eq_true.1 h
      cases f with
      | ltNat y b =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hq
        obtain ⟨rfl, hq⟩ := hq
        obtain ⟨v, hv, hlt⟩ := hi _ hm
        rw [hk, Option.some.injEq] at hv
        subst hv
        obtain ⟨A, hA, hb, _⟩ := arrGe_sound hi hq
        exact ⟨A, hA, Nat.lt_of_lt_of_le hlt hb⟩
      | _ => simp at hq
  | .add _ _, _, h, _ | .sub _ _, _, h, _ | .addC _ _, _, h, _ | .div _ _, _, h, _
  | .load _ _, _, h, _ | .len _, _, h, _ | .select _ _ _ _ _, _, h, _
  | .ite _ _ _ _ _, _, h, _ => by simp [inRange] at h

theorem fitsE_sound {F : List Fact} {st : State} (hi : Inv F st) :
    ∀ (a b : Ex) (x y : U32), fitsE F a b = true → a.eval Policy.strict st = .ok x →
      b.eval Policy.strict st = .ok y → x.toNat + y.toNat < 2 ^ 32
  | .var u, .var w, x, y, h, ha, hb => by
    obtain ⟨v, v', hv, hv', hlt⟩ := hi _ (List.contains_iff_mem.1 h)
    rw [eval_var_inv ha, Option.some.injEq] at hv
    rw [eval_var_inv hb, Option.some.injEq] at hv'
    subst hv; subst hv'
    exact hlt
  | .lit u, .lit w, x, y, h, ha, hb => by
    simp only [Ex.eval, Except.ok.injEq] at ha hb
    subst ha; subst hb
    simpa [fitsE] using h
  | .var _, .lit _, _, _, h, _, _ | .lit _, .var _, _, _, h, _, _ => by simp [fitsE] at h
  | .var _, .add _ _, _, _, h, _, _ | .var _, .sub _ _, _, _, h, _, _
  | .var _, .addC _ _, _, _, h, _, _ | .var _, .div _ _, _, _, h, _, _
  | .var _, .load _ _, _, _, h, _, _ | .var _, .len _, _, _, h, _, _
  | .var _, .select _ _ _ _ _, _, _, h, _, _ | .var _, .ite _ _ _ _ _, _, _, h, _, _
  | .lit _, .add _ _, _, _, h, _, _ | .lit _, .sub _ _, _, _, h, _, _
  | .lit _, .addC _ _, _, _, h, _, _ | .lit _, .div _ _, _, _, h, _, _
  | .lit _, .load _ _, _, _, h, _, _ | .lit _, .len _, _, _, h, _, _
  | .lit _, .select _ _ _ _ _, _, _, h, _, _ | .lit _, .ite _ _ _ _ _, _, _, h, _, _
  | .add _ _, _, _, _, h, _, _ | .sub _ _, _, _, _, h, _, _ | .addC _ _, _, _, _, h, _, _
  | .div _ _, _, _, _, h, _, _ | .load _ _, _, _, _, h, _, _ | .len _, _, _, _, h, _, _
  | .select _ _ _ _ _, _, _, _, h, _, _ | .ite _ _ _ _ _, _, _, _, h, _, _ => by
    simp [fitsE] at h

theorem ult_eq (a b : U32) : a.ult b = decide (a.toNat < b.toNat) := by
  rw [Bool.eq_iff_iff, BitVec.ult_iff_lt, BitVec.lt_def]; simp

theorem neFact_sound {st : State} (a b : Ex) (x y : U32) (ha : a.eval Policy.strict st = .ok x)
    (hb : b.eval Policy.strict st = .ok y) (hc : Ir.CmpOp.eq.apply x y = false) :
    ∀ f ∈ neFact a b, f.Holds st := by
  intro f hf
  unfold neFact at hf
  split at hf
  · next u v =>
    split at hf
    · next hv =>
      simp only [List.mem_singleton] at hf
      subst hf; subst hv
      simp only [Ex.eval, Except.ok.injEq] at hb
      subst hb
      refine ⟨x, eval_var_inv ha, fun h0 => ?_⟩
      subst h0
      simp [Ir.CmpOp.apply] at hc
    · simp at hf
  · simp at hf

theorem ltFact_sound {st : State} (a b : Ex) (x y : U32) (ha : a.eval Policy.strict st = .ok x)
    (hb : b.eval Policy.strict st = .ok y) (hc : Ir.CmpOp.lt.apply x y = true) :
    ∀ f ∈ ltFact a b, f.Holds st := by
  intro f hf
  simp only [Ir.CmpOp.apply, ult_eq, decide_eq_true_eq] at hc
  unfold ltFact at hf
  split at hf
  · next u arr =>
    simp only [List.mem_singleton] at hf
    subst hf
    simp only [Ex.eval] at hb
    cases hA : look st.arrs arr with
    | none => simp [hA] at hb
    | some A =>
      simp only [hA] at hb
      split at hb
      · next hlen =>
        simp only [Except.ok.injEq] at hb
        subst hb
        refine ⟨x, A.length, eval_var_inv ha, by simp [lenOf, hA], ?_⟩
        simp only [BitVec.toNat_ofNat] at hc
        rwa [Nat.mod_eq_of_lt hlen] at hc
      · simp at hb
  · next u k =>
    simp only [List.mem_singleton] at hf
    subst hf
    simp only [Ex.eval, Except.ok.injEq] at hb
    subst hb
    exact ⟨x, eval_var_inv ha, hc⟩
  · simp at hf

theorem fitsFact_sound {st : State} (a b : Ex) (x y : U32) (ha : a.eval Policy.strict st = .ok x)
    (hb : b.eval Policy.strict st = .ok y) (hc : Ir.CmpOp.lt.apply x y = false) :
    ∀ f ∈ fitsFact a b, f.Holds st := by
  intro f hf
  unfold fitsFact at hf
  split at hf
  · next u w z =>
    split at hf
    · next hz =>
      simp only [List.mem_singleton] at hf
      subst hf; subst hz
      have hy := eval_var_inv hb
      simp only [Ex.eval, bind, Except.bind, pure, Except.pure] at ha
      rw [hy] at ha
      cases hw : look st.vars w with
      | none => simp [hw, Policy.strict] at ha
      | some vw =>
        simp only [hw, Except.ok.injEq] at ha
        subst ha
        refine ⟨y, vw, hy, hw, ?_⟩
        simp only [Ir.CmpOp.apply, ult_eq, decide_eq_false_iff_not, Nat.not_lt,
          BitVec.toNat_add] at hc
        have h1 := y.isLt
        have h2 := vw.isLt
        omega
    · simp at hf
  · simp at hf

/-- What a comparison teaches holds in the state where it was evaluated. -/
theorem learn_sound {F : List Fact} {st : State} (hi : Inv F st) (op : Ir.CmpOp) (a b : Ex)
    (x y : U32) (ha : a.eval Policy.strict st = .ok x) (hb : b.eval Policy.strict st = .ok y) :
    Inv (learn F op a b (op.apply x y)) st := by
  intro f hf
  rcases List.mem_append.1 hf with hf | hf
  · exact hi f hf
  · cases op <;> cases hc : Ir.CmpOp.apply _ x y <;> rw [hc] at hf <;>
      simp only [learnNew, List.not_mem_nil] at hf
    · exact neFact_sound a b x y ha hb hc f hf
    · exact fitsFact_sound a b x y ha hb hc f hf
    · exact ltFact_sound a b x y ha hb hc f hf

theorem nonZero_sound {F : List Fact} {st : State} (hi : Inv F st) :
    ∀ (e : Ex) (v : U32), nonZero F e = true → e.eval Policy.strict st = .ok v → v ≠ 0
  | .lit u, v, h, he => by
    simp only [Ex.eval, Except.ok.injEq] at he
    subst he
    simpa [nonZero] using h
  | .var x, v, h, he => by
    obtain ⟨w, hw, hne⟩ := hi _ (List.contains_iff_mem.1 h)
    rw [eval_var_inv he, Option.some.injEq] at hw
    subst hw
    exact hne
  | .select op a b t f, v, h, he => by
    simp only [nonZero, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    simp only [Ex.eval, bind, Except.bind, pure, Except.pure] at he
    cases ha : a.eval Policy.strict st <;> simp only [ha, reduceCtorEq] at he
    cases hb : b.eval Policy.strict st <;> simp only [hb, reduceCtorEq] at he
    cases ht : t.eval Policy.strict st <;> simp only [ht, reduceCtorEq] at he
    cases hf : f.eval Policy.strict st <;> simp only [hf, reduceCtorEq, Except.ok.injEq] at he
    rename_i x y vt vf
    subst he
    split
    · exact nonZero_sound hi t vt h.1 ht
    · rename_i hc
      rcases h.2 with h2 | ⟨⟨rfl, rfl⟩, rfl⟩
      · exact nonZero_sound hi f vf h2 hf
      · simp only [Ex.eval, Except.ok.injEq] at hb
        subst hb
        rw [ha, Except.ok.injEq] at hf
        subst hf
        intro h0
        subst h0
        simp [Ir.CmpOp.apply] at hc
  | .add _ _, _, h, _ | .sub _ _, _, h, _ | .addC _ _, _, h, _ | .div _ _, _, h, _
  | .load _ _, _, h, _ | .len _, _, h, _ | .ite _ _ _ _ _, _, h, _ => by simp [nonZero] at h

/-- An expression that `safeE` accepts has a value in the strict semantics: no abnormal event,
also in the operands of an eager `select` that are not chosen. -/
theorem eval_sound : ∀ (e : Ex) {F : List Fact} {st : State}, Inv F st → safeE F e = true →
    ∃ v, e.eval Policy.strict st = .ok v
  | .var x, _, _, hi, h => by
    obtain ⟨v, hv⟩ := lookup_of_init hi h
    exact ⟨v, eval_var hv⟩
  | .lit v, _, _, _, _ => ⟨v, rfl⟩
  | .add a b, _, _, hi, h | .sub a b, _, _, hi, h => by
    simp only [safeE, Bool.and_eq_true] at h
    obtain ⟨x, hx⟩ := eval_sound a hi h.1
    obtain ⟨y, hy⟩ := eval_sound b hi h.2
    simp [Ex.eval, hx, hy, bind, Except.bind, pure, Except.pure]
  | .addC a b, _, _, hi, h => by
    simp only [safeE, Bool.and_eq_true] at h
    obtain ⟨x, hx⟩ := eval_sound a hi h.1.1
    obtain ⟨y, hy⟩ := eval_sound b hi h.1.2
    have hlt := fitsE_sound hi a b x y h.2 hx hy
    simp [Ex.eval, hx, hy, bind, Except.bind, pure, Except.pure, hlt]
  | .div a b, _, _, hi, h => by
    simp only [safeE, Bool.and_eq_true] at h
    obtain ⟨x, hx⟩ := eval_sound a hi h.1.1
    obtain ⟨y, hy⟩ := eval_sound b hi h.1.2
    have hne := nonZero_sound hi b y h.2 hy
    refine ⟨x / y, ?_⟩
    simp only [Ex.eval, hx, hy, bind, Except.bind]
    rw [if_neg hne]
    rfl
  | .load arr i, _, st, hi, h => by
    simp only [safeE, Bool.and_eq_true] at h
    obtain ⟨k, hk⟩ := eval_sound i hi h.1
    obtain ⟨A, hA, hlt⟩ := inRange_sound hi i k h.2 hk
    simp [Ex.eval, hk, bind, Except.bind, pure, Except.pure, hA, Oob.load_eq _ hlt]
  | .len arr, _, _, hi, h => by
    obtain ⟨A, hA, _, hl⟩ := arrGe_sound hi h
    simp [Ex.eval, hA, hl]
  | .select op a b t f, _, _, hi, h => by
    simp only [safeE, Bool.and_eq_true] at h
    obtain ⟨x, hx⟩ := eval_sound a hi h.1.1.1
    obtain ⟨y, hy⟩ := eval_sound b hi h.1.1.2
    obtain ⟨vt, ht⟩ := eval_sound t hi h.1.2
    obtain ⟨vf, hf⟩ := eval_sound f hi h.2
    simp [Ex.eval, hx, hy, ht, hf, bind, Except.bind, pure, Except.pure]
  | .ite op a b t f, _, _, hi, h => by
    simp only [safeE, Bool.and_eq_true] at h
    obtain ⟨x, hx⟩ := eval_sound a hi h.1.1.1
    obtain ⟨y, hy⟩ := eval_sound b hi h.1.1.2
    simp only [Ex.eval, hx, hy, bind, Except.bind]
    cases hc : op.apply x y
    · have := learn_sound hi op a b x y hx hy
      rw [hc] at this
      simpa using eval_sound f this h.2
    · have := learn_sound hi op a b x y hx hy
      rw [hc] at this
      simpa using eval_sound t this h.1.2

theorem evalAll_sound {F : List Fact} {st : State} (hi : Inv F st) :
    ∀ (es : List Ex), es.all (safeE F) = true → ∃ vs, Ex.evalAll Policy.strict st es = .ok vs
  | [], _ => ⟨[], rfl⟩
  | e :: es, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨v, hv⟩ := eval_sound e hi h.1
    obtain ⟨vs, hvs⟩ := evalAll_sound hi es h.2
    exact ⟨v :: vs, by simp [Ex.evalAll, hv, hvs, bind, Except.bind, pure, Except.pure]⟩

/-! ## Facts across assignments and stores -/

theorem look_cons_self (x : String) (v : U32) (l : List (String × U32)) :
    look ((x, v) :: l) x = some v := by simp [look]

theorem look_cons_ne {x y : String} (v : U32) (l : List (String × U32)) (h : x ≠ y) :
    look ((x, v) :: l) y = look l y := by simp [look, h]

/-- A fact that does not depend on `x` still holds after `x` is assigned. -/
theorem holds_setVar {st : State} {x : String} (v : U32) :
    ∀ f : Fact, f.about x = false → f.Holds st → f.Holds (st.setVar x v)
  | .init y, _, ⟨w, hw⟩ => by
    by_cases hxy : x = y
    · subst hxy; exact ⟨v, look_cons_self _ _ _⟩
    · exact ⟨w, by simp only [State.setVar]; rw [look_cons_ne _ _ hxy]; exact hw⟩
  | .ne0 y, ha, h => by
    have hxy : x ≠ y := fun e => by subst e; simp [Fact.about] at ha
    simpa only [Fact.Holds, State.setVar, look_cons_ne _ _ hxy] using h
  | .ltNat y b, ha, h => by
    have hxy : x ≠ y := fun e => by subst e; simp [Fact.about] at ha
    simpa only [Fact.Holds, State.setVar, look_cons_ne _ _ hxy] using h
  | .ltLen y a, ha, h => by
    have hxy : x ≠ y := fun e => by subst e; simp [Fact.about] at ha
    simpa only [Fact.Holds, State.setVar, look_cons_ne _ _ hxy, lenOf] using h
  | .fits y z, ha, h => by
    have hxy : x ≠ y := fun e => by subst e; simp [Fact.about] at ha
    have hxz : x ≠ z := fun e => by subst e; simp [Fact.about] at ha
    simpa only [Fact.Holds, State.setVar, look_cons_ne _ _ hxy, look_cons_ne _ _ hxz] using h
  | .arr a b, _, h => by simpa only [Fact.Holds, lenOf, State.setVar] using h

theorem inv_setVar {F : List Fact} {st : State} (hi : Inv F st) (x : String) (v : U32) :
    Inv (.init x :: kill F [x]) (st.setVar x v) := by
  intro f hf
  rcases List.mem_cons.1 hf with rfl | hf
  · exact ⟨v, look_cons_self _ _ _⟩
  · have hk := mem_kill.1 hf
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.not_eq_true'] at hk
    exact holds_setVar v f hk.2 (hi f hk.1)

theorem inv_kill_setVar {F : List Fact} {st : State} (hi : Inv F st) (x : String)
    (xs : List String) (v : U32) : Inv (kill F (x :: xs)) (st.setVar x v) := by
  intro f hf
  have hk := mem_kill.1 hf
  simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at hk
  exact holds_setVar v f hk.2.1 (hi f hk.1)

theorem lenOf_put {l : List (String × List U32)} {a : String} {A A' : List U32}
    (hA : look l a = some A) (hlen : A'.length = A.length) :
    ∀ b, (look (put l a A') b).map List.length = (look l b).map List.length := by
  induction l with
  | nil => simp [look] at hA
  | cons p l ih =>
    obtain ⟨m, w⟩ := p
    intro b
    by_cases hma : m = a
    · subst hma
      have hw : w = A := by simpa [look] using hA
      subst hw
      by_cases hmb : m = b
      · subst hmb; simp [put, look, hlen]
      · simp [put, look, hmb]
    · have hA' : look l a = some A := by simpa [look, hma] using hA
      by_cases hmb : m = b
      · subst hmb; simp [put, look, hma]
      · simp [put, look, hma, hmb, ih hA' b]

/-- A store in range keeps every fact: facts depend on the arrays only through their lengths. -/
theorem inv_store {F : List Fact} {st : State} (hi : Inv F st) {a : String} {A A' : List U32}
    (hA : look st.arrs a = some A) (hlen : A'.length = A.length) :
    Inv F ⟨st.vars, put st.arrs a A'⟩ := by
  have hl : ∀ b, lenOf ⟨st.vars, put st.arrs a A'⟩ b = lenOf st b := lenOf_put hA hlen
  intro f hf
  have h := hi f hf
  cases f with
  | init _ | ne0 _ | ltNat _ _ | fits _ _ => exact h
  | ltLen x b => simpa only [Fact.Holds, hl] using h
  | arr b n => simpa only [Fact.Holds, hl] using h

end Evidentc.Outcomes.Execution
