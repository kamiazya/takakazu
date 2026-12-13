import DctLifting.Lifting
import FixedPoint.Kernel

/-!
# The 5/3 transform on 32-bit words

The same lifting steps over `BitVec 32`, read as `i32`, with the operations that the shared IR
has: the wrapping sum, the complement and the logical shift. `a - b` is `a + ~b + 1` (`wsub`,
equal to the wrapping difference by `wsub_eq`),
and the floor of `t / 2^k` is `((t + 2^31) >> k) + 2^32 - 2^(31-k)` (`wAsr1`, `wAsr2`): adding
`2^31` turns the signed order of the word into the unsigned one, the logical shift is then the
floor, and the last term removes the shifted bias (`wAsr1_toInt`, `wAsr2_toInt`).

Two statements with different conditions:

* `winv53_wfwd53`: perfect reconstruction for all words and all lengths, wrapped or not. It is
  the generic `liftInv_liftFwd` in the ring of words.
* `wfwd53_ofInt`, `wfwd53_toInt`: for integer samples of magnitude at most `2^29 - 1`, no
  operation overflows, and the words hold the coefficients of the integer model `fwd53`, which
  have magnitude at most `2^30 - 2` (`fwd53_bound`): the sum `x[2i] + x[2i+2]` of the predict
  step has magnitude below `2^30`, a high-pass coefficient at most `2^30 - 2`, and the sum
  `d[i-1] + d[i] + 2` of the update step then stays below `2^31`.

`FixedPoint.toInt_ofInt_32` (experiments/fixed-point) is reused. The module uses Lean core and
that experiment only.
-/

namespace DctLifting

/-- The word of an integer. -/
local notation "ofI" => BitVec.ofInt 32

/-- `⌊t / 2⌋` of the `i32` in the word `t`. -/
def wAsr1 (t : BitVec 32) : BitVec 32 := ((t + 0x80000000#32) >>> 1) + 0xC0000000#32
/-- `⌊t / 4⌋` of the `i32` in the word `t`. -/
def wAsr2 (t : BitVec 32) : BitVec 32 := ((t + 0x80000000#32) >>> 2) + 0xE0000000#32

/-- `a - b`, written `a + ~b + 1` as the kernel writes it. -/
def wsub (a b : BitVec 32) : BitVec 32 := a + ~~~b + 1#32

theorem wsub_eq (a b : BitVec 32) : wsub a b = a - b := by
  rw [wsub, BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add, BitVec.add_assoc]

/-- `⌊(a + c) / 2⌋` on words. -/
def whalf (a c : BitVec 32) : BitVec 32 := wAsr1 (a + c)
/-- `⌊(a + b + 2) / 4⌋` on words. -/
def wquarter (a b : BitVec 32) : BitVec 32 := wAsr2 (a + b + 2#32)

theorem wAsr1_toNat (t : BitVec 32) :
    (wAsr1 t).toNat = ((t.toNat + 2147483648) % 4294967296 / 2 + 3221225472) % 4294967296 := by
  rw [wAsr1, BitVec.toNat_add, BitVec.toNat_ushiftRight, BitVec.toNat_add, Nat.shiftRight_eq_div_pow]
  rfl

theorem wAsr1_toInt (t : BitVec 32) : (wAsr1 t).toInt = t.toInt / 2 := by
  have := t.isLt
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond, wAsr1_toNat]
  split <;> split <;> omega

theorem wAsr2_toNat (t : BitVec 32) :
    (wAsr2 t).toNat = ((t.toNat + 2147483648) % 4294967296 / 4 + 3758096384) % 4294967296 := by
  rw [wAsr2, BitVec.toNat_add, BitVec.toNat_ushiftRight, BitVec.toNat_add, Nat.shiftRight_eq_div_pow]
  rfl

theorem wAsr2_toInt (t : BitVec 32) : (wAsr2 t).toInt = t.toInt / 4 := by
  have := t.isLt
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond, wAsr2_toNat]
  split <;> split <;> omega

theorem whalf_ofI {a c : Int} (h : (a + c).natAbs ≤ 2 ^ 31 - 1) :
    whalf (ofI a) (ofI c) = ofI (half a c) := by
  apply BitVec.eq_of_toInt_eq
  rw [whalf, wAsr1_toInt, ← BitVec.ofInt_add, FixedPoint.toInt_ofInt_32 h,
    FixedPoint.toInt_ofInt_32 (by unfold half; omega)]
  rfl

theorem wquarter_ofI {a b : Int} (h : (a + b + 2).natAbs ≤ 2 ^ 31 - 1) :
    wquarter (ofI a) (ofI b) = ofI (quarter a b) := by
  apply BitVec.eq_of_toInt_eq
  have e : ofI a + ofI b + 2#32 = ofI (a + b + 2) := by
    rw [BitVec.ofInt_add, BitVec.ofInt_add]; rfl
  rw [wquarter, wAsr2_toInt, e, FixedPoint.toInt_ofInt_32 h,
    FixedPoint.toInt_ofInt_32 (by unfold quarter; omega)]
  rfl

theorem ofInt_sub (a b : Int) : ofI (a - b) = ofI a - ofI b := by
  first
    | (apply BitVec.eq_sub_iff_add_eq.mpr; rw [← BitVec.ofInt_add]; congr 1; omega)
    | (rw [BitVec.sub_eq_add_neg, ← BitVec.ofInt_neg, ← BitVec.ofInt_add]; congr 1)

theorem sym_map {α β : Type} (f : α → β) (z : α) (l : List α) (i : Int) :
    sym (f z) (l.map f) i = f (sym z l i) := by
  simp only [sym, List.getD_eq_getElem?_getD, List.getElem?_map, List.length_map]
  cases l[(clamp l.length i).toNat]? <;> rfl

theorem sym_bound (B : Nat) (l : List Int) (h : ∀ a ∈ l, a.natAbs ≤ B) (i : Int) :
    (sym 0 l i).natAbs ≤ B := by
  simp only [sym, List.getD_eq_getElem?_getD]
  cases h' : l[(clamp l.length i).toNat]? with
  | none => simp
  | some a => exact h a (List.mem_of_getElem? h')

/-! ## The transform on words -/

/-- The 5/3 transform with the wrapping operations of 32-bit words. -/
def wfwd53 (s d : List (BitVec 32)) : List (BitVec 32) × List (BitVec 32) :=
  liftFwd (· + ·) wsub whalf wquarter (sym 0) s d

/-- Its inverse. -/
def winv53 (s d : List (BitVec 32)) : List (BitVec 32) × List (BitVec 32) :=
  liftInv (· + ·) wsub whalf wquarter (sym 0) s d

/-- Perfect reconstruction on words, for all words: wrapping does not break it, because a
lifting step is undone by the inverse operation of the ring of words. -/
theorem winv53_wfwd53 (s d : List (BitVec 32)) : winv53 (wfwd53 s d).1 (wfwd53 s d).2 = (s, d) :=
  liftInv_liftFwd _ _ _ _ _ (fun a b => by rw [wsub_eq]; exact BitVec.sub_add_cancel a b)
    (fun a b => by rw [wsub_eq]; exact BitVec.add_sub_cancel a b) s d

theorem predict_words (s d : List Int) (hs : ∀ a ∈ s, a.natAbs ≤ 2 ^ 30 - 1) :
    predictStep wsub whalf (sym 0) (s.map ofI) (d.map ofI) =
      (predictStep (· - ·) half (sym 0) s d).map ofI := by
  apply List.ext_getElem?
  intro i
  simp only [predictStep, List.getElem?_mapIdx, List.getElem?_map]
  cases d[i]? with
  | none => rfl
  | some v =>
    simp only [Option.map_some]
    have z : (0 : BitVec 32) = ofI 0 := rfl
    have b1 := sym_bound _ s hs i
    have b2 := sym_bound _ s hs ((i : Int) + 1)
    rw [z, sym_map, sym_map, whalf_ofI (by omega), wsub_eq, ← ofInt_sub]

theorem update_words (s d : List Int) (hd : ∀ a ∈ d, a.natAbs ≤ 2 ^ 30 - 2) :
    updateStep (· + ·) wquarter (sym 0) (s.map ofI) (d.map ofI) =
      (updateStep (· + ·) quarter (sym 0) s d).map ofI := by
  apply List.ext_getElem?
  intro i
  simp only [updateStep, List.getElem?_mapIdx, List.getElem?_map]
  cases s[i]? with
  | none => rfl
  | some v =>
    simp only [Option.map_some]
    have z : (0 : BitVec 32) = ofI 0 := rfl
    have b1 := sym_bound _ d hd ((i : Int) - 1)
    have b2 := sym_bound _ d hd i
    rw [z, sym_map, sym_map, wquarter_ofI (by omega), ← BitVec.ofInt_add]

theorem predict_bound (s d : List Int) (hs : ∀ a ∈ s, a.natAbs ≤ 2 ^ 29 - 1)
    (hd : ∀ a ∈ d, a.natAbs ≤ 2 ^ 29 - 1) :
    ∀ y ∈ predictStep (· - ·) half (sym 0) s d, y.natAbs ≤ 2 ^ 30 - 2 := by
  intro y hy
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hy
  simp only [predictStep, List.getElem?_mapIdx] at hi
  cases hv : d[i]? with
  | none => simp [hv] at hi
  | some v =>
    simp only [hv, Option.map_some, Option.some.injEq] at hi
    subst hi
    have := hd v (List.mem_of_getElem? hv)
    have := sym_bound _ s hs i
    have := sym_bound _ s hs ((i : Int) + 1)
    simp only [half]
    omega

theorem update_bound (s d : List Int) (hs : ∀ a ∈ s, a.natAbs ≤ 2 ^ 29 - 1)
    (hd : ∀ a ∈ d, a.natAbs ≤ 2 ^ 30 - 2) :
    ∀ y ∈ updateStep (· + ·) quarter (sym 0) s d, y.natAbs ≤ 2 ^ 30 - 2 := by
  intro y hy
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hy
  simp only [updateStep, List.getElem?_mapIdx] at hi
  cases hv : s[i]? with
  | none => simp [hv] at hi
  | some v =>
    simp only [hv, Option.map_some, Option.some.injEq] at hi
    subst hi
    have := hs v (List.mem_of_getElem? hv)
    have := sym_bound _ d hd ((i : Int) - 1)
    have := sym_bound _ d hd i
    simp only [quarter]
    omega

/-- The coefficients of inputs of magnitude at most `2^29 - 1` have magnitude at most
`2^30 - 2`. -/
theorem fwd53_bound (s d : List Int) (hs : ∀ a ∈ s, a.natAbs ≤ 2 ^ 29 - 1)
    (hd : ∀ a ∈ d, a.natAbs ≤ 2 ^ 29 - 1) :
    (∀ y ∈ (fwd53 s d).1, y.natAbs ≤ 2 ^ 30 - 2) ∧ ∀ y ∈ (fwd53 s d).2, y.natAbs ≤ 2 ^ 30 - 2 :=
  ⟨update_bound s _ hs (predict_bound s d hs hd), predict_bound s d hs hd⟩

/-- No overflow: on the words of integers of magnitude at most `2^29 - 1`, the transform on
words returns the words of the integer transform. -/
theorem wfwd53_ofInt (s d : List Int) (hs : ∀ a ∈ s, a.natAbs ≤ 2 ^ 29 - 1)
    (hd : ∀ a ∈ d, a.natAbs ≤ 2 ^ 29 - 1) :
    wfwd53 (s.map ofI) (d.map ofI) = ((fwd53 s d).1.map ofI, (fwd53 s d).2.map ofI) := by
  simp only [wfwd53, fwd53, liftFwd]
  rw [predict_words s d (fun a ha => by have := hs a ha; omega),
    update_words s _ (predict_bound s d hs hd)]

theorem toInt_map (l : List Int) (h : ∀ a ∈ l, a.natAbs ≤ 2 ^ 31 - 1) :
    (l.map ofI).map BitVec.toInt = l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, List.map_cons, FixedPoint.toInt_ofInt_32 (h a (List.mem_cons_self ..)),
      ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]

/-- The same, read as `i32`: the words of the transform hold the integer coefficients. -/
theorem wfwd53_toInt (s d : List Int) (hs : ∀ a ∈ s, a.natAbs ≤ 2 ^ 29 - 1)
    (hd : ∀ a ∈ d, a.natAbs ≤ 2 ^ 29 - 1) :
    ((wfwd53 (s.map ofI) (d.map ofI)).1.map BitVec.toInt,
      (wfwd53 (s.map ofI) (d.map ofI)).2.map BitVec.toInt) = fwd53 s d := by
  obtain ⟨b1, b2⟩ := fwd53_bound s d hs hd
  rw [wfwd53_ofInt s d hs hd, toInt_map _ (fun a ha => by have := b1 a ha; omega),
    toInt_map _ (fun a ha => by have := b2 a ha; omega)]

end DctLifting
