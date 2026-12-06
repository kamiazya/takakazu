/-!
# Semirings with explicit identities, an explicit infinity and a fixed-width realization

`SR α` holds the two operations and the two identity elements; it is a structure, not a class,
so that one carrier (`Bool`, `UInt32`) can hold several of them. `SR.Lawful` is the list of the
semiring laws, `SR.Idem` the idempotence of the addition, `SR.Hom` a map that preserves the four
components.

Instances:

* `boolSR`: `(Bool, ||, &&, false, true)`;
* `minPlus` on `MinPlus` (`fin w` for a natural number `w`, and `inf`): the addition is the
  minimum (`inf` the greatest), the multiplication the sum with `inf` absorbing, the zero `inf`
  and the one `fin 0`;
* `sat32` on `UInt32`: `satMax = 2^32 - 1` stands for infinity, the addition is the minimum,
  the multiplication the saturating sum `min(a + b, 2^32 - 1)`, the zero `satMax`, the one `0`.

Exact and fixed width are related by `clamp : MinPlus → UInt32` (`clamp_hom`), and min-plus and
Boolean by `supp` (`supp_hom`). `decode` reads a word back; `decode_clamp_iff` says when it
returns the exact value. For the negative controls only: `wrap32` (the wrapping sum in place of
the saturating one), `xorSR` and `minPlusBadZero`.

Searched before defining (Lean v4.19.0 core, `Init` and `Std`): no semiring class (only
`Std.Associative`, `Std.Commutative`, `Std.IdempotentOp`, `Std.LawfulIdentity` for one operation),
no `WithTop`, no `ENat`, no saturating `UInt32` sum.
-/

namespace SemiringGraph

/-- The data of a semiring: addition, multiplication, zero and one. -/
structure SR (α : Type) where
  add : α → α → α
  mul : α → α → α
  zero : α
  one : α

/-- The semiring laws. -/
structure SR.Lawful {α : Type} (S : SR α) : Prop where
  add_assoc : ∀ a b c, S.add (S.add a b) c = S.add a (S.add b c)
  add_comm : ∀ a b, S.add a b = S.add b a
  zero_add : ∀ a, S.add S.zero a = a
  mul_assoc : ∀ a b c, S.mul (S.mul a b) c = S.mul a (S.mul b c)
  one_mul : ∀ a, S.mul S.one a = a
  mul_one : ∀ a, S.mul a S.one = a
  zero_mul : ∀ a, S.mul S.zero a = S.zero
  mul_zero : ∀ a, S.mul a S.zero = S.zero
  left_distrib : ∀ a b c, S.mul a (S.add b c) = S.add (S.mul a b) (S.mul a c)
  right_distrib : ∀ a b c, S.mul (S.add a b) c = S.add (S.mul a c) (S.mul b c)

/-- The addition is idempotent. -/
def SR.Idem {α : Type} (S : SR α) : Prop := ∀ a, S.add a a = a

/-- The multiplication is commutative. -/
def SR.MulComm {α : Type} (S : SR α) : Prop := ∀ a b, S.mul a b = S.mul b a

/-- A homomorphism of semirings. -/
structure SR.Hom {α β : Type} (S : SR α) (T : SR β) (f : α → β) : Prop where
  map_add : ∀ a b, f (S.add a b) = T.add (f a) (f b)
  map_mul : ∀ a b, f (S.mul a b) = T.mul (f a) (f b)
  map_zero : f S.zero = T.zero
  map_one : f S.one = T.one

/-! ## Boolean -/

def boolSR : SR Bool := ⟨(· || ·), (· && ·), false, true⟩

theorem boolSR_lawful : boolSR.Lawful := by
  constructor <;> simp only [boolSR] <;> decide

theorem boolSR_idem : boolSR.Idem := by unfold SR.Idem; simp only [boolSR]; decide

theorem boolSR_mulComm : boolSR.MulComm := by unfold SR.MulComm; simp only [boolSR]; decide

/-! ## Min-plus over the natural numbers with an explicit infinity -/

/-- A natural number or infinity. -/
inductive MinPlus where
  | fin (w : Nat)
  | inf
  deriving DecidableEq, Repr, Inhabited

/-- The minimum, `inf` the greatest. -/
def MinPlus.min : MinPlus → MinPlus → MinPlus
  | .fin a, .fin b => .fin (Min.min a b)
  | .fin a, .inf => .fin a
  | .inf, .fin b => .fin b
  | .inf, .inf => .inf

/-- The sum, `inf` absorbing. -/
def MinPlus.plus : MinPlus → MinPlus → MinPlus
  | .fin a, .fin b => .fin (a + b)
  | _, _ => .inf

def minPlus : SR MinPlus := ⟨MinPlus.min, MinPlus.plus, .inf, .fin 0⟩

/-- Case analysis on min-plus values, then linear arithmetic. -/
macro "mp_tac" : tactic =>
  `(tactic| (simp -failIfUnchanged only [minPlus, MinPlus.min, MinPlus.plus, MinPlus.fin.injEq,
    reduceCtorEq] <;> omega))

theorem minPlus_lawful : minPlus.Lawful where
  add_assoc a b c := by cases a <;> cases b <;> cases c <;> mp_tac
  add_comm a b := by cases a <;> cases b <;> mp_tac
  zero_add a := by cases a <;> mp_tac
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> mp_tac
  one_mul a := by cases a <;> mp_tac
  mul_one a := by cases a <;> mp_tac
  zero_mul a := by cases a <;> mp_tac
  mul_zero a := by cases a <;> mp_tac
  left_distrib a b c := by cases a <;> cases b <;> cases c <;> mp_tac
  right_distrib a b c := by cases a <;> cases b <;> cases c <;> mp_tac

theorem minPlus_idem : minPlus.Idem := by
  intro a; cases a <;> mp_tac

theorem minPlus_mulComm : minPlus.MulComm := by
  intro a b; cases a <;> cases b <;> mp_tac

/-! ## Saturating `u32` min-plus -/

/-- `2^32 - 1`, infinity of `sat32`. -/
def satMax : UInt32 := 0xFFFFFFFF

theorem satMax_toNat : satMax.toNat = 4294967295 := rfl

/-- The minimum of two words. -/
def umin (a b : UInt32) : UInt32 := if a ≤ b then a else b

/-- The saturating sum: the wrapping sum, or `satMax` when it wrapped. -/
def satAdd (a b : UInt32) : UInt32 := if a + b < a then satMax else a + b

def sat32 : SR UInt32 := ⟨umin, satAdd, satMax, 0⟩

theorem toNat_lt (a : UInt32) : a.toNat < 4294967296 := a.toNat_lt_size

theorem umin_toNat (a b : UInt32) : (umin a b).toNat = min a.toNat b.toNat := by
  unfold umin; split <;> rename_i h <;> rw [UInt32.le_iff_toNat_le] at h <;> omega

theorem satAdd_toNat (a b : UInt32) :
    (satAdd a b).toNat = min (a.toNat + b.toNat) 4294967295 := by
  have ha := toNat_lt a; have hb := toNat_lt b
  unfold satAdd; split <;> rename_i h <;>
    simp only [UInt32.lt_iff_toNat_lt, UInt32.toNat_add, satMax_toNat] at h ⊢ <;> omega

theorem uext {a b : UInt32} (h : a.toNat = b.toNat) : a = b := UInt32.toNat_inj.mp h

/-- Through `toNat`, then linear arithmetic with the bounds of the words. -/
macro "sat_tac" : tactic =>
  `(tactic| (apply uext; simp only [sat32, umin_toNat, satAdd_toNat, satMax_toNat,
    UInt32.toNat_zero]; omega))

theorem sat32_lawful : sat32.Lawful where
  add_assoc a b c := by have := toNat_lt a; have := toNat_lt b; have := toNat_lt c; sat_tac
  add_comm a b := by sat_tac
  zero_add a := by have := toNat_lt a; sat_tac
  mul_assoc a b c := by have := toNat_lt a; have := toNat_lt b; have := toNat_lt c; sat_tac
  one_mul a := by have := toNat_lt a; sat_tac
  mul_one a := by have := toNat_lt a; sat_tac
  zero_mul a := by sat_tac
  mul_zero a := by sat_tac
  left_distrib a b c := by have := toNat_lt a; have := toNat_lt b; have := toNat_lt c; sat_tac
  right_distrib a b c := by have := toNat_lt a; have := toNat_lt b; have := toNat_lt c; sat_tac

theorem sat32_idem : sat32.Idem := by
  intro a; apply uext; simp only [sat32, umin_toNat]; omega

/-- The exact value, clamped to the width: `inf ↦ satMax`, `fin w ↦ min w satMax`. -/
def clamp : MinPlus → UInt32
  | .inf => satMax
  | .fin w => if w < 4294967295 then UInt32.ofNat w else satMax

theorem clamp_inf : clamp .inf = satMax := rfl

theorem clamp_fin (w : Nat) :
    clamp (.fin w) = if w < 4294967295 then UInt32.ofNat w else satMax := rfl

theorem clamp_toNat (w : Nat) : (clamp (.fin w)).toNat = min w 4294967295 := by
  rw [clamp_fin]; split
  · rw [UInt32.toNat_ofNat']; omega
  · rw [satMax_toNat]; omega

/-- `clamp` is a homomorphism from `minPlus` onto `sat32`. -/
theorem clamp_hom : SR.Hom minPlus sat32 clamp := by
  constructor
  · intro a b; apply uext
    cases a <;> cases b <;>
      simp only [minPlus, sat32, MinPlus.min, clamp_toNat, umin_toNat, clamp_inf, satMax_toNat] <;>
      omega
  · intro a b; apply uext
    cases a <;> cases b <;>
      simp only [minPlus, sat32, MinPlus.plus, clamp_toNat, satAdd_toNat, clamp_inf, satMax_toNat] <;>
      omega
  · rfl
  · rfl

/-- A word read back as an exact value: `satMax` is infinity. -/
def decode (x : UInt32) : MinPlus := if x = satMax then .inf else .fin x.toNat

/-- Decoding the clamped value returns the exact one exactly when it is infinite or below
`2^32 - 1`. -/
theorem decode_clamp_iff (x : MinPlus) :
    decode (clamp x) = x ↔ x = .inf ∨ ∃ w, x = .fin w ∧ w < 4294967295 := by
  cases x with
  | inf => simp [decode, clamp_inf]
  | fin w =>
    have hc := clamp_toNat w
    unfold decode
    by_cases h : clamp (.fin w) = satMax
    · have : w ≥ 4294967295 := by rw [h, satMax_toNat] at hc; omega
      simp only [h, if_true, reduceCtorEq, false_or, MinPlus.fin.injEq, exists_eq_left',
        false_iff]; omega
    · have : w < 4294967295 := by
        apply Classical.byContradiction; intro hw
        apply h; apply uext; rw [hc, satMax_toNat]; omega
      simp only [h, if_false, MinPlus.fin.injEq, reduceCtorEq, false_or, exists_eq_left',
        this, iff_true]; omega

/-- The support: `inf ↦ false`, `fin _ ↦ true`. -/
def supp : MinPlus → Bool
  | .inf => false
  | .fin _ => true

/-- `supp` is a homomorphism from `minPlus` onto `boolSR`. -/
theorem supp_hom : SR.Hom minPlus boolSR supp := by
  constructor
  · intro a b; cases a <;> cases b <;> rfl
  · intro a b; cases a <;> cases b <;> rfl
  · rfl
  · rfl

/-! ## Semirings of the negative controls -/

/-- As `sat32`, with the wrapping sum in place of the saturating one. -/
def wrap32 : SR UInt32 := ⟨umin, (· + ·), satMax, 0⟩

/-- `(Bool, xor, &&, false, true)`: a lawful semiring whose addition is not idempotent. -/
def xorSR : SR Bool := ⟨xor, (· && ·), false, true⟩

theorem xorSR_lawful : xorSR.Lawful := by
  constructor <;> simp only [xorSR] <;> decide

/-- As `minPlus`, with the zero `fin 0` in place of `inf`. -/
def minPlusBadZero : SR MinPlus := { minPlus with zero := .fin 0 }

end SemiringGraph
