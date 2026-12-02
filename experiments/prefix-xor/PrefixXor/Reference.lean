/-!
# The prefix XOR of a bit mask: the reference loop and its composition

Over a mask `q` of `n` bits and an incoming state bit `s`, bit `i` of the prefix XOR is the
parity of the bits `0` to `i` of `q`, xor `s`, and the outgoing state is that parity over all
`n` bits. A byte-parallel scanner uses it to tell, from a mask of the positions of a marker
(such as a quote), which positions lie inside a region that the marker opens and closes: a set
bit `i` means, from the state `false`, that an odd number of markers lie at or before `i`.

`scan` is the reference, a loop over the bits from the lowest: step `k` sets bit `k` of the
mask to the running state xor bit `k` of `q`, and that bit becomes the state.
`prefixXor q s` is the loop over all `n` bits; it returns the mask and the outgoing state.

`parity q s k` is the state after `k` steps (`scan_snd`), and bit `i` of the mask is
`parity q s (i + 1)` (`getLsbD_prefixXor`). `prefixXor_append` is the composition: on the
concatenation `hi ++ lo` (`lo` the lower bits), the loop gives the masks of the loop on `lo`
followed by the loop on `hi` started from the outgoing state of `lo`. It holds for all widths,
so a scan split into words, blocks, threads or workgroups, with the state passed from each
part to the next, gives the mask of one scan over the whole.

Every proof here is by induction and rewriting; none uses `bv_decide`, so none trusts the
compiler (`Lean.ofReduceBool`). This module depends on Lean core only.
-/

namespace PrefixXor

/-- The bit-by-bit loop over the first `k` bits of `q`, from the incoming state `s`: the mask
of bits `0` to `k - 1` (the other bits are zero) and the state after bit `k - 1`. -/
def scan {n : Nat} (q : BitVec n) (s : Bool) : Nat → BitVec n × Bool
  | 0 => (0, s)
  | k + 1 =>
    let r := scan q s k
    let b := r.2 ^^ q.getLsbD k
    (if b then r.1 ||| BitVec.twoPow n k else r.1, b)

/-- The prefix XOR of `q` with the incoming state `s`: the loop over all `n` bits. Returns the
mask and the outgoing state. -/
def prefixXor {n : Nat} (q : BitVec n) (s : Bool) : BitVec n × Bool := scan q s n

/-- The parity of bits `0` to `k - 1` of `q`, xor `s`. -/
def parity {n : Nat} (q : BitVec n) (s : Bool) : Nat → Bool
  | 0 => s
  | k + 1 => parity q s k ^^ q.getLsbD k

/-- The state of the loop after `k` bits is the parity of those bits, xor `s`. -/
theorem scan_snd {n : Nat} (q : BitVec n) (s : Bool) (k : Nat) : (scan q s k).2 = parity q s k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [scan, parity, ih]

/-- Bit `i` of the mask after `k` steps is set exactly when `i < k`, `i < n` and the parity of
bits `0` to `i`, xor `s`, is `true`. -/
theorem getLsbD_scan {n : Nat} (q : BitVec n) (s : Bool) (k i : Nat) :
    (scan q s k).1.getLsbD i = (decide (i < k) && decide (i < n) && parity q s (i + 1)) := by
  induction k with
  | zero => simp [scan]
  | succ k ih =>
    simp only [scan, scan_snd]
    by_cases hik : i = k
    · subst hik
      have hk : ¬ i < i := Nat.lt_irrefl i
      cases hb : (parity q s i ^^ q.getLsbD i) <;>
        simp [ih, hk, BitVec.getLsbD_twoPow, parity, hb]
    · have hlt : (i < k + 1) = (i < k) := propext ⟨fun h => by omega, fun h => by omega⟩
      cases (parity q s k ^^ q.getLsbD k) <;>
        simp [ih, hlt, BitVec.getLsbD_twoPow, Ne.symm hik]

/-- Bit `i` of the prefix XOR, for `i < n`, is the parity of bits `0` to `i` of `q`, xor `s`;
the outgoing state is the parity of all `n` bits, xor `s`. -/
theorem getLsbD_prefixXor {n : Nat} (q : BitVec n) (s : Bool) :
    (∀ i, i < n → (prefixXor q s).1.getLsbD i = parity q s (i + 1)) ∧
      (prefixXor q s).2 = parity q s n := by
  refine ⟨fun i hi => ?_, scan_snd q s n⟩
  rw [prefixXor, getLsbD_scan]
  simp [hi]

/-- The incoming state flips the whole parity: `parity q s k = s ^^ parity q false k`. -/
theorem parity_eq_xor {n : Nat} (q : BitVec n) (s : Bool) (k : Nat) :
    parity q s k = (s ^^ parity q false k) := by
  induction k with
  | zero => simp [parity]
  | succ k ih => simp only [parity, ih, Bool.xor_assoc]

/-! ## Composition -/

/-- Below the width of `lo`, the parity of `hi ++ lo` is that of `lo`. -/
theorem parity_append_lo {a b : Nat} (hi : BitVec b) (lo : BitVec a) (s : Bool) (k : Nat)
    (hk : k ≤ a) : parity (hi ++ lo) s k = parity lo s k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [parity, parity, ih (by omega), BitVec.getLsbD_append, if_pos (by omega)]

/-- From the width of `lo` on, the parity of `hi ++ lo` is that of `hi`, started from the
parity of all of `lo`. -/
theorem parity_append_hi {a b : Nat} (hi : BitVec b) (lo : BitVec a) (s : Bool) (j : Nat) :
    parity (hi ++ lo) s (a + j) = parity hi (parity lo s a) j := by
  induction j with
  | zero => exact parity_append_lo hi lo s a (Nat.le_refl a)
  | succ j ih =>
    rw [← Nat.add_assoc, parity, ih, parity, BitVec.getLsbD_append]
    simp [show ¬ a + j < a by omega, show a + j - a = j by omega]

/-- The composition: the prefix XOR of `hi ++ lo` from the state `s` is the prefix XOR of `lo`
from `s`, below the prefix XOR of `hi` from the outgoing state of `lo`, and its outgoing state
is that of `hi`. -/
theorem prefixXor_append {a b : Nat} (hi : BitVec b) (lo : BitVec a) (s : Bool) :
    prefixXor (hi ++ lo) s =
      ((prefixXor hi (prefixXor lo s).2).1 ++ (prefixXor lo s).1,
        (prefixXor hi (prefixXor lo s).2).2) := by
  have hl := getLsbD_prefixXor lo s
  have hh := getLsbD_prefixXor hi (prefixXor lo s).2
  have hq := getLsbD_prefixXor (hi ++ lo) s
  rw [hl.2] at hh ⊢
  apply Prod.ext
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi'
    rw [hq.1 i hi', BitVec.getLsbD_append]
    by_cases h : i < a
    · rw [if_pos h, hl.1 i h, parity_append_lo hi lo s (i + 1) (by omega)]
    · rw [if_neg h, hh.1 (i - a) (by omega), ← parity_append_hi hi lo s (i - a + 1),
        show a + (i - a + 1) = i + 1 by omega]
  · show (prefixXor (hi ++ lo) s).2 = (prefixXor hi (parity lo s a)).2
    rw [hq.2, hh.2, ← parity_append_hi hi lo s b, Nat.add_comm a b]

/-! ## Known values -/

/-- Known values, by evaluation in the kernel: a region opened at bit 1 and closed at bit 4,
two markers in a row, an empty mask from either state, a single marker at the top bit, and
the mask of all ones, whose prefix XOR alternates. -/
theorem reference_vectors :
    prefixXor (0b10010 : BitVec 8) false = (0b00001110, false) ∧
      prefixXor (0b00110 : BitVec 8) false = (0b00000010, false) ∧
      prefixXor (0 : BitVec 8) false = (0, false) ∧ prefixXor (0 : BitVec 8) true = (0xFF, true) ∧
      prefixXor (0x80000000 : BitVec 32) false = (0x80000000, true) ∧
      prefixXor (0xFFFFFFFF : BitVec 32) false = (0x55555555, false) ∧
      prefixXor (0xFFFFFFFF : BitVec 32) true = (0xAAAAAAAA, true) := by
  decide

end PrefixXor
