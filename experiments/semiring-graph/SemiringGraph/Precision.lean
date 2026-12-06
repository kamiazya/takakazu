import SemiringGraph.Graph

/-!
# Fixed width: `u32` saturating min-plus against the exact one

The words of `sat32` are the clamped exact values (`clamp`, a homomorphism, `clamp_hom`), so:

* `sat_exact`, `sat_atMost`: the `sat32` powers of the clamped adjacency are the clamped `minPlus`
  powers, for every graph and every `k`;
* `sat_decode_iff`: an entry decodes to the exact value exactly when the exact value is `inf` or
  below `2^32 - 1`;
* `sat_decode_of_bound`: if every weight is at most `c` and `k * c < 2^32 - 1`, every
  at-most-`k` entry decodes to the exact one.

The bound is needed: `Controls.saturation_beyond_bound` is a walk of weight `2^32` that `sat32`
reports as unreachable, and `Controls.wrap_breaks` shows the wrapping sum failing without any
large weight.
-/

namespace SemiringGraph

/-- The clamped adjacency, the input of `sat32`. -/
def satAdj (g : WGraph) : Mat UInt32 := fun u v => clamp (wAdj g u v)

/-- H7: the `sat32` power of the clamped adjacency is the clamped exact power. -/
theorem sat_exact (g : WGraph) (k i j : Nat) :
    mpow sat32 g.n (satAdj g) k i j = clamp (mpow minPlus g.n (wAdj g) k i j) :=
  (hom_mpow clamp_hom _ _ _ _ _).symm

/-- H7: the same for walks of at most `k` edges. -/
theorem sat_atMost (g : WGraph) (k i j : Nat) :
    atMost sat32 g.n (satAdj g) k i j = clamp (atMost minPlus g.n (wAdj g) k i j) :=
  (hom_atMost clamp_hom _ _ _ _ _).symm

/-- H7: an at-most-`k` `sat32` entry decodes to the exact one exactly when the exact one is `inf`
or below `2^32 - 1`. -/
theorem sat_decode_iff (g : WGraph) (k i j : Nat) :
    decode (atMost sat32 g.n (satAdj g) k i j) = atMost minPlus g.n (wAdj g) k i j ↔
      atMost minPlus g.n (wAdj g) k i j = .inf ∨
        ∃ w, atMost minPlus g.n (wAdj g) k i j = .fin w ∧ w < 4294967295 := by
  rw [sat_atMost]; exact decode_clamp_iff _

/-- A walk of `d` edges of weight at most `c` each weighs at most `d * c`. -/
theorem wwalk_weight_le {g : WGraph} {c : Nat} (hc : ∀ e ∈ g.edges, e.2.2 ≤ c) {s v d w : Nat}
    (h : WWalk g s v d w) : w ≤ d * c := by
  induction h with
  | nil => simp
  | step _ he ih => have := hc _ he; rw [Nat.succ_mul]; simp only at this; omega

/-- H7: with weights at most `c` and `k * c < 2^32 - 1`, every at-most-`k` `sat32` entry decodes
to the exact value. -/
theorem sat_decode_of_bound {g : WGraph} (hE : g.EdgesIn) {c k : Nat}
    (hc : ∀ e ∈ g.edges, e.2.2 ≤ c) (hk : k * c < 4294967295) {s v : Nat} (hv : v < g.n) :
    decode (atMost sat32 g.n (satAdj g) k s v) = atMost minPlus g.n (wAdj g) k s v := by
  rw [sat_decode_iff]
  have hl := minPlus_atMost (s := s) hE k hv
  cases hx : atMost minPlus g.n (wAdj g) k s v with
  | inf => exact .inl rfl
  | fin w =>
    rw [hx] at hl
    obtain ⟨d, hd, hw⟩ := hl.1
    have h1 := wwalk_weight_le hc hw
    have h2 := Nat.mul_le_mul_right c hd
    exact .inr ⟨w, rfl, by omega⟩

end SemiringGraph
