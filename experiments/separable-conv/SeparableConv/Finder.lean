import SeparableConv.Conv2

/-!
# The finder (H3)

`find k1 k2 K` proposes a certificate; nothing about it is trusted. If every entry is zero it
returns `u = 0`, `v = 0`. Otherwise it takes the first non-zero entry `(p0, q0)` in row-major
order, the gcd `g` of the row `p0` (`Int.gcd` folded over `q < k2`) and the sign `s` of
`K p0 q0`, and returns `v q = s * (K p0 q / g)`, a primitive row whose first non-zero entry is
positive, and `u p = K p q0 / v q0`. `separate?` returns the pair only if `check` accepts it:
it is the only route from the finder to a separable computation.

Proven here: `separate?_sound` (a returned certificate is accepted), `separate?_none` (a kernel
without `Rank1` gets none), and, with H1 and H2, `separate?_sepC` and `separate?_sepL` (the
separable form with the returned certificate equals the direct convolution on every input).
That `separate?` returns a certificate for every `Rank1` kernel is not proven; it is tested on
the sets of `Main.lean` (`finder` lines) by the oracle `check_vectors.py`.
-/

namespace SeparableConv

/-- The indices of a `k1 × k2` kernel in row-major order. -/
def indices (k1 k2 : Nat) : List (Nat × Nat) :=
  (List.range k1).flatMap fun p => (List.range k2).map fun q => (p, q)

/-- The untrusted finder. -/
def find (k1 k2 : Nat) (K : Nat → Nat → Int) : List Int × List Int :=
  match (indices k1 k2).find? (fun pq => K pq.1 pq.2 != 0) with
  | none => (List.replicate k1 0, List.replicate k2 0)
  | some (p0, q0) =>
    let g : Nat := (List.range k2).foldl (fun g q => Int.gcd g (K p0 q)) 0
    let s : Int := if K p0 q0 < 0 then -1 else 1
    let v := (List.range k2).map fun q => s * (K p0 q / g)
    ((List.range k1).map fun p => K p q0 / v.getD q0 0, v)

/-- The certificate of the finder, if the checker accepts it. -/
def separate? (k1 k2 : Nat) (K : Nat → Nat → Int) : Option (List Int × List Int) :=
  if check k1 k2 K (ofList (find k1 k2 K).1) (ofList (find k1 k2 K).2) then some (find k1 k2 K)
  else none

/-- A certificate that `separate?` returns is accepted by the checker. -/
theorem separate?_sound {k1 k2 : Nat} {K : Nat → Nat → Int} {u v : List Int}
    (h : separate? k1 k2 K = some (u, v)) : check k1 k2 K (ofList u) (ofList v) = true := by
  unfold separate? at h
  split at h
  · next hc => rw [Option.some.inj h] at hc; exact hc
  · cases h

/-- A kernel without `Rank1` gets no certificate. -/
theorem separate?_none {k1 k2 : Nat} {K : Nat → Nat → Int} (h : ¬ Rank1 k1 k2 K) :
    separate? k1 k2 K = none := by
  simp [separate?, check_false_of_not_rank1 h]

/-- With a certificate of `separate?`, the separable cyclic form equals the direct one. -/
theorem separate?_sepC {n1 n2 k1 k2 a b : Nat} {K : Nat → Nat → Int} {u v : List Int}
    (h : separate? k1 k2 K = some (u, v)) (ha : a < n1) (hb : b < n2) (h1 : k1 ≤ n1)
    (h2 : k2 ≤ n2) (x : Nat → Nat → Int) :
    sepC n1 n2 k1 k2 (ofList u) (ofList v) x a b = cconv2 n1 n2 k1 k2 x K a b :=
  accepted_sepC (separate?_sound h) ha hb h1 h2 x

/-- With a certificate of `separate?`, the separable linear form equals the direct one. -/
theorem separate?_sepL {n1 n2 k1 k2 a b : Nat} {K : Nat → Nat → Int} {u v : List Int}
    (h : separate? k1 k2 K = some (u, v)) (ha : a < n1 + k1 - 1) (hb : b < n2 + k2 - 1)
    (x : Nat → Nat → Int) :
    sepL n1 n2 k1 k2 (ofList u) (ofList v) x a b = lconv2 n1 n2 k1 k2 x K a b :=
  accepted_sepL (separate?_sound h) ha hb x

end SeparableConv
