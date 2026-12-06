import ConvCostModel.Chain

/-!
# Requests, candidates, applicability and the selector

A request (`Req`) asks for the convolution modulo `m` of signals by `s` fixed filters, applied
in turn: cyclic of length `n`, or linear for a signal of length `la`. Its reference (`ref`) is
the direct convolution, filter after filter, reduced modulo `m` at the end.

The candidates of the selector (`Cand`) are the realizations whose equality with the reference
follows from theorems of `experiments/ntt-convolution` and `experiments/radix2-fft`:

* `direct`: the reference itself, the fallback;
* `nttStaged p`: per filter, the quadratic transform of length `p.n`, the pointwise product with
  the spectrum of the filter, the inverse transform (`NttConvolution.intt_mul_ntt`);
* `radix2Staged p`: the same with the radix-2 transform (`Radix2Fft.fftConv_cconv`);
* `conv8 p`: the generated 8-point program `conv8` of ntt-convolution, called once per filter on
  the residues (`NttConvolution.convProg_cconv`).

The realizations that need the associativity or the fusion theorems of conv-fusion (direct with
the filters combined first, and the fused forms) are not candidates here; they are cost plans
only (`ConvCostModel.Cost`).

* `applicableB_iff`: the Boolean check is the applicability condition (`Applicable`).
* `run_sound`: an applicable candidate returns the reference on every index of the result, for
  every signal and every filter.
* `select_sound`, `select_le`, `select_fallback`: for every cost function, the selected
  candidate is applicable and returns the reference; its cost is at most that of every
  applicable candidate; with no other applicable candidate it is `direct`.
-/

namespace ConvCostModel

open NttConvolution Radix2Fft Evidentc.Ir

/-! ## Modular exponentiation and admissible parameters -/

/-- `b ^ e % m` by squaring, with `f` steps of fuel. -/
def powModF (m : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 1 % m
  | f + 1, b, e =>
    if e = 0 then 1 % m
    else (if e % 2 = 1 then b % m else 1 % m) * powModF m f (b * b % m) (e / 2) % m

/-- `b ^ e % m` by squaring. -/
def powMod (m b e : Nat) : Nat := powModF m (e + 1) b e

theorem powModF_eq (m : Nat) : ∀ f b e, e < 2 ^ f → powModF m f b e = b ^ e % m
  | 0, b, e, h => by
    have : e = 0 := by simp at h; omega
    subst this; rfl
  | f + 1, b, e, h => by
    simp only [powModF]
    split
    · next he => subst he; rfl
    · next he =>
      rw [powModF_eq m f _ _ (by rw [Nat.pow_succ] at h; omega), ← pow_mod, ← Nat.pow_two,
        ← Nat.pow_mul]
      have hsplit : b ^ e = b ^ (e % 2) * b ^ (2 * (e / 2)) := by
        rw [← Nat.pow_add, Nat.mod_add_div]
      rw [hsplit, Nat.mul_mod (b ^ (e % 2))]
      congr 2
      rcases Nat.mod_two_eq_zero_or_one e with h2 | h2
      · rw [if_neg (by omega), h2]; rfl
      · rw [if_pos h2, h2, Nat.pow_one]

theorem powMod_eq (m b e : Nat) : powMod m b e = b ^ e % m :=
  powModF_eq m (e + 1) b e (Nat.lt_of_lt_of_le (Nat.lt_two_pow_self) (Nat.pow_le_pow_right (by omega) (by omega)))

/-- The conditions of `NttConvolution.Admissible`, evaluated with `powMod`. -/
def admissibleB (m n w ninv : Nat) : Bool :=
  powMod m w n == 1 &&
    (List.range n).all (fun e => e == 0 || sum n (fun i => powMod m (powMod m w e) i) % m == 0) &&
    n * ninv % m == 1

theorem admissibleB_iff (m n w ninv : Nat) : admissibleB m n w ninv = true ↔ Admissible m n w ninv := by
  have hsum : ∀ e, sum n (fun i => (w ^ e % m) ^ i % m) % m = sum n (fun i => w ^ (i * e)) % m :=
    fun e => sum_mod_congr fun i _ => by
      rw [Nat.mod_mod, ← pow_mod, ← Nat.pow_mul, Nat.mul_comm]
  simp only [admissibleB, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, powMod_eq, hsum]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, fun e he he0 => (h2 e he).resolve_left (by omega), h3⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨h1, fun e he => ?_⟩, h3⟩
    by_cases he0 : e = 0
    · left; simp [he0]
    · right; exact h2 e he (by omega)

/-! ## Requests -/

/-- The parameters of one transform length: the length, the root, its inverse, `1/n`. -/
structure Params where
  n : Nat
  w : Nat
  winv : Nat
  ninv : Nat
  deriving Repr, DecidableEq

/-- Cyclic of length `n`, or linear for a signal of length `la`. -/
inductive Kind where
  | cyclic (n : Nat)
  | linear (la : Nat)
  deriving Repr, DecidableEq

/-- A request: the modulus, the kind, the declared lengths of the filters, the number of signals
(read by the costs only) and the parameter sets available for the transforms. -/
structure Req where
  m : Nat
  kind : Kind
  lens : List Nat
  k : Nat
  params : List Params
  deriving Repr

/-- The length of the result: `n`, or `la + Σ (l_i - 1)`. -/
def Req.outLen (r : Req) : Nat :=
  match r.kind with
  | .cyclic n => n
  | .linear la => la + growth r.lens

/-- The signal as the request reads it: as given (cyclic) or truncated to `la` (linear). -/
def Req.start (r : Req) (x : Nat → Nat) : Nat → Nat :=
  match r.kind with
  | .cyclic _ => x
  | .linear la => trunc la x

/-- The reference, the direct convolution filter after filter, modulo `m`: cyclic of length `n`,
or linear of the length of the result. -/
def ref (r : Req) (hs : Nat → Nat → Nat) (x : Nat → Nat) (k : Nat) : Nat :=
  match r.kind with
  | .cyclic n => chainWith (fun y h => cconv n y h) hs 0 r.lens x k % r.m
  | .linear la => chainWith (fun y h => lconv r.outLen y h) hs 0 r.lens (trunc la x) k % r.m

/-- `log2 n` by halving, with fuel (structural, so that the kernel evaluates it). -/
def lg2F : Nat → Nat → Nat
  | 0, _ => 0
  | f + 1, n => if n < 2 then 0 else lg2F f (n / 2) + 1

def lg2 (n : Nat) : Nat := lg2F n n

/-! ## Steps of the candidates -/

/-- One filter through the quadratic transform of length `p.n`. -/
def nttStep (m : Nat) (p : Params) (y h : Nat → Nat) : Nat → Nat :=
  intt m p.n p.winv p.ninv (tab p.n fun i => ntt m p.n p.w y i * ntt m p.n p.w h i % m)

/-- One filter through the radix-2 transform of length `2 ^ log2 p.n`. -/
def fftStep (m : Nat) (p : Params) (y h : Nat → Nat) : Nat → Nat :=
  ifft m (lg2 p.n) p.winv p.ninv
    (tab p.n fun i => fft m p.w (lg2 p.n) y i * fft m p.w (lg2 p.n) h i % m)

/-- The words of `y` below 8, reduced modulo `m`. -/
def words8 (m : Nat) (y : Nat → Nat) : List (BitVec 32) :=
  (List.range 8).map fun j => BitVec.ofNat 32 (y j % m)

/-- One filter through the generated program `conv8` of ntt-convolution, on the residues. -/
def conv8Step (m : Nat) (p : Params) (y h : Nat → Nat) : Nat → Nat := fun k =>
  match (convProg m p.w p.winv p.ninv).eval (words8 m y ++ words8 m h) with
  | some r => (r.getD k 0).toNat
  | none => 0

/-! ## Candidates -/

/-- The candidates of the selector. -/
inductive Cand where
  | direct
  | nttStaged (p : Params)
  | radix2Staged (p : Params)
  | conv8 (p : Params)
  deriving Repr, DecidableEq

/-- The step of a candidate (the direct one has none of its own: it is the reference). -/
def Cand.step (m : Nat) : Cand → Option ((Nat → Nat) → (Nat → Nat) → Nat → Nat)
  | .direct => none
  | .nttStaged p => some (nttStep m p)
  | .radix2Staged p => some (fftStep m p)
  | .conv8 p => some (conv8Step m p)

/-- What a candidate returns on the index `k`. -/
def run (r : Req) (c : Cand) (hs : Nat → Nat → Nat) (x : Nat → Nat) (k : Nat) : Nat :=
  match c.step r.m with
  | none => ref r hs x k
  | some st => chainWith st hs 0 r.lens (r.start x) k % r.m

/-- The candidates of a request, in the order of the selector after `direct`. -/
def cands (r : Req) : List Cand :=
  r.params.flatMap fun p => [.nttStaged p, .radix2Staged p, .conv8 p]

/-! ## Applicability -/

/-- The transform length fits the request: the length of a cyclic request, or enough padding for
a linear one (lengths at least 1, `la + Σ (l_i - 1) ≤ n`). -/
def LengthOk (r : Req) (n : Nat) : Prop :=
  match r.kind with
  | .cyclic n' => n = n'
  | .linear la => 1 ≤ la ∧ (∀ l ∈ r.lens, 1 ≤ l) ∧ la + growth r.lens ≤ n

/-- The hypotheses of the transform theorems, and the length. -/
def TransformOk (r : Req) (p : Params) : Prop :=
  1 < r.m ∧ Admissible r.m p.n p.w p.ninv ∧ p.winv % r.m = p.w ^ (p.n - 1) % r.m ∧ LengthOk r p.n

def Applicable (r : Req) : Cand → Prop
  | .direct => True
  | .nttStaged p => TransformOk r p
  | .radix2Staged p => TransformOk r p ∧ 2 ^ lg2 p.n = p.n
  | .conv8 p => r.kind = .cyclic 8 ∧ p.n = 8 ∧ NttConvolution.Accepts r.m p.w p.winv p.ninv

def lengthOkB (r : Req) (n : Nat) : Bool :=
  match r.kind with
  | .cyclic n' => n == n'
  | .linear la => 1 ≤ la && r.lens.all (1 ≤ ·) && la + growth r.lens ≤ n

def transformOkB (r : Req) (p : Params) : Bool :=
  1 < r.m && admissibleB r.m p.n p.w p.ninv && p.winv % r.m == powMod r.m p.w (p.n - 1) &&
    lengthOkB r p.n

def applicableB (r : Req) : Cand → Bool
  | .direct => true
  | .nttStaged p => transformOkB r p
  | .radix2Staged p => transformOkB r p && 2 ^ lg2 p.n == p.n
  | .conv8 p => r.kind == .cyclic 8 && p.n == 8 && admissibleB r.m 8 p.w p.ninv &&
      p.winv % r.m == powMod r.m p.w 7 && 0 < r.m && r.m ≤ 2 ^ 16

theorem lengthOkB_iff (r : Req) (n : Nat) : lengthOkB r n = true ↔ LengthOk r n := by
  unfold lengthOkB LengthOk
  split <;> simp [List.all_eq_true, and_assoc]

theorem transformOkB_iff (r : Req) (p : Params) : transformOkB r p = true ↔ TransformOk r p := by
  simp [transformOkB, TransformOk, admissibleB_iff, lengthOkB_iff, powMod_eq, and_assoc]

/-- The Boolean check is the applicability condition. -/
theorem applicableB_iff (r : Req) (c : Cand) : applicableB r c = true ↔ Applicable r c := by
  cases c with
  | direct => simp [applicableB, Applicable]
  | nttStaged p => exact transformOkB_iff r p
  | radix2Staged p => simp [applicableB, Applicable, transformOkB_iff]
  | conv8 p =>
    simp [applicableB, Applicable, NttConvolution.Accepts, admissibleB_iff, powMod_eq, and_assoc]

/-! ## Soundness of each candidate -/

theorem nttStep_eq {m : Nat} {p : Params} (hadm : Admissible m p.n p.w p.ninv)
    (hw : p.winv % m = p.w ^ (p.n - 1) % m) (y h : Nat → Nat) {k : Nat} (hk : k < p.n) :
    nttStep m p y h k = cconv p.n y h k % m := by
  unfold nttStep
  rw [intt_congr (fun j hj => by rw [tab_eq _ hj])]
  exact intt_mul_ntt hadm hw y h hk

theorem fftStep_eq {m : Nat} {p : Params} (hm : 1 < m) (hadm : Admissible m p.n p.w p.ninv)
    (hw : p.winv % m = p.w ^ (p.n - 1) % m) (h2 : 2 ^ lg2 p.n = p.n) (y h : Nat → Nat)
    {k : Nat} (hk : k < p.n) : fftStep m p y h k = cconv p.n y h k % m := by
  unfold fftStep
  generalize lg2 p.n = t at h2 ⊢
  rw [← h2] at hadm hw hk ⊢
  have := fftConv_cconv hm hadm hw y h hk
  rw [ifft_eq_intt (by omega) (turns_inv_of_admissible hm hadm hw) _ hk,
    intt_congr (fun j hj => by rw [tab_eq _ hj]), ← ifft_eq_intt (by omega)
      (turns_inv_of_admissible hm hadm hw) _ hk, this]

theorem conv8Step_eq {m : Nat} {p : Params} (h : NttConvolution.Accepts m p.w p.winv p.ninv) (y f : Nat → Nat)
    {k : Nat} (hk : k < 8) : conv8Step m p y f k = cconv 8 y f k % m := by
  have hm0 : 0 < m := h.2.2.1
  have hm : m ≤ 2 ^ 16 := h.2.2.2
  have hv : ∀ (z : Nat → Nat) j, (BitVec.ofNat 32 (z j % m)).toNat = z j % m :=
    fun z j => toNat_ofNat_lt (Nat.mod_lt _ hm0) hm
  have e := convProg_cconv (a := fun j => BitVec.ofNat 32 (y j % m))
    (b := fun j => BitVec.ofNat 32 (f j % m)) h (fun j _ => by rw [hv]; exact Nat.mod_lt _ hm0)
    (fun j _ => by rw [hv]; exact Nat.mod_lt _ hm0)
  have hy : (fun j => (BitVec.ofNat 32 (y j % m)).toNat) = fun j => y j % m := funext (hv y)
  have hf : (fun j => (BitVec.ofNat 32 (f j % m)).toNat) = fun j => f j % m := funext (hv f)
  unfold conv8Step words8
  rw [e, hy, hf]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk,
    Option.map_some', Option.getD_some]
  rw [toNat_ofNat_lt (Nat.mod_lt _ hm0) hm]
  exact cconv_mod_congr (fun j _ => Nat.mod_mod _ _) (fun j _ => Nat.mod_mod _ _) k

/-- From a step that returns the cyclic convolution modulo `m` below the transform length `n`,
with that length fitting the request, the chain returns the reference below the length of the
result. -/
theorem chain_sound {r : Req} {n : Nat} {st : (Nat → Nat) → (Nat → Nat) → Nat → Nat}
    (hst : ∀ y h k, k < n → st y h k = cconv n y h k % r.m) (hlen : LengthOk r n)
    (hs : Nat → Nat → Nat) (x : Nat → Nat) {k : Nat} (hk : k < r.outLen) :
    chainWith st hs 0 r.lens (r.start x) k % r.m = ref r hs x k := by
  unfold LengthOk at hlen
  unfold Req.outLen at hk
  unfold ref Req.start
  split at hlen
  · next n' hkind =>
    simp only [hkind] at hk
    subst hlen
    exact chainWith_mod hst hs r.lens 0 x x (fun _ _ => rfl) k hk
  · next la hkind =>
    simp only [hkind] at hk
    obtain ⟨hla, hl, hpad⟩ := hlen
    have hL : r.outLen = la + growth r.lens := by simp [Req.outLen, hkind]
    rw [chainWith_mod hst hs r.lens 0 _ _ (fun _ _ => rfl) k (by omega),
      chain_cconv_lconv (L := r.outLen) (by omega) hs r.lens 0 la _
        (fun j hj => trunc_zero _ hj) hla hl (by omega)]

/-- An applicable candidate returns the reference on every index of the result, for every
filter and every signal. -/
theorem run_sound {r : Req} {c : Cand} (h : Applicable r c) (hs : Nat → Nat → Nat)
    (x : Nat → Nat) {k : Nat} (hk : k < r.outLen) : run r c hs x k = ref r hs x k := by
  cases c with
  | direct => rfl
  | nttStaged p =>
    obtain ⟨_, hadm, hw, hlen⟩ := h
    exact chain_sound (fun y f _ hk' => nttStep_eq hadm hw y f hk') hlen hs x hk
  | radix2Staged p =>
    obtain ⟨⟨hm, hadm, hw, hlen⟩, h2⟩ := h
    exact chain_sound (fun y f _ hk' => fftStep_eq hm hadm hw h2 y f hk') hlen hs x hk
  | conv8 p =>
    obtain ⟨hkind, hn, hacc⟩ := h
    exact chain_sound (n := 8) (fun y f _ hk' => conv8Step_eq hacc y f hk')
      (by unfold LengthOk; rw [hkind]) hs x hk

/-! ## The selector -/

/-- The first element of least cost among `best :: cs`. -/
def argminFirst {α : Type} (cost : α → Nat) : α → List α → α
  | best, [] => best
  | best, c :: cs => argminFirst cost (if cost c < cost best then c else best) cs

theorem argminFirst_mem {α : Type} (cost : α → Nat) :
    ∀ (best : α) (cs : List α), argminFirst cost best cs = best ∨ argminFirst cost best cs ∈ cs
  | _, [] => Or.inl rfl
  | best, c :: cs => by
    simp only [argminFirst]
    split
    · rcases argminFirst_mem cost c cs with h | h
      · exact Or.inr (by rw [h]; exact List.mem_cons_self ..)
      · exact Or.inr (List.mem_cons_of_mem _ h)
    · rcases argminFirst_mem cost best cs with h | h
      · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem _ h)

theorem argminFirst_le {α : Type} (cost : α → Nat) :
    ∀ (best : α) (cs : List α), cost (argminFirst cost best cs) ≤ cost best ∧
      ∀ c ∈ cs, cost (argminFirst cost best cs) ≤ cost c
  | _, [] => ⟨Nat.le_refl _, fun _ h => nomatch h⟩
  | best, c :: cs => by
    simp only [argminFirst]
    by_cases hc : cost c < cost best
    · rw [if_pos hc]
      obtain ⟨h1, h2⟩ := argminFirst_le cost c cs
      refine ⟨by omega, fun d hd => ?_⟩
      rcases List.mem_cons.1 hd with rfl | hd
      · exact h1
      · exact h2 d hd
    · rw [if_neg hc]
      obtain ⟨h1, h2⟩ := argminFirst_le cost best cs
      refine ⟨h1, fun d hd => ?_⟩
      rcases List.mem_cons.1 hd with rfl | hd
      · omega
      · exact h2 d hd

/-- The selector: the applicable candidates, `direct` first, then the first one of least cost. -/
def select (r : Req) (cost : Req → Cand → Nat) : Cand :=
  argminFirst (cost r) .direct ((cands r).filter (applicableB r))

/-- The selector without the applicability filter (a negative control). -/
def selectNoFilter (r : Req) (cost : Req → Cand → Nat) : Cand :=
  argminFirst (cost r) .direct (cands r)

/-- The selected candidate is applicable. -/
theorem select_applicable (r : Req) (cost : Req → Cand → Nat) : Applicable r (select r cost) := by
  rcases argminFirst_mem (cost r) .direct ((cands r).filter (applicableB r)) with h | h
  · unfold select; rw [h]; trivial
  · exact (applicableB_iff _ _).1 (List.mem_filter.1 h).2

/-- Selector soundness: for every request, cost function, filters and signal, the selected
candidate returns the reference on every index of the result. -/
theorem select_sound (r : Req) (cost : Req → Cand → Nat) (hs : Nat → Nat → Nat) (x : Nat → Nat)
    {k : Nat} (hk : k < r.outLen) : run r (select r cost) hs x k = ref r hs x k :=
  run_sound (select_applicable r cost) hs x hk

/-- The selected candidate costs no more than `direct` and than every applicable candidate. -/
theorem select_le (r : Req) (cost : Req → Cand → Nat) :
    cost r (select r cost) ≤ cost r .direct ∧
      ∀ c ∈ cands r, Applicable r c → cost r (select r cost) ≤ cost r c := by
  have h := argminFirst_le (cost r) .direct ((cands r).filter (applicableB r))
  exact ⟨h.1, fun c hc ha => h.2 c (List.mem_filter.2 ⟨hc, (applicableB_iff r c).2 ha⟩)⟩

/-- The fallback: `direct` is always applicable, and it is selected when no other candidate is. -/
theorem select_fallback (r : Req) (cost : Req → Cand → Nat)
    (h : ∀ c ∈ cands r, ¬ Applicable r c) : Applicable r .direct ∧ select r cost = .direct := by
  refine ⟨trivial, ?_⟩
  have : (cands r).filter (applicableB r) = [] :=
    List.filter_eq_nil_iff.2 fun c hc => by
      rw [applicableB_iff]; exact h c hc
  unfold select; rw [this]; rfl

end ConvCostModel
