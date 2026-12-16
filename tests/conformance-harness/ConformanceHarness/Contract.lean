/-!
# Comparator contracts

A test specification names, for each operation, the contract under which a target's
observation is compared with the expected one. An observation is a list of 32-bit words (the
encoded results of one call) or a failure that the target reported.

* `exactBits`: the same words.
* `nanEqual`: the equality of `scripts/f32_results.rs` on binary32 words: equal bits when
  neither word is a NaN, and both NaNs otherwise, whatever their bits.
* `ulps k`: neither word is a NaN and they are at most `k` steps apart on the ordered line of
  binary32 values (with `+0` and `-0` at the same point).
* `declaredFailure`: the model declares that the call fails; the target must report a failure.

Every contract except `declaredFailure` rejects a failure, and `declaredFailure` rejects every
value, so a target that fails cannot pass a value case and the reverse.
-/

namespace ConformanceHarness

/-- The bit pattern is a binary32 NaN: exponent field all ones, nonzero trailing significand. -/
def isNaN (w : UInt32) : Bool := (w &&& 0x7fffffff) > 0x7f800000

/-- The equality of `scripts/f32_results.rs` (`same`). -/
def sameUpToNaN (a b : UInt32) : Bool :=
  if isNaN a || isNaN b then isNaN a && isNaN b else a == b

/-- The position of a binary32 pattern on the ordered line of values: `2^31` for both zeros,
above it for positive and below it for negative patterns. Meaningful for patterns that are not
NaNs. -/
def key (w : UInt32) : Nat :=
  if w >>> 31 == 1 then 2 ^ 31 - (w &&& 0x7fffffff).toNat else 2 ^ 31 + w.toNat

/-- The number of steps between two patterns on that line. -/
def ulpDist (a b : UInt32) : Nat :=
  if key a ≤ key b then key b - key a else key a - key b

/-- Neither pattern is a NaN, and they are at most `k` steps apart. -/
def withinUlps (k : Nat) (a b : UInt32) : Bool :=
  !isNaN a && !isNaN b && decide (ulpDist a b ≤ k)

/-- A comparator contract. -/
inductive Contract where
  | exactBits
  | nanEqual
  | ulps (k : Nat)
  | declaredFailure
  deriving DecidableEq, Repr

/-- The name of the contract in a test specification, the table and a record (`runner/harness.rs`
parses the same names). -/
def Contract.name : Contract → String
  | .exactBits => "exact-bits"
  | .nanEqual => "nan-equal"
  | .ulps k => s!"ulps:{k}"
  | .declaredFailure => "declared-failure"

/-- An observation of one call: the result words, or a failure that the target reported. -/
inductive Obs where
  | value (ws : List UInt32)
  | failure
  deriving DecidableEq, Repr

/-- Two word lists of the same length that agree word by word. -/
def wordsAgree (f : UInt32 → UInt32 → Bool) : List UInt32 → List UInt32 → Bool
  | [], [] => true
  | a :: as, b :: bs => f a b && wordsAgree f as bs
  | _, _ => false

/-- The comparison of one word under a contract. -/
def Contract.word : Contract → UInt32 → UInt32 → Bool
  | .exactBits => fun a b => a == b
  | .nanEqual => sameUpToNaN
  | .ulps k => withinUlps k
  | .declaredFailure => fun _ _ => false

/-- The contract accepts the observation `got` where `want` is expected. -/
def Contract.accepts (c : Contract) (want got : Obs) : Bool :=
  match c, want, got with
  | .declaredFailure, .failure, .failure => true
  | .declaredFailure, _, _ => false
  | c, .value e, .value g => wordsAgree c.word e g
  | _, _, _ => false

theorem sameUpToNaN_refl (a : UInt32) : sameUpToNaN a a = true := by
  unfold sameUpToNaN
  cases isNaN a <;> simp

theorem sameUpToNaN_symm (a b : UInt32) : sameUpToNaN a b = sameUpToNaN b a := by
  unfold sameUpToNaN
  cases ha : isNaN a <;> cases hb : isNaN b <;> simp
  exact Bool.eq_iff_iff.mpr ⟨fun h => by simp_all, fun h => by simp_all⟩

/-- Where the expected word is not a NaN, `nanEqual` is bit equality. -/
theorem eq_of_sameUpToNaN {a b : UInt32} (ha : isNaN a = false) (h : sameUpToNaN a b = true) :
    a = b := by
  unfold sameUpToNaN at h
  cases hb : isNaN b <;> simp_all

/-- A NaN never equals a value that is not a NaN, in either order. -/
theorem sameUpToNaN_nan_value {a b : UInt32} (ha : isNaN a = true) (hb : isNaN b = false) :
    sameUpToNaN a b = false ∧ sameUpToNaN b a = false := by
  unfold sameUpToNaN
  simp [ha, hb]

/-- A tolerance never accepts a NaN, on either side. -/
theorem withinUlps_nan {k : Nat} {a b : UInt32} (h : isNaN a = true ∨ isNaN b = true) :
    withinUlps k a b = false := by
  unfold withinUlps
  rcases h with h | h <;> simp [h]

theorem withinUlps_mono {k k' : Nat} {a b : UInt32} (hk : k ≤ k')
    (h : withinUlps k a b = true) : withinUlps k' a b = true := by
  unfold withinUlps at *
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at *
  exact ⟨h.1, Nat.le_trans h.2 hk⟩

theorem wordsAgree_length {f : UInt32 → UInt32 → Bool} :
    ∀ {e g : List UInt32}, wordsAgree f e g = true → e.length = g.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by
    simp only [wordsAgree, Bool.and_eq_true] at h
    simp [wordsAgree_length h.2]
  | [], _ :: _, h => by simp [wordsAgree] at h
  | _ :: _, [], h => by simp [wordsAgree] at h

theorem wordsAgree_mono {f f' : UInt32 → UInt32 → Bool}
    (hf : ∀ a b, f a b = true → f' a b = true) :
    ∀ {e g : List UInt32}, wordsAgree f e g = true → wordsAgree f' e g = true
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by
    simp only [wordsAgree, Bool.and_eq_true] at *
    exact ⟨hf _ _ h.1, wordsAgree_mono hf h.2⟩
  | [], _ :: _, h => by simp [wordsAgree] at h
  | _ :: _, [], h => by simp [wordsAgree] at h

/-- A contract never accepts word lists of different lengths. -/
theorem accepts_value_length {c : Contract} {e g : List UInt32}
    (h : c.accepts (.value e) (.value g) = true) : e.length = g.length := by
  cases c <;> simp [Contract.accepts] at h <;> exact wordsAgree_length h

/-- What exact bits accept, the equality up to NaN accepts too. -/
theorem accepts_exactBits_nanEqual {want got : Obs}
    (h : Contract.exactBits.accepts want got = true) : Contract.nanEqual.accepts want got = true := by
  cases want <;> cases got <;> simp [Contract.accepts] at *
  exact wordsAgree_mono (fun a b hab => by
    simp [Contract.word] at hab; subst hab; exact sameUpToNaN_refl a) h

/-- A declared failure is never met by a value. -/
theorem declaredFailure_rejects_value (want : Obs) (g : List UInt32) :
    Contract.declaredFailure.accepts want (.value g) = false := by
  cases want <;> rfl

/-- Only a declared failure accepts a failure. -/
theorem accepts_failure {c : Contract} {want : Obs} (h : c.accepts want .failure = true) :
    c = .declaredFailure ∧ want = .failure := by
  cases c <;> cases want <;> simp [Contract.accepts] at h ⊢

end ConformanceHarness
