import Realizations.Substitution

/-!
# Case (a): the same computation in two layouts (after fixture C)

The model is one function on a byte, `satAdd A c = min (c + A) 255`, applied to every byte of
a stream of 4-byte groups (`modelStream`).

* The **per-byte form** (CPU-shaped) is `modelStream` itself.
* The **per-word form** (GPU-shaped) packs each group into one 32-bit word, `pack`, applies
  `perWord`, which calls `satAdd` on each byte of the word, and unpacks. It does not restate
  `satAdd`. Its realization declares a failure of kind `resource` when the stream has more
  words than a dispatch limit (fixture C: one invocation per word, a 1-D dispatch).

The relation is `perWord_lane` / `perWordStream_eq`: on bytes below 256, the per-word form
equals the model, for every `A`. The proofs use `omega` only (no `bv_decide`).

The words are natural numbers below `2^32`, so this is a model of the layout; the WGSL, the
host packing code and the GPU are not touched here.
-/

namespace Realizations.Bytes

open Evidentc.Outcomes Realizations
open Evident.Verification.Assurance (Claim Status)

/-- The model: one byte. -/
def satAdd (A c : Nat) : Nat := min (c + A) 255

abbrev Quad := Nat × Nat × Nat × Nat

def quadMap (f : Nat → Nat) : Quad → Quad
  | (a, b, c, d) => (f a, f b, f c, f d)

/-- The model on a stream: every byte. -/
def modelStream (A : Nat) (qs : List Quad) : List Quad := qs.map (quadMap (satAdd A))

def pack : Quad → Nat
  | (a, b, c, d) => a + 256 * b + 65536 * c + 16777216 * d

def byte (j w : Nat) : Nat := w / 256 ^ j % 256

def unpack (w : Nat) : Quad := (byte 0 w, byte 1 w, byte 2 w, byte 3 w)

/-- The per-word form: `satAdd` on each byte of a word, packed again. -/
def perWord (A w : Nat) : Nat :=
  satAdd A (byte 0 w) + 256 * satAdd A (byte 1 w) + 65536 * satAdd A (byte 2 w) +
    16777216 * satAdd A (byte 3 w)

def bytesOk : Quad → Bool
  | (a, b, c, d) => a < 256 && b < 256 && c < 256 && d < 256

theorem satAdd_le (A c : Nat) : satAdd A c ≤ 255 := Nat.min_le_right _ _

/-- **The relation of the two layouts**, one word. -/
theorem perWord_lane (A : Nat) (q : Quad) (h : bytesOk q = true) :
    unpack (perWord A (pack q)) = quadMap (satAdd A) q := by
  obtain ⟨a, b, c, d⟩ := q
  simp only [bytesOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨ha, hb⟩, hc⟩, hd⟩ := h
  have h0 : byte 0 (a + 256 * b + 65536 * c + 16777216 * d) = a := by simp [byte]; omega
  have h1 : byte 1 (a + 256 * b + 65536 * c + 16777216 * d) = b := by simp [byte]; omega
  have h2 : byte 2 (a + 256 * b + 65536 * c + 16777216 * d) = c := by simp [byte]; omega
  have h3 : byte 3 (a + 256 * b + 65536 * c + 16777216 * d) = d := by simp [byte]; omega
  simp only [perWord, pack, h0, h1, h2, h3, unpack, quadMap]
  have s0 := satAdd_le A a
  have s1 := satAdd_le A b
  have s2 := satAdd_le A c
  have s3 := satAdd_le A d
  generalize satAdd A a = x0 at *
  generalize satAdd A b = x1 at *
  generalize satAdd A c = x2 at *
  generalize satAdd A d = x3 at *
  simp only [byte, Prod.mk.injEq]
  omega

/-- The per-word form on a stream. -/
def perWordStream (A : Nat) (qs : List Quad) : List Quad := qs.map fun q => unpack (perWord A (pack q))

theorem perWordStream_eq (A : Nat) (qs : List Quad) (h : qs.all bytesOk = true) :
    perWordStream A qs = modelStream A qs := by
  simp only [perWordStream, modelStream]
  apply List.map_congr_left
  intro q hq
  exact perWord_lane A q (List.all_eq_true.1 h q hq)

/-! ## Realizations, needs and table -/

def claimOf (st : Status) (ev scope : String) : Claim :=
  { id := "sat_add_stream", status := st, evidence := ev, scope, premises := [], assumptions := [] }

/-- The per-byte form: every stream of bytes, no failure. -/
def perByte (A : Nat) : Realization (List Quad) (List Quad) Unit where
  name := "perByte"
  claim := claimOf .proven "definition (the model)" "bytes below 256"
  decl := { space := fun qs => qs.all bytesOk, failures := [],
            success := fun qs v => v == modelStream A qs, successWitness := some ([], []) }
  impl qs := .ok (modelStream A qs)

/-- The dispatch-limit failure: more words than `limit`. -/
def dispatchLimit (limit : Nat) : FailureCase (List Quad) Unit :=
  { name := "dispatch_limit", kind := .resource, applies := fun qs => decide (limit < qs.length),
    payload := fun _ => (), witness := List.replicate (limit + 1) (0, 0, 0, 0) }

/-- The per-word form, with its dispatch limit as a declared failure. -/
def perWordR (A limit : Nat) : Realization (List Quad) (List Quad) Unit where
  name := "perWord"
  claim := claimOf .proven "Realizations.Bytes.perWordStream_eq" "bytes below 256"
  decl := { space := fun qs => qs.all bytesOk, failures := [dispatchLimit limit],
            success := fun qs v => v == modelStream A qs, successWitness := some ([], []) }
  impl qs := if limit < qs.length then .err "dispatch_limit" () else .ok (perWordStream A qs)

/-- N1: the per-word form without the failure, declared only up to the limit; **the same claim
id**, status proven. -/
def perWordUnchecked (A limit : Nat) : Realization (List Quad) (List Quad) Unit where
  name := "perWordUnchecked"
  claim := claimOf .proven "Realizations.Bytes.perWordStream_eq" "bytes below 256, at most limit words"
  decl := { space := fun qs => qs.all bytesOk && decide (qs.length ≤ limit), failures := [],
            success := fun qs v => v == modelStream A qs, successWitness := some ([], []) }
  impl qs := .ok (perWordStream A qs)

theorem perWordR_sound (A limit : Nat) : (perWordR A limit).Sound := by
  refine ⟨fun qs _ n e he => ?_, fun qs hs v hv => ?_⟩
  · simp only [perWordR] at he
    by_cases hl : limit < qs.length
    · simp only [hl, ite_true, Outcome.err.injEq] at he
      cases e
      simp [perWordR, Decl.expected, firstCase, dispatchLimit, hl, ← he.1]
    · simp [hl] at he
  · simp only [perWordR] at hv
    by_cases hl : limit < qs.length
    · simp [hl] at hv
    · simp only [hl, ite_false, Outcome.ok.injEq] at hv
      subst hv
      simp [perWordR, Decl.expected, firstCase, dispatchLimit, hl,
        perWordStream_eq A qs hs]

/-- The need of a consumer whose streams have at most `limit` words: no failure allowed. -/
def needWithin (A limit : Nat) : Need (List Quad) (List Quad) :=
  { name := "sat_add_stream/within_limit",
    req := ⟨fun qs => qs.all bytesOk && decide (qs.length ≤ limit), [], true⟩,
    accept := fun qs v => v == modelStream A qs, status := .proven }

/-- The need of a consumer with streams of any length: no failure allowed. -/
def needAny (A : Nat) : Need (List Quad) (List Quad) :=
  { name := "sat_add_stream/any_length", req := ⟨fun qs => qs.all bytesOk, [], true⟩,
    accept := fun qs v => v == modelStream A qs, status := .proven }

theorem perWordR_compatible_within (A limit : Nat) :
    Compatible (needWithin A limit) (perWordR A limit) where
  covers qs h := by
    simp only [needWithin, Bool.and_eq_true] at h
    exact h.1
  failures qs h c hc := by
    simp only [needWithin, Bool.and_eq_true, decide_eq_true_eq] at h
    simp [perWordR, firstCase, dispatchLimit] at hc
    omega
  accuracy _ _ _ _ h := h
  status := Evident.Verification.Assurance.Status.le_refl _

/-- N3 (a): the per-word form with a dispatch limit is not compatible with a need over streams
of any length. -/
theorem perWordR_not_compatible_any (A limit : Nat) : ¬ Compatible (needAny A) (perWordR A limit) := by
  intro hc
  have hx : (needAny A).req.space (List.replicate (limit + 1) (0, 0, 0, 0)) = true := by
    simp [needAny, bytesOk]
  have := hc.failures _ hx (dispatchLimit limit)
    (by simp [perWordR, firstCase, dispatchLimit])
  simp [needAny] at this

/-- N1 (a): the unchecked per-word form, with the same claim id, does not cover a need over
streams of any length. -/
theorem perWordUnchecked_not_compatible_any (A limit : Nat) :
    ¬ Compatible (needAny A) (perWordUnchecked A limit) := by
  intro hc
  have hx : (needAny A).req.space (List.replicate (limit + 1) (0, 0, 0, 0)) = true := by
    simp [needAny, bytesOk]
  have := hc.covers _ hx
  simp [perWordUnchecked, bytesOk] at this
  omega

/-- Fixture C's 1-D dispatch limit, in words. -/
def fixtureCLimit : Nat := 4194240

theorem perWordR_not_compatible_any_fixtureC (A : Nat) :
    ¬ Compatible (needAny A) (perWordR A fixtureCLimit) := perWordR_not_compatible_any A _

/-- The declared table: the per-word form for the per-byte form, for the need within the limit. -/
def table (A limit : Nat) : List (Subst (List Quad) (List Quad) Unit) :=
  [{ src := "perByte", need := needWithin A limit, dst := perWordR A limit,
     relation := "Realizations.Bytes.perWordStream_eq", sound := perWordR_sound A limit,
     compatible := perWordR_compatible_within A limit }]

end Realizations.Bytes
