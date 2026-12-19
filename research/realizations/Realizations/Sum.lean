import Realizations.Substitution

/-!
# Case (b): equal results by different algorithms

The model is `List.sum`. Two algorithms, written once for any type with `+` and `0`:

* `sumLeft`: left to right, `foldl`;
* `sumPairwise`: add adjacent pairs, and repeat until at most one element is left.

Both equal the model wherever `+` is associative with `0` as identity (`sumLeft_eq`,
`sumPairwise_eq`); instances are `Int` and wrapping 32-bit words (`UInt32`). The laws are
hypotheses, so the theorems say nothing about a type where they fail (binary32 `+` is not
associative; nothing here is about floating point).

A third algorithm, `sumRight` (`foldr`, which is `List.sum` itself), is correct and **not
declared**: control N4.
-/

namespace Realizations.Sum

open Evidentc.Outcomes Realizations
open Evident.Verification.Assurance (Claim Status)

variable {α : Type} [Add α] [Zero α]

/-- The associativity and identity laws the theorems need. -/
structure Laws (α : Type) [Add α] [Zero α] : Prop where
  assoc : ∀ a b c : α, a + b + c = a + (b + c)
  zero_add : ∀ a : α, 0 + a = a
  add_zero : ∀ a : α, a + 0 = a

def sumLeft (xs : List α) : α := xs.foldl (· + ·) 0

/-- Adjacent pairs added: `[a, b, c, d, e]` to `[a + b, c + d, e]`. -/
def pairUp : List α → List α
  | a :: b :: rest => (a + b) :: pairUp rest
  | l => l

omit [Zero α] in
theorem pairUp_length_lt : ∀ (a b : α) (rest : List α),
    (pairUp (a :: b :: rest)).length < (a :: b :: rest).length
  | _, _, [] => by simp [pairUp]
  | _, _, [_] => by simp [pairUp]
  | _, _, c :: d :: rest => by
    have := pairUp_length_lt c d rest
    simp only [pairUp, List.length_cons] at *
    omega

/-- Pairwise rounds with a fuel argument, so that the kernel can evaluate it (`decide`). The
branch `0, a :: _ :: _` is not reached from `sumPairwise` (`go_eq`). -/
def go : Nat → List α → α
  | _, [] => 0
  | _, [a] => a
  | 0, a :: _ :: _ => a
  | n + 1, a :: b :: rest => go n (pairUp (a :: b :: rest))

def sumPairwise (xs : List α) : α := go xs.length xs

/-- `foldr`, the definition of `List.sum`. Correct, and not declared (N4). -/
def sumRight (xs : List α) : α := xs.foldr (· + ·) 0

theorem foldl_eq (L : Laws α) : ∀ (acc : α) (xs : List α), xs.foldl (· + ·) acc = acc + xs.sum
  | acc, [] => by simp [L.add_zero]
  | acc, x :: xs => by
    simp only [List.foldl_cons, List.sum_cons]
    rw [foldl_eq L (acc + x) xs, L.assoc]

theorem sumLeft_eq (L : Laws α) (xs : List α) : sumLeft xs = xs.sum := by
  simp [sumLeft, foldl_eq L, L.zero_add]

theorem pairUp_sum (L : Laws α) : ∀ xs : List α, (pairUp xs).sum = xs.sum
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest => by
    simp only [pairUp, List.sum_cons, pairUp_sum L rest, L.assoc]

theorem go_eq (L : Laws α) : ∀ (n : Nat) (xs : List α), xs.length ≤ n + 1 → go n xs = xs.sum
  | _, [], _ => by simp [go]
  | _, [a], _ => by simp [go, L.add_zero]
  | 0, _ :: _ :: _, h => by simp at h
  | n + 1, a :: b :: rest, h => by
    have hl := pairUp_length_lt a b rest
    rw [go, go_eq L n _ (by simp only [List.length_cons] at h hl ⊢; omega), pairUp_sum L]

theorem sumPairwise_eq (L : Laws α) (xs : List α) : sumPairwise xs = xs.sum :=
  go_eq L _ xs (Nat.le_succ _)

theorem sumRight_eq (xs : List α) : sumRight xs = xs.sum := rfl

theorem intLaws : Laws Int := ⟨Int.add_assoc, Int.zero_add, Int.add_zero⟩
theorem u32Laws : Laws UInt32 := ⟨UInt32.add_assoc, UInt32.zero_add, UInt32.add_zero⟩

/-! ## Realizations, need and table -/

variable [DecidableEq α]

/-- The declaration every sum realization makes: every list, no failure, the model's value. -/
def sumDecl : Decl (List α) α Unit where
  space _ := true
  failures := []
  success xs v := v == xs.sum
  successWitness := some ([], 0)

def claimOf (id ev : String) (st : Status) : Claim :=
  { id, status := st, evidence := ev, scope := "every list; equal to List.sum", premises := [],
    assumptions := [] }

def realize (name : String) (f : List α → α) (st : Status) (ev : String) :
    Realization (List α) α Unit :=
  { name, claim := claimOf "sum_exact" ev st, decl := sumDecl, impl := fun xs => .ok (f xs) }

theorem realize_sound {name : String} {f : List α → α} {st : Status} {ev : String}
    (h : ∀ xs, f xs = xs.sum) : (realize name f st ev).Sound := by
  refine ⟨fun _ _ _ _ he => by simp [realize] at he, fun x _ v hv => ?_⟩
  simp only [realize, Outcome.ok.injEq] at hv
  subst hv
  simp [realize, sumDecl, Decl.expected, firstCase, h]

/-- The consumer's need: every list, no failure, the model's value, proven. -/
def needExact : Need (List α) α :=
  { name := "sum_exact/all", req := ⟨fun _ => true, [], true⟩, accept := fun xs v => v == xs.sum,
    status := .proven }

theorem compatible_of_sumDecl {name : String} {f : List α → α} {ev : String} :
    Compatible needExact (realize name f .proven ev) where
  covers _ _ := rfl
  failures _ _ c h := by simp [realize, sumDecl, firstCase] at h
  accuracy _ _ _ v h := h
  status := Evident.Verification.Assurance.Status.le_refl _

def left (α) [Add α] [Zero α] [DecidableEq α] : Realization (List α) α Unit :=
  realize "sumLeft" sumLeft .proven "Realizations.Sum.sumLeft_eq"
def pairwise (α) [Add α] [Zero α] [DecidableEq α] : Realization (List α) α Unit :=
  realize "sumPairwise" sumPairwise .proven "Realizations.Sum.sumPairwise_eq"
def right (α) [Add α] [Zero α] [DecidableEq α] : Realization (List α) α Unit :=
  realize "sumRight" sumRight .proven "Realizations.Sum.sumRight_eq"
/-- N5: the same algorithm, with a claim that was only tested. -/
def pairwiseTested (α) [Add α] [Zero α] [DecidableEq α] : Realization (List α) α Unit :=
  realize "sumPairwiseTested" sumPairwise .tested "a sample (status as recorded)"

/-- The declared table: pairwise for left-to-right, for the need `sum_exact/all`. Only this. -/
def table (L : Laws α) : List (Subst (List α) α Unit) :=
  [{ src := "sumLeft", need := needExact, dst := pairwise α,
     relation := "Realizations.Sum.sumPairwise_eq",
     sound := realize_sound (sumPairwise_eq L), compatible := compatible_of_sumDecl }]

end Realizations.Sum
