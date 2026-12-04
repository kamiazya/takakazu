import ContractShrinking.Contract
import ContractShrinking.Runs
import BoundedU32.Kernel

/-!
# The instance: a mutant of the kernel of experiments/bounded-u32

The kernel `bounded_u32_try` of experiments/bounded-u32 takes a candidate `r` and a bound
and returns two words, the value `r % bound` and whether the candidate is accepted
(`BoundedU32.tryWords`). Its contract here (`spec`) has a real precondition: for a bound
that is not `0`, the result has two words and the value is below the bound. With the bound
`0` no value is below the bound, so the postcondition fails there for every subject, and the
contract says nothing: an input with the bound `0` violates the postcondition without being
a counterexample. The reference satisfies the contract (`reference_sound`).

The failing subject is a mutant with a planted fault (`mutantProgram`): the divisor of the
value is `bound + 1` instead of `bound` (with `0` replaced by `1`, as the IR requires of a
divisor). It is a program of the IR of the shared library, equal to the function
`mutantWords` on every input (`mutantProgram_eval`), and lowered to Rust by the checked
lowering (`mutantRust_eval`). It is the kernel's program with that one change
(`mutantProgram_eq`), and its second word is that of the reference (`mutant_accept`).

Inputs are pairs `(r, bound)`. The candidates of a word `w` are `0`, `w / 2` and `w - 1`,
those of them below `w` (`shrinkWord`); the candidates of a pair replace the candidate
first, then the bound (`shrinkPair`). The measure `size` is the sum of the two words, and
every candidate decreases it (`shrinkPair_decreasing`), so `shrinkInput`, which gives the
search a fuel of the measure of the input, always stops at a local minimum
(`shrinkInput_sound`).

`exactProblem` is a second problem over the same inputs and candidates: the contract
`exactSpec` asks for the output of the reference.
-/

namespace ContractShrinking

open Evidentc

/-- An input of the kernel: the candidate and the bound. -/
abbrev Input := BitVec 32 × BitVec 32

/-- The contract: for a bound that is not `0`, two words, the first below the bound. -/
def spec : ContractVacuity.Spec Input (List (BitVec 32)) where
  pre x := x.2 ≠ 0
  post x ws := ws.length = 2 ∧ ws.headD 0 < x.2

instance : DecidablePred spec.pre := fun x => inferInstanceAs (Decidable (x.2 ≠ 0))

instance (x : Input) (ws : List (BitVec 32)) : Decidable (spec.post x ws) :=
  inferInstanceAs (Decidable (ws.length = 2 ∧ ws.headD 0 < x.2))

/-- The reference of experiments/bounded-u32 on a pair. -/
def reference (x : Input) : List (BitVec 32) := BoundedU32.tryWords x.1 x.2

/-- The contract is sound for the reference. -/
theorem reference_sound : spec.Sound reference := by
  intro x hx
  have hx : x.2 ≠ 0 := hx
  show (BoundedU32.tryWords x.1 x.2).length = 2 ∧ (BoundedU32.tryWords x.1 x.2).headD 0 < x.2
  unfold BoundedU32.tryWords
  split
  · exact ⟨rfl, by show (0 : BitVec 32) < x.2; bv_omega⟩
  · exact ⟨rfl, by show x.1 % x.2 < x.2; exact BitVec.umod_lt _ (by bv_omega)⟩

/-- With the bound `0` the postcondition fails for every output: such an input violates the
postcondition whatever the subject, and is not a counterexample of anything. -/
theorem post_bound_zero (r : BitVec 32) (ws : List (BitVec 32)) : ¬ spec.post (r, 0) ws := by
  rintro ⟨_, h⟩
  exact absurd h (by show ¬ ws.headD 0 < (0 : BitVec 32); bv_omega)

/-! ## The mutant -/

/-- The planted fault: `bound + 1` where the kernel has `bound`, with `0` replaced by `1`. -/
def mutantDivisor : Ir.Expr :=
  .select .eq (.add (.var "bound") (.lit 1)) (.lit 0) (.lit 1) (.add (.var "bound") (.lit 1))

open Ir in
/-- The kernel `BoundedU32.tryProgram` with `mutantDivisor` as the divisor of the value. The
second result is unchanged. -/
def mutantProgram : ArrayProgram where
  params := ["r", "bound"]
  body := []
  results := [
    .rem (.var "r") mutantDivisor,
    .select .lt (.var "r")
      (.rem (.add (.xor (.var "bound") (.lit 0xFFFFFFFF)) (.lit 1)) BoundedU32.divisor)
      (.lit 0) (.lit 1)]

theorem mutantProgram_checked : mutantProgram.checked = true := by decide

/-- The mutant is the kernel with one change: the first result of the kernel is
`r % BoundedU32.divisor`, and the mutant is the kernel with `r % mutantDivisor` in its
place. -/
theorem mutantProgram_eq :
    BoundedU32.tryProgram.results.head? = some (.rem (.var "r") BoundedU32.divisor) ∧
      mutantProgram = { BoundedU32.tryProgram with
        results := .rem (.var "r") mutantDivisor :: BoundedU32.tryProgram.results.tail } :=
  ⟨rfl, rfl⟩

/-- The two words of the mutant. -/
def mutantWords (r u : BitVec 32) : List (BitVec 32) :=
  [r % (if u + 1 = 0 then 1 else u + 1), if u < 2 then 1 else if r ≥ -u % u then 1 else 0]

/-- The mutant as a function of a pair: the subject of the shrinking problem. -/
def mutant (x : Input) : List (BitVec 32) := mutantWords x.1 x.2

/-- The mutant program returns the words of `mutantWords` on every candidate and bound. -/
theorem mutantProgram_eval (r u : BitVec 32) :
    mutantProgram.eval [r, u] = some (mutantWords r u) := by
  have hp : mutantProgram.params.Nodup ∧ [r, u].length = mutantProgram.params.length :=
    ⟨by decide, rfl⟩
  rw [Ir.ArrayProgram.eval, if_pos hp]
  by_cases h0 : u = 0
  · subst h0
    simp [mutantProgram, mutantDivisor, BoundedU32.divisor, mutantWords, Ir.paramEnv,
      Ir.execStmts, Ir.Expr.eval, Ir.Env.lookup, Ir.CmpOp.apply, BitVec.ult_eq_decide]
  · by_cases h1 : u = 1
    · subst h1
      simp [mutantProgram, mutantDivisor, BoundedU32.divisor, mutantWords, Ir.paramEnv,
        Ir.execStmts, Ir.Expr.eval, Ir.Env.lookup, Ir.CmpOp.apply, BitVec.ult_eq_decide]
    · have h2 : ¬ u < 2 := by bv_omega
      have hb : (u == 0) = false := by simpa using h0
      simp only [mutantProgram, mutantDivisor, BoundedU32.divisor, mutantWords, Ir.paramEnv,
        Ir.execStmts, Ir.Expr.eval, Ir.Env.lookup, Ir.CmpOp.apply, List.zip_cons_cons,
        List.zip_nil_right, List.map_cons, List.map_nil, List.mapM_cons, List.mapM_nil,
        Option.bind_eq_bind, Option.some_bind, Option.pure_def, Option.map_some', hb,
        Bool.false_eq_true, if_false, if_true, BoundedU32.xor_add_eq_neg,
        BitVec.ult_eq_decide_lt, String.reduceEq, ite_true, ite_false, h2, beq_iff_eq]
      have h0' : ¬ u = 0#32 := h0
      by_cases hr : r < -u % u
      · simp [hr, BitVec.not_le.mpr hr, h0']
      · simp [hr, BitVec.not_lt.mp hr, h0']

/-- The mutant leaves the second word of the reference unchanged. -/
theorem mutant_accept (x : Input) : (mutant x)[1]? = (reference x)[1]? := by
  unfold mutant mutantWords reference BoundedU32.tryWords
  by_cases h : x.2 < 2
  · rw [if_pos h, if_pos h]; rfl
  · rw [if_neg h, if_neg h]; rfl

/-- The fault on natural numbers: on an input in the precondition, the mutant violates the
postcondition exactly when the candidate modulo `bound + 1` is the bound; with the largest
bound, never. -/
theorem mutant_fails_iff (x : Input) (hx : spec.pre x) :
    ¬ spec.post x (mutant x) ↔
      x.2.toNat + 1 < 2 ^ 32 ∧ x.1.toNat % (x.2.toNat + 1) = x.2.toNat := by
  obtain ⟨r, u⟩ := x
  have hu : u ≠ 0 := hx
  show ¬ ((mutantWords r u).length = 2 ∧ (mutantWords r u).headD 0 < u) ↔ _
  have hlen : (mutantWords r u).length = 2 := rfl
  have hhead : (mutantWords r u).headD 0 = r % (if u + 1 = 0 then 1 else u + 1) := rfl
  rw [hhead, BitVec.lt_def, BitVec.toNat_umod]
  simp only [hlen, true_and, Nat.not_lt]
  have hlt := u.isLt
  by_cases hmax : u.toNat + 1 < 2 ^ 32
  · have hne : u + 1 ≠ 0 := by bv_omega
    have hval : (u + 1).toNat = u.toNat + 1 := by bv_omega
    rw [if_neg hne, hval]
    have := Nat.mod_lt r.toNat (show 0 < u.toNat + 1 by omega)
    constructor
    · intro h; exact ⟨hmax, by omega⟩
    · intro h; omega
  · have he : u + 1 = 0 := by bv_omega
    rw [if_pos he]
    have h1 : (1 : BitVec 32).toNat = 1 := rfl
    have hpos : 0 < u.toNat := by bv_omega
    rw [h1, Nat.mod_one]
    constructor
    · intro h; omega
    · intro h; exact absurd h.1 hmax

/-! ## The Rust function of the mutant -/

def mutantFnName : String := "bounded_u32_try_mutant"

/-- The Rust AST of the mutant, by the lowering of the shared library. -/
def mutantRust : Rust.ArrayFnDef := mutantProgram.toRust mutantFnName

theorem mutantProgram_toRust? : mutantProgram.toRust? mutantFnName = .ok mutantRust := by
  unfold Ir.ArrayProgram.toRust?
  rw [if_pos mutantProgram_checked]
  rfl

/-- The Rust function `bounded_u32_try_mutant` returns the words of `mutantWords` on every
candidate and bound. -/
theorem mutantRust_eval (r u : BitVec 32) :
    mutantRust.eval [r, u] = some (mutantWords r u) := by
  rw [mutantProgram.toRust?_eval mutantFnName mutantRust mutantProgram_toRust?,
    mutantProgram_eval]

/-! ## Candidates, measure and the shrinker of the instance -/

/-- The candidates of a word: `0`, half of it and its predecessor, those below the word. -/
def shrinkWord (w : BitVec 32) : List (BitVec 32) :=
  ([0, w >>> 1, w - 1] : List (BitVec 32)).filter (fun c => decide (c < w))

/-- The candidates of a pair: a smaller candidate with the same bound, then a smaller bound
with the same candidate. -/
def shrinkPair (x : Input) : List Input :=
  (shrinkWord x.1).map (fun c => (c, x.2)) ++ (shrinkWord x.2).map (fun c => (x.1, c))

/-- The measure: the sum of the two words as natural numbers. -/
def size (x : Input) : Nat := x.1.toNat + x.2.toNat

theorem shrinkWord_lt {w c : BitVec 32} (h : c ∈ shrinkWord w) : c.toNat < w.toNat := by
  have := (List.mem_filter.mp h).2
  exact BitVec.lt_def.mp (by simpa using this)

/-- Every candidate of a pair is strictly smaller in the measure. -/
theorem shrinkPair_decreasing : ∀ x, ∀ c ∈ shrinkPair x, size c < size x := by
  intro x c hc
  rcases List.mem_append.mp hc with h | h
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp h
    have := shrinkWord_lt hw
    show w.toNat + x.2.toNat < x.1.toNat + x.2.toNat
    omega
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp h
    have := shrinkWord_lt hw
    show x.1.toNat + w.toNat < x.1.toNat + x.2.toNat
    omega

/-- The shrinking problem of the contract and the mutant. -/
def problem : Problem Input := Problem.ofSpec spec mutant shrinkPair

/-- A second contract with the same precondition: the output is the output of the reference.
It is sound for the reference by definition; it is here because, with the mutant, the
predecessor of a candidate can be the first accepted candidate
(`ContractShrinking.predecessor_first`). -/
def exactSpec : ContractVacuity.Spec Input (List (BitVec 32)) where
  pre x := x.2 ≠ 0
  post x ws := ws = reference x

instance : DecidablePred exactSpec.pre := fun x => inferInstanceAs (Decidable (x.2 ≠ 0))

instance (x : Input) (ws : List (BitVec 32)) : Decidable (exactSpec.post x ws) :=
  inferInstanceAs (Decidable (ws = reference x))

/-- The shrinking problem of the second contract and the mutant, with the same candidates. -/
def exactProblem : Problem Input := Problem.ofSpec exactSpec mutant shrinkPair

/-- The shrinker of the instance: the search has a fuel of the measure of the input. -/
def shrinkInput (id : Identity) (x : Input) : Outcome Input := problem.shrink (size x) id x

/-- What a report of `shrinkInput` holds, for every input: the original input and the
identity unchanged; an original and a shrunk input that both satisfy the precondition of
the contract and on which the mutant violates the postcondition; a shrunk input whose
measure plus the number of steps is at most the measure of the original; and no candidate
of the shrunk input that satisfies the precondition and on which the mutant violates the
postcondition (local minimality with respect to `shrinkPair`). -/
theorem shrinkInput_sound {id : Identity} {x : Input} {r : Report Input}
    (h : shrinkInput id x = .shrunk r) :
    r.original = x ∧ r.identity = id ∧
      (spec.pre x ∧ ¬ spec.post x (mutant x)) ∧
      (spec.pre r.shrunk ∧ ¬ spec.post r.shrunk (mutant r.shrunk)) ∧
      size r.shrunk + r.steps ≤ size x ∧ r.stop = .localMinimum ∧
      ∀ c ∈ shrinkPair r.shrunk, ¬ (spec.pre c ∧ ¬ spec.post c (mutant c)) := by
  have hs := problem.shrink_sound h
  have hc := Problem.ofSpec_counterexample spec mutant shrinkPair h
  have hsize := problem.shrink_size size shrinkPair_decreasing h
  have hstop := problem.shrink_of_measure size shrinkPair_decreasing (Nat.le_refl _) h
  have hmin := (problem.shrink_localMinimum_iff h).mp hstop
  refine ⟨hs.1, hs.2.1, hc.2.1, hc.2.2, hs.1 ▸ hsize, hstop, fun c hcm hcc => hmin c hcm ?_⟩
  simpa [problem, Problem.ofSpec] using hcc

end ContractShrinking
