import Evidentc.Ir

/-!
# One explicit step of the 1-D heat equation on a small grid, in fixed point

The model is the forward-Euler, central-difference step of `∂u/∂t = κ ∂²u/∂x²` on a grid of
`n` cells, with the ratio `r = κ Δt / Δx²` written as `p / 2^s`:

```
u'[i] = (p * u[i-1] + (2^s - 2p) * u[i] + p * u[i+1]) >> s
```

on `u32` cells, with wrapping `+` and `*` (modulo `2^32`) and a logical right shift, which
rounds the exact quotient down. The step size is the pair `(p, s)`.

## Boundary rule

The rule is part of the parameters (`Boundary`):

* `held` (Dirichlet): the end cells `u[0]` and `u[n-1]` keep their values; every other cell
  is updated with its two neighbours.
* `reflecting` (zero flux): every cell is updated; the missing neighbour of an end cell is
  the cell itself (`u[-1] = u[0]`, `u[n] = u[n-1]`).

`stencil` gives, for each cell, the indices of its left and right neighbours, or `none` for
a held cell.

## Layers

* `next` is the reference: the formula above on `BitVec 32`, cell by cell, exactly as the
  generated code computes it, including wraparound.
* `program` builds a program of the straight-line IR with several result words
  (`Evidentc.Ir.ArrayProgram`) from the parameters: its parameters are the `n` cells and its
  results the `n` cells of the next state. `program_eval` proves that it returns `next` on
  every state of `n` words, for every `n ≤ maxCells`, `p`, `s` and boundary rule.
* `idealCell` is the same step over `Nat`, without wraparound. Under the side condition
  `2p ≤ 2^s` (that is `r ≤ 1/2`, the stability condition of the explicit scheme), with
  `s < 32`, on a state whose cells are all below `2^(32 - s)`:
  `cellNext_toNat` proves that the `u32` step equals `idealCell` (no wraparound), and
  `maxPrinciple` that every new cell lies between the smallest and the largest old cell (the
  discrete maximum principle). The bound on the cells is therefore kept, and
  `maxPrinciple_steps` extends both to any number of steps.
* `violating_example` shows that the side condition is not vacuous: with `p = 9`, `s = 4`
  (`2p = 18 > 16`), a single cell of value 1 becomes `0x0FFFFFFF`.

The proofs use Lean core only and no `bv_decide`, so no theorem trusts
`Lean.ofReduceBool`. Searched in Lean core (v4.19.0, `Init/Data/Nat`, `Init/Data/List`,
`Init/Data/Repr.lean`) for an injectivity theorem of `Nat.repr` or `Nat.toDigits`, which would
give distinct parameter names for every `n`: none exists, so `names_nodup` is proven by
evaluation for `n ≤ maxCells`.
-/

namespace HeatGrid

open Evidentc

/-! ## Parameters -/

inductive Boundary where
  /-- The end cells keep their values (Dirichlet). -/
  | held
  /-- The missing neighbour of an end cell is the cell itself (zero flux). -/
  | reflecting
  deriving Repr, DecidableEq

def Boundary.text : Boundary → String
  | .held => "held"
  | .reflecting => "reflecting"

/-- A grid of `n` cells, the ratio `r = p / 2^s`, and the boundary rule. -/
structure Params where
  n : Nat
  p : Nat
  s : Nat
  boundary : Boundary
  deriving Repr, DecidableEq

/-- The largest number of cells for which the parameter names are proven distinct. -/
def maxCells : Nat := 64

/-- The side condition of the step size: `2p ≤ 2^s`, that is `r ≤ 1/2`. -/
def Params.stable (P : Params) : Prop := 2 * P.p ≤ 2 ^ P.s

instance (P : Params) : Decidable P.stable := inferInstanceAs (Decidable (2 * P.p ≤ 2 ^ P.s))

/-- The left and right neighbours of cell `i`, or `none` if the cell is held. -/
def stencil (P : Params) (i : Nat) : Option (Nat × Nat) :=
  match P.boundary with
  | .held => if i = 0 ∨ i + 1 = P.n then none else some (i - 1, i + 1)
  | .reflecting => some (if i = 0 then 0 else i - 1, if i + 1 = P.n then i else i + 1)

theorem stencil_lt (P : Params) {i l r : Nat} (hi : i < P.n) (h : stencil P i = some (l, r)) :
    l < P.n ∧ r < P.n := by
  unfold stencil at h
  split at h
  · split at h
    · cases h
    · cases h; omega
  · cases h; constructor <;> split <;> omega

/-! ## Reference -/

/-- The weight of each neighbour, `p`, as a `u32`. -/
def wSide (P : Params) : BitVec 32 := BitVec.ofNat 32 P.p

/-- The weight of the cell itself, `2^s - 2p`, as a `u32` (it wraps if `2p > 2^s`). -/
def wCentre (P : Params) : BitVec 32 := BitVec.ofNat 32 (2 ^ P.s) - BitVec.ofNat 32 (2 * P.p)

/-- Cell `i` of a state, `0` past the end. -/
def cell (u : List (BitVec 32)) (i : Nat) : BitVec 32 := u.getD i 0

/-- Cell `i` after one step, in `u32` arithmetic. -/
def cellNext (P : Params) (u : List (BitVec 32)) (i : Nat) : BitVec 32 :=
  match stencil P i with
  | none => cell u i
  | some (l, r) => (cell u l * wSide P + cell u i * wCentre P + cell u r * wSide P) >>> P.s

/-- One step: the `n` cells of the next state. -/
def next (P : Params) (u : List (BitVec 32)) : List (BitVec 32) :=
  (List.range P.n).map (cellNext P u)

/-- `k` steps. -/
def steps (P : Params) : Nat → List (BitVec 32) → List (BitVec 32)
  | 0, u => u
  | k + 1, u => next P (steps P k u)

theorem length_next (P : Params) (u : List (BitVec 32)) : (next P u).length = P.n := by
  simp [next]

/-! ## The straight-line program -/

/-- The name of the parameter that holds cell `i`. -/
def name (i : Nat) : String := "u" ++ toString i

open Ir in
/-- The expression of cell `i` of the next state. The cells are the left operands of `*`. -/
def cellExpr (P : Params) (i : Nat) : Expr :=
  match stencil P i with
  | none => .var (name i)
  | some (l, r) =>
    .shr (.add (.add (.mul (.var (name l)) (.lit (wSide P))) (.mul (.var (name i)) (.lit (wCentre P))))
      (.mul (.var (name r)) (.lit (wSide P)))) P.s

/-- The step as a program: the cells as parameters, the cells of the next state as
results, and no statements. -/
def program (P : Params) : Ir.ArrayProgram where
  params := (List.range P.n).map name
  body := []
  results := (List.range P.n).map (cellExpr P)

/-- The parameter names of `maxCells` cells are distinct, by evaluation in the kernel. -/
theorem names_nodup_max : ((List.range maxCells).map name).Nodup := by decide

theorem names_nodup {n : Nat} (h : n ≤ maxCells) : ((List.range n).map name).Nodup := by
  refine List.Nodup.sublist ?_ names_nodup_max
  apply List.Sublist.map
  rw [List.range_eq_range' , List.range_eq_range']
  exact List.range'_sublist_right.mpr h

/-- Reading the `j`-th parameter in the environment at the start of the body. -/
theorem lookup_paramEnv :
    ∀ (ns : List String) (args : List (BitVec 32)) (j : Nat), ns.Nodup →
      args.length = ns.length → (hj : j < ns.length) →
      Ir.Env.lookup (Ir.paramEnv ns args) ns[j] = some (false, args.getD j 0)
  | [], _, _, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | _ :: _, [], _, _, h, _ => by simp at h
  | n :: ns, a :: args, 0, _, _, _ => by
    simp [Ir.paramEnv, Ir.Env.lookup]
  | n :: ns, a :: args, j + 1, hnd, hl, hj => by
    have hj' : j < ns.length := by simpa using hj
    have hne : n ≠ ns[j] := fun h => (List.nodup_cons.mp hnd).1 (h ▸ List.getElem_mem hj')
    have ih := lookup_paramEnv ns args j (List.nodup_cons.mp hnd).2 (by simpa using hl) hj'
    simp only [Ir.paramEnv, List.zip_cons_cons, List.map_cons] at ih ⊢
    simp [Ir.Env.lookup, hne, ih]

theorem lookup_name {n : Nat} (hn : n ≤ maxCells) (u : List (BitVec 32)) (hu : u.length = n)
    {j : Nat} (hj : j < n) :
    Ir.Env.lookup (Ir.paramEnv ((List.range n).map name) u) (name j) = some (false, cell u j) := by
  have := lookup_paramEnv ((List.range n).map name) u j (names_nodup hn) (by simp [hu])
    (by simp [hj])
  simpa [cell] using this

theorem cellExpr_eval (P : Params) (hn : P.n ≤ maxCells) (u : List (BitVec 32))
    (hu : u.length = P.n) {i : Nat} (hi : i < P.n) :
    (cellExpr P i).eval (Ir.paramEnv ((List.range P.n).map name) u) = some (cellNext P u i) := by
  unfold cellExpr cellNext
  split
  · simp [Ir.Expr.eval, lookup_name hn u hu hi]
  · next l r h =>
    obtain ⟨hl, hr⟩ := stencil_lt P hi h
    simp [Ir.Expr.eval, lookup_name hn u hu hi, lookup_name hn u hu hl, lookup_name hn u hu hr]

/-- `mapM` in `Option` over a mapped list, when every element succeeds. -/
theorem mapM_map_some {α β γ : Type} (f : α → β) (g : β → Option γ) (h : α → γ) :
    ∀ l : List α, (∀ x ∈ l, g (f x) = some (h x)) → (l.map f).mapM g = some (l.map h)
  | [], _ => rfl
  | a :: l, hl => by
    simp only [List.map_cons, List.mapM_cons, hl a (List.mem_cons_self ..),
      mapM_map_some f g h l (fun x hx => hl x (List.mem_cons_of_mem _ hx))]
    rfl

/-- The program returns the next state on every state of `n` words. -/
theorem program_eval (P : Params) (hn : P.n ≤ maxCells) (u : List (BitVec 32))
    (hu : u.length = P.n) : (program P).eval u = some (next P u) := by
  have hp : (program P).params.Nodup ∧ u.length = (program P).params.length :=
    ⟨names_nodup hn, by simp [program, hu]⟩
  rw [Ir.ArrayProgram.eval, if_pos hp]
  show (program P).results.mapM (·.eval (Ir.paramEnv (program P).params u)) = _
  exact mapM_map_some _ _ _ _ fun i hi => cellExpr_eval P hn u hu (List.mem_range.mp hi)

/-! ## Stability -/

/-- Cell `i` after one step over `Nat`, without wraparound. -/
def idealCell (P : Params) (u : List Nat) (i : Nat) : Nat :=
  match stencil P i with
  | none => u.getD i 0
  | some (l, r) => (P.p * u.getD l 0 + (2 ^ P.s - 2 * P.p) * u.getD i 0 + P.p * u.getD r 0) / 2 ^ P.s

theorem pow_lt_two_pow_32 {s : Nat} (hs : s < 32) : 2 ^ s < 2 ^ 32 :=
  Nat.pow_lt_pow_of_lt (by decide) hs

theorem wSide_toNat (P : Params) (hs : P.s < 32) (hc : P.stable) : (wSide P).toNat = P.p := by
  have := pow_lt_two_pow_32 hs
  unfold Params.stable at hc
  rw [wSide, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem wCentre_toNat (P : Params) (hs : P.s < 32) (hc : P.stable) :
    (wCentre P).toNat = 2 ^ P.s - 2 * P.p := by
  have := pow_lt_two_pow_32 hs
  unfold Params.stable at hc
  rw [wCentre, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (a := 2 ^ P.s) (by omega), Nat.mod_eq_of_lt (a := 2 * P.p) (by omega)]
  have h2 : 2 ^ 32 - 2 * P.p + 2 ^ P.s = (2 ^ P.s - 2 * P.p) + 2 ^ 32 := by omega
  rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- `M * 2^s < 2^32` when `M < 2^(32 - s)`. -/
theorem mul_pow_lt {M s : Nat} (hs : s < 32) (hM : M < 2 ^ (32 - s)) : M * 2 ^ s < 2 ^ 32 := by
  have h := Nat.mul_lt_mul_of_pos_right hM (Nat.two_pow_pos s)
  rwa [← Nat.pow_add, Nat.sub_add_cancel (Nat.le_of_lt hs)] at h

/-- The core of the step: three cells between `m` and `M < 2^(32 - s)`, combined with the
weights `p`, `2^s - 2p` and `p`, give no wraparound, and the quotient lies between `m` and
`M`. -/
theorem combine (P : Params) (hs : P.s < 32) (hc : P.stable) {a b c : BitVec 32} {m M : Nat}
    (hM : M < 2 ^ (32 - P.s)) (ha : m ≤ a.toNat ∧ a.toNat ≤ M) (hb : m ≤ b.toNat ∧ b.toNat ≤ M)
    (hc' : m ≤ c.toNat ∧ c.toNat ≤ M) :
    ((a * wSide P + b * wCentre P + c * wSide P) >>> P.s).toNat =
        (P.p * a.toNat + (2 ^ P.s - 2 * P.p) * b.toNat + P.p * c.toNat) / 2 ^ P.s ∧
      m ≤ (P.p * a.toNat + (2 ^ P.s - 2 * P.p) * b.toNat + P.p * c.toNat) / 2 ^ P.s ∧
      (P.p * a.toNat + (2 ^ P.s - 2 * P.p) * b.toNat + P.p * c.toNat) / 2 ^ P.s ≤ M := by
  have hw : P.p + (2 ^ P.s - 2 * P.p) + P.p = 2 ^ P.s := by unfold Params.stable at hc; omega
  have hMs := mul_pow_lt hs hM
  have hSpos : 0 < 2 ^ P.s := Nat.two_pow_pos _
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_add,
    BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_mul, BitVec.toNat_mul,
    wSide_toNat P hs hc, wCentre_toNat P hs hc]
  generalize a.toNat = A at *
  generalize b.toNat = B at *
  generalize c.toNat = C at *
  generalize 2 ^ P.s - 2 * P.p = W at *
  generalize 2 ^ P.s = S at *
  generalize P.p = p at *
  -- Each product is at most its weight times `M`, and at least its weight times `m`.
  have u1 : p * A ≤ p * M := Nat.mul_le_mul_left _ ha.2
  have u2 : W * B ≤ W * M := Nat.mul_le_mul_left _ hb.2
  have u3 : p * C ≤ p * M := Nat.mul_le_mul_left _ hc'.2
  have l1 : p * m ≤ p * A := Nat.mul_le_mul_left _ ha.1
  have l2 : W * m ≤ W * B := Nat.mul_le_mul_left _ hb.1
  have l3 : p * m ≤ p * C := Nat.mul_le_mul_left _ hc'.1
  have hsumM : p * M + W * M + p * M = M * S := by
    rw [← hw, Nat.mul_add, Nat.mul_add, Nat.mul_comm M p, Nat.mul_comm M W]
  have hsumm : p * m + W * m + p * m = m * S := by
    rw [← hw, Nat.mul_add, Nat.mul_add, Nat.mul_comm m p, Nat.mul_comm m W]
  rw [Nat.mul_comm A p, Nat.mul_comm B W, Nat.mul_comm C p]
  have hsum : p * A + W * B + p * C < 2 ^ 32 := by omega
  rw [Nat.mod_eq_of_lt (a := p * A) (by omega), Nat.mod_eq_of_lt (a := W * B) (by omega),
    Nat.mod_eq_of_lt (a := p * C) (by omega), Nat.mod_eq_of_lt (a := p * A + W * B) (by omega),
    Nat.mod_eq_of_lt hsum]
  refine ⟨rfl, ?_, ?_⟩
  · rw [Nat.le_div_iff_mul_le hSpos]
    omega
  · apply Nat.div_le_of_le_mul
    rw [Nat.mul_comm S M]
    omega

theorem cell_mem {u : List (BitVec 32)} {i : Nat} (h : i < u.length) : cell u i ∈ u := by
  rw [cell, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  exact List.getElem_mem h

/-- No wraparound: under the side condition, with `s < 32`, on a state of `n` cells that are
all below `2^(32 - s)`, every cell of the `u32` step is the exact step over `Nat`. -/
theorem cellNext_toNat (P : Params) (hs : P.s < 32) (hc : P.stable) (u : List (BitVec 32))
    (hu : u.length = P.n) (hrange : ∀ x ∈ u, x.toNat < 2 ^ (32 - P.s)) {i : Nat} (hi : i < P.n) :
    (cellNext P u i).toNat = idealCell P (u.map (·.toNat)) i := by
  have getD_map : ∀ j, j < P.n → (u.map (·.toNat)).getD j 0 = (cell u j).toNat := fun j hj => by
    rw [cell, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simp [hu, hj]), List.getElem?_eq_getElem (by simp [hu, hj])]
    simp
  have hb : ∀ j, j < P.n → 0 ≤ (cell u j).toNat ∧ (cell u j).toNat ≤ 2 ^ (32 - P.s) - 1 :=
    fun j hj => ⟨Nat.zero_le _, by have := hrange _ (cell_mem (hu ▸ hj)); omega⟩
  have hM : 2 ^ (32 - P.s) - 1 < 2 ^ (32 - P.s) := by have := Nat.two_pow_pos (32 - P.s); omega
  unfold cellNext idealCell
  split
  · rw [getD_map i hi]
  · next l r h =>
    obtain ⟨hl, hr⟩ := stencil_lt P hi h
    rw [getD_map l hl, getD_map i hi, getD_map r hr]
    exact (combine P hs hc hM (hb l hl) (hb i hi) (hb r hr)).1

/-- The discrete maximum principle: under the side condition, with `s < 32`, on a state of
`n` cells that all lie between `m` and `M < 2^(32 - s)`, every cell of the next state lies
between `m` and `M`. -/
theorem maxPrinciple (P : Params) (hs : P.s < 32) (hc : P.stable) {m M : Nat}
    (hM : M < 2 ^ (32 - P.s)) (u : List (BitVec 32)) (hu : u.length = P.n)
    (hrange : ∀ x ∈ u, m ≤ x.toNat ∧ x.toNat ≤ M) :
    ∀ y ∈ next P u, m ≤ y.toNat ∧ y.toNat ≤ M := by
  intro y hy
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hy
  have hi := List.mem_range.mp hi
  have hb : ∀ j, j < P.n → m ≤ (cell u j).toNat ∧ (cell u j).toNat ≤ M :=
    fun j hj => hrange _ (cell_mem (hu ▸ hj))
  unfold cellNext
  split
  · exact hb i hi
  · next l r h =>
    obtain ⟨hl, hr⟩ := stencil_lt P hi h
    obtain ⟨he, h1, h2⟩ := combine P hs hc hM (hb l hl) (hb i hi) (hb r hr)
    rw [he]
    exact ⟨h1, h2⟩

/-- Any number of steps: the cells stay between `m` and `M`, and each step is the exact step
over `Nat` (no wraparound in any step). -/
theorem maxPrinciple_steps (P : Params) (hs : P.s < 32) (hc : P.stable) {m M : Nat}
    (hM : M < 2 ^ (32 - P.s)) (u : List (BitVec 32)) (hu : u.length = P.n)
    (hrange : ∀ x ∈ u, m ≤ x.toNat ∧ x.toNat ≤ M) :
    ∀ k, (steps P k u).length = P.n ∧ (∀ y ∈ steps P k u, m ≤ y.toNat ∧ y.toNat ≤ M) ∧
      ∀ i, i < P.n → (cellNext P (steps P k u) i).toNat =
        idealCell P ((steps P k u).map (·.toNat)) i
  | k => by
    have base : (steps P k u).length = P.n ∧ ∀ y ∈ steps P k u, m ≤ y.toNat ∧ y.toNat ≤ M := by
      induction k with
      | zero => exact ⟨hu, hrange⟩
      | succ k ih => exact ⟨length_next P _, maxPrinciple P hs hc hM _ ih.1 ih.2⟩
    obtain ⟨hl, hr⟩ := base
    exact ⟨hl, hr, fun i hi => cellNext_toNat P hs hc _ hl
      (fun x hx => Nat.lt_of_le_of_lt (hr x hx).2 hM) hi⟩

/-! ## The side condition is needed -/

/-- `p = 9`, `s = 4`: `2p = 18 > 2^s = 16`. -/
def violatingParams : Params := ⟨8, 9, 4, .held⟩

/-- A single cell of value 1 (all cells below `2^(32 - 4)`) becomes `0x0FFFFFFF` after one
step with `violatingParams`, above the largest old cell: the centre weight `16 - 18` wraps
to `2^32 - 2`. The maximum principle fails without the side condition. -/
theorem violating_example :
    ¬ violatingParams.stable ∧
      next violatingParams [0, 0, 0, 1, 0, 0, 0, 0] = [0, 0, 0, 0x0FFFFFFF, 0, 0, 0, 0] := by
  decide

end HeatGrid
