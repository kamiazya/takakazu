import Evidentc.Backend.Count
import Evidentc.Ir.Rewrite
import Evidentc.Frontend.Reify
import Evidentc.Frontend.Translate

/-!
# Static counts after constant folding, and derived counts of three realizations

`Evidentc.Backend.Count` derives `Program.staticCost` from the operations of a program. This
module relates it to the one pass of the shared `u32` IR that removes operations, constant
folding (`Ir.Expr.fold`, `Ir.foldStmts`; by reading, the same folding that
`Ir.Program.rewrite` starts with, which no lemma here states), and checks it
against counts written by hand.

**Folding.** `Program.ops_fold_sublist`: the operations of the folded program are a sublist of
those of the program. Folding replaces an operation whose operands are all literals by a
literal and keeps every other operation in place, so it adds no operation and keeps their
order. Hence:

* `Program.staticCost_fold_le`: none of the four counts grows under folding;
* `legalize_ok_fold_supported`: if a backend accepts a program, it declares no operation of
  the folded program unsupported. Folding never introduces a refusal of the kind
  `unsupported`.

The converse does not hold. A control below (`remLit`) is refused by the Rust backend without
`.rem` and its rewrite (`Ir.Program.rewrite`, which folds `7 % 3` to `1`) is accepted by the
same backend: whether that refusal happens depends on whether the operations are counted
before or after the rewrite. On this branch the two paths are separate: `Adapter.emit` runs
`legalize` on the program as it is given, and the checked chains of
`Evidentc.Transform.Program` rewrite and then lower without `legalize`. No path composes the
rewrite with `legalize`.

Only folding is covered by the theorems. That sharing (`ArrayProgram.shareAll`) and Horner's
form (`ArrayProgram.hornerForm`), the other steps of the rewrite, do not increase a count is
not proved; a control shows sharing lowering the division count of one program from `2` to
`1`. The IR has no pass that removes an unread declaration or a branch of a `select` that is
never taken: a control shows a division in each kept by the rewrite and counted.

**Derived counts of three realizations.** The realizations `direct`, `split` and `fixed` of
`7 * x / 10` (the implementations that the draft selection examples state their division counts
for, by hand: `1`, `3` and `0`) are read here with `model_frontend` and translated with
`Model.toChecked`, and their static counts are computed from the resulting programs. The
controls check, by `decide`, that the derived division counts are `1`, `3` and `0`, and that a
fourth implementation of `fixed`, with a division by `65536` in place of the shift, has `1`:
the count follows the program, where a count written by hand would not.

**Against the counts of the lowered code.** For these programs and those of
`Evidentc.Backend.Count`, the division count equals the number of `u32.div` and `u32.rem` in the
`static` count of `Evidentc.Target.Cost`, for the Rust and for the WGSL lowering (`#guard`, on
these programs only). No relation between the two measures is proved in general.

These are counts of what is written. They are not measurements and say nothing about time.
The library builds this module by its globs; `Evidentc.lean` does not import it. It depends on
Lean core and evident.
-/

namespace Evidentc.Backend

/-! ## Folding removes operations and adds none -/

/-- Folding a binary operation: the operations of the result are a sublist of the operation
followed by those of its operands. -/
private theorem ops_fold2_sublist (g : BitVec 32 → BitVec 32 → BitVec 32)
    (mk : Ir.Expr → Ir.Expr → Ir.Expr) (o : Op)
    (hmk : ∀ x y, Expr.ops (mk x y) = o :: (Expr.ops x ++ Expr.ops y)) {a b a' b' : Ir.Expr}
    (ha : (Expr.ops a').Sublist (Expr.ops a)) (hb : (Expr.ops b').Sublist (Expr.ops b)) :
    (Expr.ops (Ir.fold2 g mk a' b')).Sublist (o :: (Expr.ops a ++ Expr.ops b)) := by
  unfold Ir.fold2
  split
  · simp [Expr.ops]
  · rw [hmk]; exact (ha.append hb).cons_cons o

/-- Folding a unary operation. -/
private theorem ops_fold1_sublist (g : BitVec 32 → BitVec 32) (mk : Ir.Expr → Ir.Expr) (o : Op)
    (hmk : ∀ x, Expr.ops (mk x) = o :: Expr.ops x) {a a' : Ir.Expr}
    (ha : (Expr.ops a').Sublist (Expr.ops a)) :
    (Expr.ops (Ir.fold1 g mk a')).Sublist (o :: Expr.ops a) := by
  unfold Ir.fold1
  split
  · simp [Expr.ops]
  · rw [hmk]; exact ha.cons_cons o

/-- The operations of a folded expression are a sublist of those of the expression. -/
theorem Expr.ops_fold_sublist : ∀ e : Ir.Expr, (Expr.ops e.fold).Sublist (Expr.ops e)
  | .var _ | .lit _ => by simp [Ir.Expr.fold, Expr.ops]
  | .xor a b =>
    ops_fold2_sublist _ _ .xor (fun _ _ => rfl) (ops_fold_sublist a) (ops_fold_sublist b)
  | .and a b =>
    ops_fold2_sublist _ _ .and (fun _ _ => rfl) (ops_fold_sublist a) (ops_fold_sublist b)
  | .or a b => ops_fold2_sublist _ _ .or (fun _ _ => rfl) (ops_fold_sublist a) (ops_fold_sublist b)
  | .not a => ops_fold1_sublist _ _ .not (fun _ => rfl) (ops_fold_sublist a)
  | .shl a _ => ops_fold1_sublist _ _ .shl (fun _ => rfl) (ops_fold_sublist a)
  | .shr a _ => ops_fold1_sublist _ _ .shr (fun _ => rfl) (ops_fold_sublist a)
  | .add a b =>
    ops_fold2_sublist _ _ .add (fun _ _ => rfl) (ops_fold_sublist a) (ops_fold_sublist b)
  | .sub a b =>
    ops_fold2_sublist _ _ .sub (fun _ _ => rfl) (ops_fold_sublist a) (ops_fold_sublist b)
  | .mul a b =>
    ops_fold2_sublist _ _ .mul (fun _ _ => rfl) (ops_fold_sublist a) (ops_fold_sublist b)
  | .rotl a _ => ops_fold1_sublist _ _ .rotl (fun _ => rfl) (ops_fold_sublist a)
  | .rem a b =>
    ops_fold2_sublist _ _ .rem (fun _ _ => rfl) (ops_fold_sublist a) (ops_fold_sublist b)
  | .div a b =>
    ops_fold2_sublist _ _ .div (fun _ _ => rfl) (ops_fold_sublist a) (ops_fold_sublist b)
  | .shlBy a b =>
    ops_fold2_sublist _ _ .shlBy (fun _ _ => rfl) (ops_fold_sublist a) (ops_fold_sublist b)
  | .shrBy a b =>
    ops_fold2_sublist _ _ .shrBy (fun _ _ => rfl) (ops_fold_sublist a) (ops_fold_sublist b)
  | .select _ a b t f => by
    have h := ((((ops_fold_sublist a).append (ops_fold_sublist b)).append
      (ops_fold_sublist t)).append (ops_fold_sublist f)).cons_cons Op.select
    simp only [Ir.Expr.fold]
    split
    · simp [Expr.ops]
    · exact h

mutual
/-- The operations of a folded statement are a sublist of those of the statement. -/
theorem Stmt.ops_fold_sublist : ∀ s : Ir.Stmt, (Stmt.ops s.fold).Sublist (Stmt.ops s)
  | .decl _ e | .assign _ e => Expr.ops_fold_sublist e
  | .loop _ _ body => (stmtsOps_foldStmts_sublist body).cons_cons Op.loop

/-- The operations of folded statements are a sublist of those of the statements. -/
theorem stmtsOps_foldStmts_sublist :
    ∀ ss : List Ir.Stmt, (stmtsOps (Ir.foldStmts ss)).Sublist (stmtsOps ss)
  | [] => by simp [Ir.foldStmts, stmtsOps]
  | s :: ss => (Stmt.ops_fold_sublist s).append (stmtsOps_foldStmts_sublist ss)
end

/-- The operations of the folded program (its body and its result folded with `Ir.foldStmts` and
`Ir.Expr.fold`) are a sublist of those of the program. -/
theorem Program.ops_fold_sublist (p : Ir.Program) :
    (Program.ops ⟨p.params, Ir.foldStmts p.body, p.result.fold⟩).Sublist (Program.ops p) :=
  (((stmtsOps_foldStmts_sublist p.body).append (Expr.ops_fold_sublist p.result)).cons_cons
    Op.bindings).cons_cons Op.names

/-- No static count grows under folding. -/
theorem Program.staticCost_fold_le (p : Ir.Program) :
    let c := Program.staticCost ⟨p.params, Ir.foldStmts p.body, p.result.fold⟩
    c.operations ≤ (Program.staticCost p).operations ∧
      c.divisions ≤ (Program.staticCost p).divisions ∧
      c.selections ≤ (Program.staticCost p).selections ∧
      c.loops ≤ (Program.staticCost p).loops := by
  have h := Program.ops_fold_sublist p
  simp only [Program.staticCost, StaticCost.ofOps]
  exact ⟨h.countP_le, h.countP_le, h.countP_le, h.countP_le⟩

/-- A backend that accepts a program declares no operation of the folded program unsupported:
folding introduces no refusal of the kind `unsupported`. -/
theorem legalize_ok_fold_supported {b : Backend} {env : List String} {reqs : List Request}
    {p : Ir.Program} {q : LegalProgram b.target} (h : legalize b env reqs p = .ok q) :
    ∀ op ∈ Program.ops ⟨p.params, Ir.foldStmts p.body, p.result.fold⟩,
      (b.support op).level ≠ .unsupported :=
  fun op hop => legalize_ok_supported h op ((Program.ops_fold_sublist p).subset hop)

/-! ## Controls -/

namespace CountDerived

/-! ### A refusal that depends on counting before or after the rewrite -/

/-- `a ^ (7 % 3)`: a remainder of two literals, which the IR check accepts (`%` does not need a
variable on its left). -/
def remLit : Ir.Program where
  params := ["a"]
  body := []
  result := .xor (.var "a") (.rem (.lit 7) (.lit 3))

#guard remLit.checked
#guard Program.staticCost remLit == ⟨2, 1, 0, 0⟩
-- The rewrite folds `7 % 3` to `1`: the division count drops from `1` to `0`.
#guard Program.staticCost remLit.rewrite.1 == ⟨1, 0, 0, 0⟩

/-- Counted before the rewrite, `remLit` is refused by the Rust backend without `.rem`. -/
example : ∃ ds, legalize (rustBackend.without .rem) rustAssumptions [] remLit = .error ds ∧
    Diagnostic.unsupported .rust .rem ∈ ds :=
  legalize_without_rejects rustBackend .rem rustAssumptions [] remLit (by decide)

/-- Counted after the rewrite, the same backend accepts it. -/
example : ∃ q, legalize (rustBackend.without .rem) rustAssumptions [] remLit.rewrite.1 = .ok q :=
  (legalize_isOk_iff _ _ _ _).2 (by decide)

/-- `legalize_ok_fold_supported` is not vacuous: the Rust backend accepts `remLit`, and the
theorem then gives that it declares no operation of the folded program unsupported. -/
example : ∃ q, legalize rustBackend rustAssumptions [] remLit = .ok q ∧
    ∀ op ∈ Program.ops ⟨remLit.params, Ir.foldStmts remLit.body, remLit.result.fold⟩,
      (rustBackend.support op).level ≠ .unsupported := by
  obtain ⟨q, h⟩ : ∃ q, legalize rustBackend rustAssumptions [] remLit = .ok q :=
    (legalize_isOk_iff _ _ _ _).2 (by decide)
  exact ⟨q, h, legalize_ok_fold_supported h⟩

/-! ### Sharing lowers a count; dead code is kept and counted -/

/-- `(a / 3) ^ ((a / 3) << 1)`. -/
def twiceDiv : Ir.Program where
  params := ["a"]
  body := []
  result := .xor (.div (.var "a") (.lit 3)) (.shl (.div (.var "a") (.lit 3)) 1)

#guard twiceDiv.checked
#guard Program.staticCost twiceDiv == ⟨4, 2, 0, 0⟩
-- Sharing binds `a / 3` once: two divisions become one.
#guard Program.staticCost twiceDiv.rewrite.1 == ⟨3, 1, 0, 0⟩

/-- A declaration of `a / 3` that nothing reads. -/
def deadDiv : Ir.Program where
  params := ["a"]
  body := [.decl "d" (.div (.var "a") (.lit 3))]
  result := .var "a"

-- The rewrite keeps it, and its division is counted.
#guard deadDiv.rewrite.1.body == deadDiv.body
#guard Program.staticCost deadDiv.rewrite.1 == ⟨1, 1, 0, 0⟩

/-- The WGSL backend accepts the unread declaration; without `.div` it refuses it, for the
division that is never read. -/
example : ∃ q, legalize wgslBackend wgslAssumptions [] deadDiv = .ok q :=
  (legalize_isOk_iff _ _ _ _).2 (by decide)

example : ∃ ds, legalize (wgslBackend.without .div) wgslAssumptions [] deadDiv = .error ds ∧
    Diagnostic.unsupported .wgsl .div ∈ ds :=
  legalize_without_rejects wgslBackend .div wgslAssumptions [] deadDiv (by decide)

/-- `select (1 < 2) a (a / 3)`: the division is in the branch that is never chosen. -/
def deadSelect : Ir.Program where
  params := ["a"]
  body := []
  result := .select .lt (.lit 1) (.lit 2) (.var "a") (.div (.var "a") (.lit 3))

-- Folding needs all four operands of a `select` to be literals: the rewrite keeps it.
#guard deadSelect.rewrite.1.result == deadSelect.result
#guard Program.staticCost deadSelect.rewrite.1 == ⟨2, 1, 1, 0⟩

/-! ### Derived counts of three realizations of `7 * x / 10` -/

def directImpl (x : BitVec 32) : BitVec 32 := x * 7 / 10

def splitImpl (x : BitVec 32) : BitVec 32 := x / 10 * 7 + x % 10 * 7 / 10

def fixedImpl (x : BitVec 32) : BitVec 32 := (x * 45875) >>> 16

/-- `fixedImpl` with a division by `2 ^ 16` in place of the shift. -/
def fixedDivImpl (x : BitVec 32) : BitVec 32 := x * 45875 / 65536

model_frontend directModel from directImpl
model_frontend splitModel from splitImpl
model_frontend fixedModel from fixedImpl
model_frontend fixedDivModel from fixedDivImpl

/-- The static counts of the checked program of a model, or `none` when it is refused. -/
def derived (m : Frontend.Model) : Option StaticCost :=
  match m.toChecked with
  | .ok p => some (Program.staticCost p)
  | .error _ => none

-- The derived division counts are the counts written by hand for these three implementations
-- (`1`, `3`, `0`).
example : (derived directModel).map (·.divisions) = some 1 := by decide
example : (derived splitModel).map (·.divisions) = some 3 := by decide
example : (derived fixedModel).map (·.divisions) = some 0 := by decide
-- The same value as `fixedImpl`, written with a division: the count follows the program.
example : (derived fixedDivModel).map (·.divisions) = some 1 := by decide
example : ∀ x, fixedDivImpl x = fixedImpl x := fun x => by
  simp only [fixedDivImpl, fixedImpl]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_udiv, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

/-! ### Against the static counts of the lowered code -/

/-- The divisions and remainders of `u32` in the `static` count of a lowered function. -/
def loweredDivisions (c : Cost.FnCost) : Nat :=
  Cost.count c.static .divU32 + Cost.count c.static .remU32

/-- The division count of the program equals that of its Rust and its WGSL lowering. -/
def agreesWithLowered (p : Ir.Program) : Bool :=
  (Program.staticCost p).divisions == loweredDivisions (Cost.ofRustU32 (p.toRust "f")) &&
    (Program.staticCost p).divisions == loweredDivisions (Cost.ofWgslU32 (p.toWgsl "f"))

def programs : List Ir.Program :=
  [Count.quotient, Count.sum, Count.looped, remLit, twiceDiv, deadDiv, deadSelect] ++
    ([directModel, splitModel, fixedModel, fixedDivModel].filterMap fun m =>
      match m.toChecked with | .ok p => some p | .error _ => none)

#guard programs.length == 11
#guard programs.all agreesWithLowered
-- In a loop, the `static` counts agree; `per_call` counts the four runs, the IR count does not.
#guard Cost.count (Cost.ofRustU32 (Count.looped.toRust "f")).tally.ops .divU32 == 4

end CountDerived

end Evidentc.Backend
