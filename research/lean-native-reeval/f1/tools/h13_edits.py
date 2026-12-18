#!/usr/bin/env python3
"""F1 H1.3: write the edited copies of each approach's files under h13/<edit>/ (same relative
paths as in the package), from the pristine copies in h13/pristine/. Each edit is a list of exact
string replacements; a replacement that does not apply is an error. Usage: python3 -I tools/h13_edits.py"""
import os
import sys

F1 = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
P = "base/LeanNativeFrontend/"
V = "vendor/evidentc/Evidentc/Frontend/"

EDITS = {}

# ---------------------------------------------------------------- A: operation `if x = y then t else f`
EDITS["A-op"] = {
    P + "A/Term.lean": [
        ("  | select (a b t f : Exp n)\n",
         "  | select (a b t f : Exp n)\n  /-- `if a = b then t else f`. -/\n  | selectEq (a b t f : Exp n)\n"),
        ("  | .select a b t f => if a.denote ρ < b.denote ρ then t.denote ρ else f.denote ρ\n",
         "  | .select a b t f => if a.denote ρ < b.denote ρ then t.denote ρ else f.denote ρ\n"
         "  | .selectEq a b t f => if a.denote ρ = b.denote ρ then t.denote ρ else f.denote ρ\n"),
    ],
    P + "A/Translate.lean": [
        ("  | .select a b t f => .select .lt (a.toIr names) (b.toIr names) (t.toIr names) (f.toIr names)\n",
         "  | .select a b t f => .select .lt (a.toIr names) (b.toIr names) (t.toIr names) (f.toIr names)\n"
         "  | .selectEq a b t f => .select .eq (a.toIr names) (b.toIr names) (t.toIr names) (f.toIr names)\n"),
        ("      Exp.toIr_eval names ρ env ha hn hl f, Ir.CmpOp.apply, BitVec.ult_iff_lt]\n",
         "      Exp.toIr_eval names ρ env ha hn hl f, Ir.CmpOp.apply, BitVec.ult_iff_lt]\n"
         "  | .selectEq a b t f => by\n"
         "    simp [Exp.toIr, Ir.Expr.eval, Exp.denote, Exp.toIr_eval names ρ env ha hn hl a,\n"
         "      Exp.toIr_eval names ρ env ha hn hl b, Exp.toIr_eval names ρ env ha hn hl t,\n"
         "      Exp.toIr_eval names ρ env ha hn hl f, Ir.CmpOp.apply]\n"),
    ],
    P + "A/Reify.lean": [
        ("def rSelect (x y t f : BitVec 32) := if x < y then t else f\n",
         "def rSelect (x y t f : BitVec 32) := if x < y then t else f\n"
         "def rSelectEq (x y t f : BitVec 32) := if x = y then t else f\n"),
        ("(``rSelect, ``Exp.select, none),\n",
         "(``rSelect, ``Exp.select, none),\n   (``rSelectEq, ``Exp.selectEq, none),\n"),
    ],
}

# ---------------------------------------------------------------- A: type `Int32` (addition)
EDITS["A-type"] = {
    P + "A/Term.lean": [
        ("  | u32\n", "  | u32\n  /-- The standard instance of `Int32`, on the word `Int32.toBitVec`. -/\n  | i32\n"),
    ],
    P + "A/Reify.lean": [
        ("def rAddU (x y : UInt32) := x + y\n", "def rAddU (x y : UInt32) := x + y\ndef rAddI (x y : Int32) := x + y\n"),
        ("   (``rAddU, ``Exp.add, ``Inst.u32)]\n",
         "   (``rAddU, ``Exp.add, ``Inst.u32), (``rAddI, ``Exp.add, ``Inst.i32)]\n"),
        ("  unless isBv || (← isType ty (mkConst ``UInt32)) do\n",
         "  unless isBv || (← isType ty (mkConst ``UInt32)) || (← isType ty (mkConst ``Int32)) do\n"),
        ("      let u ← isType (← inferType body) (mkConst ``UInt32)\n"
         "      let carrier := if u then mkConst ``UInt32 else bv32\n",
         "      let u ← isType (← inferType body) (mkConst ``UInt32)\n"
         "      let i ← isType (← inferType body) (mkConst ``Int32)\n"
         "      let carrier := if u then mkConst ``UInt32 else if i then mkConst ``Int32 else bv32\n"),
        ("      let word (e : Expr) := if u then mkApp (mkConst ``UInt32.toBitVec) e else e\n",
         "      let word (e : Expr) := if u then mkApp (mkConst ``UInt32.toBitVec) e\n"
         "        else if i then mkApp (mkConst ``Int32.toBitVec) e else e\n"),
    ],
}

# ---------------------------------------------------------------- B: operation
EDITS["B-op"] = {
    P + "B/Walk.lean": [
        ("def ltSelect (x y t f : BitVec 32) : BitVec 32 := if x < y then t else f\n",
         "def ltSelect (x y t f : BitVec 32) : BitVec 32 := if x < y then t else f\n"
         "def eqSelect (x y t f : BitVec 32) : BitVec 32 := if x = y then t else f\n"),
        ("  simp [selectLt, Ir.CmpOp.apply, BitVec.ult_iff_lt]\n",
         "  simp [selectLt, Ir.CmpOp.apply, BitVec.ult_iff_lt]\n\n"
         "/-- What the IR's `select .eq x y t f` evaluates to. -/\n"
         "def selectEq (x y t f : BitVec 32) : BitVec 32 := if Ir.CmpOp.eq.apply x y then t else f\n\n"
         "theorem selectEq_eq (x y t f : BitVec 32) : selectEq x y t f = if x = y then t else f := by\n"
         "  simp [selectEq, Ir.CmpOp.apply]\n"),
        ("   ⟨``Ref.ltSelect, ``Ir.Expr.select, #[mkConst ``Ir.CmpOp.lt], some (``selectLt, ``selectLt_eq)⟩]\n",
         "   ⟨``Ref.ltSelect, ``Ir.Expr.select, #[mkConst ``Ir.CmpOp.lt], some (``selectLt, ``selectLt_eq)⟩,\n"
         "   ⟨``Ref.eqSelect, ``Ir.Expr.select, #[mkConst ``Ir.CmpOp.eq], some (``selectEq, ``selectEq_eq)⟩]\n"),
    ],
}

# ---------------------------------------------------------------- B: type
EDITS["B-type"] = {
    P + "B/Walk.lean": [
        ("def addU (x y : UInt32) : UInt32 := x + y\n",
         "def addU (x y : UInt32) : UInt32 := x + y\ndef addI (x y : Int32) : Int32 := x + y\n"),
        ("def u32C : Carrier := ⟨mkConst ``UInt32, [⟨``Ref.addU, ``Ir.Expr.add, #[], none⟩], mkApp (mkConst ``UInt32.toBitVec), false⟩\n",
         "def u32C : Carrier := ⟨mkConst ``UInt32, [⟨``Ref.addU, ``Ir.Expr.add, #[], none⟩], mkApp (mkConst ``UInt32.toBitVec), false⟩\n"
         "def i32C : Carrier := ⟨mkConst ``Int32, [⟨``Ref.addI, ``Ir.Expr.add, #[], none⟩], mkApp (mkConst ``Int32.toBitVec), false⟩\n"),
        ("      let some c ← [bv32C, u32C].findM?", "      let some c ← [bv32C, u32C, i32C].findM?"),
    ],
}

# ---------------------------------------------------------------- C': operation
# Frontend.Exp (product) has no conditional; the registry's shape (each value once as an argument,
# every other argument closed) cannot state `ite (x = y) t f`, whose proposition contains the
# values, so the shape is generalized to a pattern, as in phase 3's C-K6.diff.
EDITS["Cp-op"] = {
    V + "Term.lean": [
        ("  | shrBy (a b : Exp n)\n  deriving Repr, DecidableEq\n",
         "  | shrBy (a b : Exp n)\n  /-- `if a = b then t else f`. -/\n  | selectEq (a b t f : Exp n)\n  deriving Repr, DecidableEq\n"),
        ("  | .shrBy a b => a.denote ρ >>> b.denote ρ\n",
         "  | .shrBy a b => a.denote ρ >>> b.denote ρ\n"
         "  | .selectEq a b t f => if a.denote ρ = b.denote ρ then t.denote ρ else f.denote ρ\n"),
    ],
    V + "Translate.lean": [
        ("  | .shrBy a b => .shrBy (a.toIr names) (b.toIr names)\n",
         "  | .shrBy a b => .shrBy (a.toIr names) (b.toIr names)\n"
         "  | .selectEq a b t f => .select .eq (a.toIr names) (b.toIr names) (t.toIr names) (f.toIr names)\n"),
        ("      Exp.toIr_eval names ρ env ha hn hl b, BitVec.ushiftRight_eq']\n\n/-- The statements",
         "      Exp.toIr_eval names ρ env ha hn hl b, BitVec.ushiftRight_eq']\n"
         "  | .selectEq a b t f => by\n"
         "    simp [Exp.toIr, Ir.Expr.eval, Exp.denote, Exp.toIr_eval names ρ env ha hn hl a,\n"
         "      Exp.toIr_eval names ρ env ha hn hl b, Exp.toIr_eval names ρ env ha hn hl t,\n"
         "      Exp.toIr_eval names ρ env ha hn hl f, Ir.CmpOp.apply]\n\n/-- The statements"),
    ],
    P + "Hybrid.lean": [
        ("  /-- Each argument of the right-hand side: the index of an operand, or a closed term. -/\n"
         "  args : Array (Nat ⊕ Expr)\n",
         "  /-- The right-hand side with the values abstracted (`Expr.abstract`). -/\n"
         "  pat : Expr\n"),
        ("    let args := rhs.getAppArgs.map fun t => match vals.idxOf? t with\n"
         "      | some i => Sum.inl i | none => Sum.inr t\n"
         "    unless (List.range k).all (fun i => (args.filter fun | .inl j => j == i | .inr _ => false).size == 1) &&\n"
         "        args.all (fun | .inr t => !t.hasFVar | .inl _ => true) do\n"
         "      return ← bad \"each value must occur once, and every other argument must be closed\"\n"
         "    return { thm, head := rhs.getAppFn, args, ctor, arity := k }\n",
         "    let pat := rhs.abstract vals\n"
         "    unless vals.all (rhs.containsFVar ·.fvarId!) && !pat.hasFVar do\n"
         "      return ← bad \"each value must occur, and nothing else may be a variable\"\n"
         "    return { thm, head := rhs.getAppFn, pat, ctor, arity := k }\n"),
        ("def Shape.match? (s : Shape) (e : Expr) : Option (Array Expr) := Id.run do\n"
         "  let args := e.getAppArgs\n"
         "  unless e.getAppFn == s.head && args.size == s.args.size do return none\n"
         "  let mut ops := Array.replicate s.arity default\n"
         "  for (a, p) in args.zip s.args do\n"
         "    match p with\n"
         "    | .inl i => ops := ops.set! i a\n"
         "    | .inr t => unless a == t do return none\n"
         "  return some ops\n",
         "def Shape.match? (s : Shape) (e : Expr) : Option (Array Expr) :=\n"
         "  let rec go (p e : Expr) (σ : Array (Option Expr)) : Option (Array (Option Expr)) :=\n"
         "    match p, e.consumeMData with\n"
         "    | .bvar i, e => let j := s.arity - 1 - i\n"
         "      match σ[j]! with | none => some (σ.set! j (some e)) | some e' => if e' == e then some σ else none\n"
         "    | .app pf pa, .app ef ea => (go pf ef σ).bind (go pa ea ·)\n"
         "    | p, e => if p == e then some σ else none\n"
         "  (go s.pat e (Array.replicate s.arity none)).bind (·.mapM id)\n"),
    ],
    P + "Entries.lean": [
        ("    (Exp.shrBy a b).denote ρ = x >>> y := by subst ha hb; rfl\n",
         "    (Exp.shrBy a b).denote ρ = x >>> y := by subst ha hb; rfl\n"
         "@[hybrid_realizes] theorem selectEq (c d t f : Exp n) (u v w z : BitVec 32) (hc : c.denote ρ = u)\n"
         "    (hd : d.denote ρ = v) (ht : t.denote ρ = w) (hf : f.denote ρ = z) :\n"
         "    (Exp.selectEq c d t f).denote ρ = if u = v then w else z := by subst hc hd ht hf; rfl\n"),
    ],
}

# ---------------------------------------------------------------- C': type
EDITS["Cp-type"] = {
    P + "Hybrid.lean": [
        ("      unless hTy == (← mkEq (mkApp3 (mkConst ``Exp.denote) n ρ ops[i]!) vals[i]!) do\n",
         "      let d := mkApp3 (mkConst ``Exp.denote) n ρ ops[i]!\n"
         "      unless hTy == (← mkEq d vals[i]!) || hTy == (← mkEq d (mkApp (mkConst ``Int32.toBitVec) vals[i]!)) do\n"),
        ("    let .const _ _ := rhs.getAppFn | return ← bad \"the right side is not a constant applied\"\n",
         "    let rhs := if rhs.isAppOfArity ``Int32.toBitVec 1 then rhs.appArg! else rhs\n"
         "    let .const _ _ := rhs.getAppFn | return ← bad \"the right side is not a constant applied\"\n"),
        ("  let byRfl (t : Expr) : MetaM (Expr × Expr) := do\n"
         "    return (t, ← mkExpectedTypeHint (← mkEqRefl e) (← mkEq (mkApp3 (mkConst ``Exp.denote) n ρ t) e))\n"
         "  let ty ← inferType e\n"
         "  unless ← isBv32 ty do\n"
         "    refuse .precondition m!\"in {fn}, the term{indentExpr e}\\nhas type{indentExpr ty}\\nnot BitVec 32\"\n",
         "  let ty ← inferType e\n"
         "  let i ← withNewMCtxDepth (isDefEq ty (mkConst ``Int32))\n"
         "  let w := if i then mkApp (mkConst ``Int32.toBitVec) e else e\n"
         "  let byRfl (t : Expr) : MetaM (Expr × Expr) := do\n"
         "    return (t, ← mkExpectedTypeHint (← mkEqRefl w) (← mkEq (mkApp3 (mkConst ``Exp.denote) n ρ t) w))\n"
         "  unless i || (← isBv32 ty) do\n"
         "    refuse .precondition m!\"in {fn}, the term{indentExpr e}\\nhas type{indentExpr ty}\\nnot BitVec 32 or Int32\"\n"),
        ("  if !e.hasFVar && (e.isAppOfArity ``OfNat.ofNat 3",
         "  if !i && !e.hasFVar && (e.isAppOfArity ``OfNat.ofNat 3"),
        ("/-- The term `Body n` of a body and a proof of `b.denote ρ = e`. -/\n"
         "partial def walkBody (fn : Name) (vars : List Expr) (e : Expr) : MetaM (Expr × Expr) := do\n"
         "  let n := mkNatLit vars.length\n"
         "  let ρ ← mkListLit bv32 vars\n",
         "/-- The word of an `Int32` (`Int32.toBitVec`); a `BitVec 32` is its own word. -/\n"
         "def word (e : Expr) : MetaM Expr := do\n"
         "  return if ← withNewMCtxDepth (isDefEq (← inferType e) (mkConst ``Int32)) then\n"
         "    mkApp (mkConst ``Int32.toBitVec) e else e\n\n"
         "/-- The term `Body n` of a body and a proof of `b.denote ρ = e`. -/\n"
         "partial def walkBody (fn : Name) (vars : List Expr) (e : Expr) : MetaM (Expr × Expr) := do\n"
         "  let n := mkNatLit vars.length\n"
         "  let ρ ← mkListLit bv32 (← vars.mapM fun x => word x)\n"),
    ],
    P + "CPrime.lean": [
        ("      unless ← isBv32 (← inferType body) do\n"
         "        refuse .precondition m!\"the value of {f} is not written with its parameters, or its result is not BitVec 32\"\n",
         "      let carrier ← inferType body\n"
         "      unless (← isBv32 carrier) || (← withNewMCtxDepth (isDefEq carrier (mkConst ``Int32))) do\n"
         "        refuse .precondition m!\"the value of {f} is not written with its parameters, or its result is not BitVec 32 or Int32\"\n"),
        ("        unless ← isBv32 (← inferType x) do\n"
         "          refuse .precondition m!\"the parameter {xName} of {f} has type{indentExpr (← inferType x)}\\nnot BitVec 32\"\n",
         "        unless ← withNewMCtxDepth (isDefEq (← inferType x) carrier) do\n"
         "          refuse .precondition m!\"the parameter {xName} of {f} has type{indentExpr (← inferType x)}\\nnot {carrier}\"\n"),
        ("      let ρ ← mkListLit bv32 xs.toList\n",
         "      let ρ ← mkListLit bv32 (← xs.toList.mapM fun x => word x)\n"),
        ("      -- The statement: C's fixed template `∀ xs, M.denote [xs] = spec xs`.\n"
         "      let lhs := mkApp2 (mkConst ``Model.denote) (mkConst name) ρ\n"
         "      let type ← mkForallFVars xs (mkApp3 (mkConst ``Eq [1]) bv32 lhs (mkAppN spec xs))\n",
         "      -- The statement: `∀ xs, M.denote [xs] = spec xs`, or `… = (spec xs).toBitVec` for `Int32`.\n"
         "      let lhs := mkApp2 (mkConst ``Model.denote) (mkConst name) ρ\n"
         "      let type ← mkForallFVars xs (mkApp3 (mkConst ``Eq [1]) bv32 lhs (← word (mkAppN spec xs)))\n"),
    ],
    P + "Entries.lean": [
        ("    (Exp.shrBy a b).denote ρ = x >>> y := by subst ha hb; rfl\n",
         "    (Exp.shrBy a b).denote ρ = x >>> y := by subst ha hb; rfl\n"
         "@[hybrid_realizes] theorem addI (u v : Int32) (ha : a.denote ρ = u.toBitVec)\n"
         "    (hb : b.denote ρ = v.toBitVec) : (Exp.add a b).denote ρ = (u + v).toBitVec := by\n"
         "  simp only [Exp.denote, ha, hb]; rfl\n"),
    ],
}


def main():
    for name, files in EDITS.items():
        for rel, reps in files.items():
            s = open(os.path.join(F1, "h13", "pristine", rel)).read()
            for old, new in reps:
                if s.count(old) != 1:
                    sys.exit(f"{name}: {rel}: replacement does not apply exactly once: {old[:80]!r}")
                s = s.replace(old, new)
            dst = os.path.join(F1, "h13", name, rel)
            os.makedirs(os.path.dirname(dst), exist_ok=True)
            open(dst, "w").write(s)
        print(name, "->", list(files))


if __name__ == "__main__":
    main()
