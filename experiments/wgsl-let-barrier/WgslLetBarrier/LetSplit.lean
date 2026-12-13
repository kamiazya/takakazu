import Evidentc.Ir.F32Rewrite

/-!
# H1: the let-split of an `f32` program keeps its value

PREREGISTRATION.md, sections 3.2–3.4. `FExpr.letSplit k e` splits `e` (with its powers
expanded): on `add a b` (`mul a b`) it splits `a`, then `b`, then binds the new `a` to the next
fresh name `letSplitName k` if its root is `add` (`mul`), then the same for the new `b`; on the
other operations it splits the operands left to right and binds nothing. The new declarations
of a declaration go directly before it, those of the result after the last declaration
(`letSplitDecls`). `F32Program.letSplit` applies the core only when it binds something and the
guard `letSplitOk` holds: no name made is a parameter, a name of the `u32` statements, a
declaration name or mentioned by a declaration or the result, and the split program is
`checked`; otherwise it returns the program unchanged. It returns the number of `let`s bound.

The value theorem holds over every interface, for every program (`letSplit_evalWith`). The
distinctness of the names made is taken from the guard (`checked`, through `declNamesFresh`),
not from a lemma that `letSplitName` is injective.
-/

namespace Evidentc.Ir

section LetSplit

variable {F : Type} (ops : Binary32Ops F)

/-- The name of the `k`-th declaration that the split makes. -/
def letSplitName (k : Nat) : String := "ord_" ++ toString k

/-- A split: the declarations made, the new expression and the next counter. -/
abbrev LetSplit := List (String × FExpr) × FExpr × Nat

def FExpr.isAdd : FExpr → Bool | .add _ _ => true | _ => false
def FExpr.isMul : FExpr → Bool | .mul _ _ => true | _ => false

/-- `e` bound to `letSplitName k` when `b` holds; `e` itself otherwise. -/
def LetSplit.bindIf (b : Bool) (k : Nat) (e : FExpr) : LetSplit :=
  if b then ([(letSplitName k, e)], .var (letSplitName k), k + 1) else ([], e, k)

/-- Two operands split in order, then each new operand bound when `isOp` holds of it. -/
def LetSplit.two (isOp : FExpr → Bool) (mk : FExpr → FExpr → FExpr) (sa : LetSplit)
    (sb : Nat → LetSplit) : LetSplit :=
  match sa with
  | (da, a, k) => match sb k with
    | (db, b, k) =>
      let ba := LetSplit.bindIf (isOp a) k a
      let bb := LetSplit.bindIf (isOp b) ba.2.2 b
      (da ++ db ++ ba.1 ++ bb.1, mk ba.2.1 bb.2.1, bb.2.2)

def LetSplit.one (mk : FExpr → FExpr) (s : LetSplit) : LetSplit := (s.1, mk s.2.1, s.2.2)

def LetSplit.four (sa : LetSplit) (sb sc sd : Nat → LetSplit) : LetSplit :=
  match sa with
  | (da, a, k) => match sb k with
    | (db, b, k) => match sc k with
      | (dc, c, k) => match sd k with
        | (dd, d, k) => (da ++ db ++ dc ++ dd, .selectLt a b c d, k)

/-- The split of an expression whose powers are expanded, from the counter `k`. -/
def FExpr.letSplit (k : Nat) : FExpr → LetSplit
  | .add a b => LetSplit.two FExpr.isAdd .add (a.letSplit k) (b.letSplit ·)
  | .mul a b => LetSplit.two FExpr.isMul .mul (a.letSplit k) (b.letSplit ·)
  | .sub a b => LetSplit.two (fun _ => false) .sub (a.letSplit k) (b.letSplit ·)
  | .div a b => LetSplit.two (fun _ => false) .div (a.letSplit k) (b.letSplit ·)
  | .neg a => LetSplit.one .neg (a.letSplit k)
  | .sqrt a => LetSplit.one .sqrt (a.letSplit k)
  | .trunc a => LetSplit.one .trunc (a.letSplit k)
  | .floor a => LetSplit.one .floor (a.letSplit k)
  | .selectLt a b t f => LetSplit.four (a.letSplit k) (b.letSplit ·) (t.letSplit ·) (f.letSplit ·)
  | e => ([], e, k)

/-- The declarations, then the result `r`, each with its powers expanded and split from the
counter `k`: the new declarations, the new result and the names made, in order. -/
def letSplitDecls (r : FExpr) (k : Nat) :
    List (String × FExpr) → List (String × FExpr) × FExpr × List String
  | [] => match r.expandPow.letSplit k with | (d, r', _) => (d, r', d.map (·.1))
  | (n, e) :: ds => match e.expandPow.letSplit k with
    | (d, e', k) => match letSplitDecls r k ds with
      | (rest, r', made) => (d ++ (n, e') :: rest, r', d.map (·.1) ++ made)

/-- The core of the transformation, with the names it makes. -/
def F32Program.letSplitCore (p : F32Program) : F32Program × List String :=
  match letSplitDecls p.result 0 p.decls with
  | (ds, r, made) => ({ p with decls := ds, result := r }, made)

/-- The guard: no name made is a parameter, a name of the `u32` statements, a declaration
name, or mentioned by a declaration or the result of `p`; and the core is `checked`. -/
def F32Program.letSplitOk (p : F32Program) : Bool :=
  p.letSplitCore.2.all (fun x => !(p.params.map (·.1)).contains x && !(stmtNames p.body).contains x
    && !(Ir.declNames p.body).contains x && !p.declNames.contains x
    && !p.decls.any (·.2.mentions x) && !p.result.mentions x) && p.letSplitCore.1.checked

/-- The core when it binds something and the guard holds, with the number of `let`s bound;
otherwise the program unchanged and `0`. -/
def F32Program.letSplit (p : F32Program) : F32Program × Nat :=
  if (!p.letSplitCore.2.isEmpty && p.letSplitOk) = true then
    (p.letSplitCore.1, p.letSplitCore.2.length)
  else (p, 0)

theorem F32Program.letSplit_eq_core_of_guard (p : F32Program)
    (h : (!p.letSplitCore.2.isEmpty && p.letSplitOk) = true) : p.letSplit.1 = p.letSplitCore.1 := by
  simp only [F32Program.letSplit, h, if_true]

/-! ## The value of a split -/

/-- `f` and `g` bind every name outside `M` alike. -/
def LookupAgree (M : List String) (f g : List (String × F)) : Prop :=
  ∀ x, x ∉ M → f.lookup x = g.lookup x

theorem FWord.evalWith_congr_lookup {f g : List (String × F)} :
    ∀ w : FWord, (∀ x, w.reads x = true → f.lookup x = g.lookup x) →
      w.evalWith ops f = w.evalWith ops g
  | .ofF32 n, h => by simp only [FWord.evalWith, h n (by simp [FWord.reads])]
  | .shl w _, h => by
    simp only [FWord.evalWith, FWord.evalWith_congr_lookup w (fun x hx => h x (by
      simpa [FWord.reads] using hx))]

/-- An expression reads its environment only through the names it mentions. -/
theorem FExpr.evalWith_congr_lookup (env : Env) {f g : List (String × F)} :
    ∀ e : FExpr, (∀ x, e.mentions x = true → f.lookup x = g.lookup x) →
      e.evalWith ops env f = e.evalWith ops env g := by
  intro e
  induction e with
  | var n | pow n _ | exponentField n =>
    intro h; simp only [FExpr.evalWith, h n (by simp [FExpr.mentions])]
  | lit _ _ | ofU32 _ => intro _; rfl
  | ofBits w => intro h; simp only [FExpr.evalWith, FWord.evalWith_congr_lookup ops w h]
  | add a b iha ihb | sub a b iha ihb | mul a b iha ihb | div a b iha ihb =>
    intro h
    simp only [FExpr.evalWith, iha fun x hx => h x (by simp [FExpr.mentions, hx]),
      ihb fun x hx => h x (by simp [FExpr.mentions, hx])]
  | neg a ih | sqrt a ih | trunc a ih | floor a ih =>
    intro h; simp only [FExpr.evalWith, ih fun x hx => h x (by simp [FExpr.mentions, hx])]
  | selectLt a b t f iha ihb iht ihf =>
    intro h
    simp only [FExpr.evalWith, iha fun x hx => h x (by simp [FExpr.mentions, hx]),
      ihb fun x hx => h x (by simp [FExpr.mentions, hx]),
      iht fun x hx => h x (by simp [FExpr.mentions, hx]),
      ihf fun x hx => h x (by simp [FExpr.mentions, hx])]

theorem FExpr.evalWith_agree {M : List String} {f g : List (String × F)} (env : Env)
    (h : LookupAgree M f g) (e : FExpr) (he : ∀ x ∈ M, e.mentions x = false) :
    e.evalWith ops env f = e.evalWith ops env g :=
  e.evalWith_congr_lookup ops env fun x hx => h x fun hm => by simp [he x hm] at hx

theorem FExpr.mentions_expandPow {x : String} :
    ∀ e : FExpr, e.mentions x = false → e.expandPow.mentions x = false := by
  intro e
  induction e with
  | pow y n =>
    intro h; simp only [FExpr.expandPow]; split
    · exact powSq_induction FExpr.mul (.lit 1 0) (.var y) (fun e : FExpr => e.mentions x = false)
        (by simpa [FExpr.mentions] using h) (fun a b ha hb => by simp [FExpr.mentions, ha, hb]) n ‹_›
    · exact h
  | var _ | lit _ _ | ofU32 _ | ofBits _ | exponentField _ => exact id
  | add a b iha ihb | sub a b iha ihb | mul a b iha ihb | div a b iha ihb =>
    intro h; simp only [FExpr.mentions, Bool.or_eq_false_iff] at h
    simp [FExpr.expandPow, FExpr.mentions, iha h.1, ihb h.2]
  | neg a ih | sqrt a ih | trunc a ih | floor a ih =>
    intro h; simp only [FExpr.mentions] at h; simp [FExpr.expandPow, FExpr.mentions, ih h]
  | selectLt a b t f iha ihb iht ihf =>
    intro h; simp only [FExpr.mentions, Bool.or_eq_false_iff] at h
    simp [FExpr.expandPow, FExpr.mentions, iha h.1.1.1, ihb h.1.1.2, iht h.1.2, ihf h.2]

theorem execFDecls_append (env : Env) : ∀ (ds es : List (String × FExpr)) (f : List (String × F)),
    execFDecls ops env (ds ++ es) f = (execFDecls ops env ds f).bind (execFDecls ops env es)
  | [], _, _ => rfl
  | (n, e) :: ds, es, f => by
    simp only [List.cons_append, execFDecls]
    cases e.evalWith ops env f with
    | none => rfl
    | some v => exact execFDecls_append env ds es _

theorem execFDecls_lookup (env : Env) : ∀ (ds : List (String × FExpr)) (f f' : List (String × F)),
    execFDecls ops env ds f = some f' → ∀ x, x ∉ ds.map (·.1) → f'.lookup x = f.lookup x
  | [], f, f', h, _, _ => by cases h; rfl
  | (n, e) :: ds, f, f', h, x, hx => by
    simp only [List.map_cons, List.mem_cons, not_or] at hx
    simp only [execFDecls] at h
    cases hv : e.evalWith ops env f with
    | none => simp [hv] at h
    | some v =>
      simp only [hv, Option.bind_eq_bind, Option.bind_some] at h
      rw [execFDecls_lookup env ds _ f' h x hx.2, fenvLookup_cons_ne hx.1]

/-- The declarations `ds`, run in front of any `f` that agrees with `g` off `M`, then the
expressions `es'`, compute what `es` compute in `g`, also after more bindings that keep the
names of `ds`; where `ds` has no value, some expression of `es` has none. -/
def SplitSpec (M : List String) (env : Env) (ds : List (String × FExpr)) (es' es : List FExpr) :
    Prop :=
  ∀ f g : List (String × F), LookupAgree M f g →
    (execFDecls ops env ds f = none ∧ none ∈ es.map (·.evalWith ops env g)) ∨
    ∃ f', execFDecls ops env ds f = some f' ∧ LookupAgree M f' g ∧
      ∀ f'', LookupAgree M f'' g → (∀ x ∈ ds.map (·.1), f''.lookup x = f'.lookup x) →
        es'.map (·.evalWith ops env f'') = es.map (·.evalWith ops env g)

variable {ops} {M : List String} {env : Env}

theorem SplitSpec.leaf {e : FExpr} (he : ∀ x ∈ M, e.mentions x = false) :
    SplitSpec ops M env [] [e] [e] :=
  fun f _ h => .inr ⟨f, rfl, h, fun _ h' _ => by simp [FExpr.evalWith_agree ops env h' e he]⟩

theorem SplitSpec.append {da db : List (String × FExpr)} {as' as bs' bs : List FExpr}
    (hA : SplitSpec ops M env da as' as) (hB : SplitSpec ops M env db bs' bs)
    (hnd : ((da ++ db).map (·.1)).Nodup) : SplitSpec ops M env (da ++ db) (as' ++ bs') (as ++ bs) := by
  intro f g hfg
  simp only [List.map_append, List.Nodup, List.pairwise_append] at hnd
  rcases hA f g hfg with ⟨h1, h2⟩ | ⟨fa, ha, hag, hA⟩
  · refine .inl ⟨by rw [execFDecls_append, h1]; rfl, ?_⟩
    simp only [List.map_append, List.mem_append]; exact .inl h2
  rcases hB fa g hag with ⟨h1, h2⟩ | ⟨fb, hb, hbg, hB⟩
  · refine .inl ⟨by rw [execFDecls_append, ha]; exact h1, ?_⟩
    simp only [List.map_append, List.mem_append]; exact .inr h2
  refine .inr ⟨fb, by rw [execFDecls_append, ha]; exact hb, hbg, fun f'' h1 h2 => ?_⟩
  simp only [List.map_append, List.mem_append] at h2 ⊢
  rw [hA f'' h1 fun x hx => (h2 x (.inl hx)).trans (execFDecls_lookup ops env db fa fb hb x
      fun hx' => hnd.2.2 x hx x hx' rfl), hB f'' h1 fun x hx => h2 x (.inr hx)]

theorem SplitSpec.bind {ds : List (String × FExpr)} {l1 l2 es : List FExpr} {e' : FExpr}
    {t : String} (hS : SplitSpec ops M env ds (l1 ++ e' :: l2) es) (htM : t ∈ M)
    (ht : t ∉ ds.map (·.1)) : SplitSpec ops M env (ds ++ [(t, e')]) (l1 ++ .var t :: l2) es := by
  intro f g hfg
  rcases hS f g hfg with ⟨h1, h2⟩ | ⟨f', h1, hag, hS'⟩
  · exact .inl ⟨by rw [execFDecls_append_one, h1]; rfl, h2⟩
  have key := hS' f' hag fun _ _ => rfl
  cases hv : e'.evalWith ops env f' with
  | none => exact .inl ⟨by rw [execFDecls_append_one, h1]; simp [hv],
      key ▸ List.mem_map.mpr ⟨e', by simp, hv⟩⟩
  | some v =>
    refine .inr ⟨(t, v) :: f', by rw [execFDecls_append_one, h1]; simp [hv], fun x hx => ?_,
      fun f'' h1' h2' => ?_⟩
    · rw [fenvLookup_cons_ne fun h => hx (by rw [h]; exact htM)]; exact hag x hx
    have hds : ∀ x ∈ ds.map (·.1), f''.lookup x = f'.lookup x := fun x hx => by
      rw [h2' x (by simp only [List.map_append, List.mem_append]; exact .inl hx),
        fenvLookup_cons_ne fun h => ht (by rw [← h]; exact hx)]
    have k2 := hS' f'' h1' hds
    have hm := k2.trans key.symm
    simp only [List.map_append, List.map_cons] at hm
    have he := (List.cons.inj (List.append_inj hm (by simp)).2).1
    rw [← k2]
    simp only [List.map_append, List.map_cons, he, hv, FExpr.evalWith,
      h2' t (by simp), List.lookup, beq_self_eq_true]

theorem SplitSpec.bindIf {ds : List (String × FExpr)} {l1 l2 es : List FExpr} {e' : FExpr}
    {b : Bool} {k : Nat} (hS : SplitSpec ops M env ds (l1 ++ e' :: l2) es)
    (hnd : ((ds ++ (LetSplit.bindIf b k e').1).map (·.1)).Nodup)
    (hM : ∀ x ∈ (ds ++ (LetSplit.bindIf b k e').1).map (·.1), x ∈ M) :
    SplitSpec ops M env (ds ++ (LetSplit.bindIf b k e').1) (l1 ++ (LetSplit.bindIf b k e').2.1 :: l2)
      es := by
  unfold LetSplit.bindIf at *
  split
  · next hb =>
    simp only [hb, if_true, List.map_append, List.Nodup, List.pairwise_append] at hnd hM
    exact hS.bind (hM _ (by simp)) fun h => hnd.2.2 _ h _ (by simp) rfl
  · simpa using hS

theorem SplitSpec.node {ds : List (String × FExpr)} {es' es : List FExpr} {x' x : FExpr}
    (hS : SplitSpec ops M env ds es' es)
    (hmk : ∀ f g, es'.map (·.evalWith ops env f) = es.map (·.evalWith ops env g) →
      x'.evalWith ops env f = x.evalWith ops env g)
    (hn : ∀ g, none ∈ es.map (·.evalWith ops env g) → x.evalWith ops env g = none) :
    SplitSpec ops M env ds [x'] [x] := by
  intro f g hfg
  rcases hS f g hfg with ⟨h1, h2⟩ | ⟨f', h1, hag, hS⟩
  · exact .inl ⟨h1, by simp [hn g h2]⟩
  · exact .inr ⟨f', h1, hag, fun f'' a b => by simp [hmk f'' g (hS f'' a b)]⟩

theorem nodup_prefix {l1 l2 : List (String × FExpr)} (h : ((l1 ++ l2).map (·.1)).Nodup) :
    (l1.map (·.1)).Nodup := by
  rw [List.map_append] at h; exact h.sublist (List.sublist_append_left _ _)

theorem nodup_suffix {l1 l2 : List (String × FExpr)} (h : ((l1 ++ l2).map (·.1)).Nodup) :
    (l2.map (·.1)).Nodup := by
  rw [List.map_append] at h; exact h.sublist (List.sublist_append_right _ _)

theorem sub_prefix {l1 l2 : List (String × FExpr)} (h : ∀ x ∈ (l1 ++ l2).map (·.1), x ∈ M) :
    ∀ x ∈ l1.map (·.1), x ∈ M := fun x hx => h x (by
  rw [List.map_append]; exact List.mem_append_left _ hx)

theorem sub_suffix {l1 l2 : List (String × FExpr)} (h : ∀ x ∈ (l1 ++ l2).map (·.1), x ∈ M) :
    ∀ x ∈ l2.map (·.1), x ∈ M := fun x hx => h x (by
  rw [List.map_append]; exact List.mem_append_right _ hx)

/-- The value of a split, for a binary node whose value is `φ` of its operands. -/
theorem LetSplit.two_spec {isOp : FExpr → Bool} {mk : FExpr → FExpr → FExpr} (φ : F → F → F)
    (hφ : ∀ a b f, (mk a b).evalWith ops env f =
      (do pure (φ (← a.evalWith ops env f) (← b.evalWith ops env f)) : Option F))
    {a b : FExpr} {sa : LetSplit} {sb : Nat → LetSplit}
    (hA : (sa.1.map (·.1)).Nodup → (∀ x ∈ sa.1.map (·.1), x ∈ M) →
      SplitSpec ops M env sa.1 [sa.2.1] [a])
    (hB : ∀ k, ((sb k).1.map (·.1)).Nodup → (∀ x ∈ (sb k).1.map (·.1), x ∈ M) →
      SplitSpec ops M env (sb k).1 [(sb k).2.1] [b])
    (hnd : ((LetSplit.two isOp mk sa sb).1.map (·.1)).Nodup)
    (hM : ∀ x ∈ (LetSplit.two isOp mk sa sb).1.map (·.1), x ∈ M) :
    SplitSpec ops M env (LetSplit.two isOp mk sa sb).1 [(LetSplit.two isOp mk sa sb).2.1]
      [mk a b] := by
  obtain ⟨da, a', k1⟩ := sa
  rcases hsb : sb k1 with ⟨db, b', k2⟩
  have hB' := hB k1; rw [hsb] at hB'
  simp only [LetSplit.two, hsb] at hnd hM ⊢
  have s1 := SplitSpec.append (as' := [a']) (bs' := [b'])
    (hA (nodup_prefix (nodup_prefix (nodup_prefix hnd))) (sub_prefix (sub_prefix (sub_prefix hM))))
    (hB' (nodup_suffix (nodup_prefix (nodup_prefix hnd))) (sub_suffix (sub_prefix (sub_prefix hM))))
    (nodup_prefix (nodup_prefix hnd))
  have s2 := SplitSpec.bindIf (l1 := []) (b := isOp a') (k := k2) s1 (nodup_prefix hnd) (sub_prefix hM)
  have s3 := SplitSpec.bindIf (l1 := [(LetSplit.bindIf (isOp a') k2 a').2.1]) (l2 := [])
    (b := isOp b') (k := (LetSplit.bindIf (isOp a') k2 a').2.2) s2 hnd hM
  refine SplitSpec.node s3 (fun f g h => ?_) (fun g h => ?_)
  · simp only [List.map_cons, List.map_nil, List.cons.injEq, List.singleton_append] at h
    rw [hφ, hφ, h.1, h.2.1]
  · simp only [List.map_cons, List.map_nil, List.mem_cons, List.mem_singleton,
      List.not_mem_nil, or_false, List.cons_append, List.nil_append] at h
    rw [hφ]; rcases h with h | h <;> rw [← h] <;> cases a.evalWith ops env g <;> rfl

theorem LetSplit.one_spec {mk : FExpr → FExpr} (φ : F → F)
    (hφ : ∀ a f, (mk a).evalWith ops env f = (do pure (φ (← a.evalWith ops env f)) : Option F))
    {a : FExpr} {sa : LetSplit} (hA : SplitSpec ops M env sa.1 [sa.2.1] [a]) :
    SplitSpec ops M env (LetSplit.one mk sa).1 [(LetSplit.one mk sa).2.1] [mk a] := by
  refine SplitSpec.node hA (fun f g h => ?_) (fun g h => ?_)
  · simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
    simp only [LetSplit.one]; rw [hφ, hφ, h]
  · simp only [List.map_cons, List.map_nil, List.mem_singleton] at h; rw [hφ, ← h]; rfl

theorem LetSplit.four_spec {a b t f : FExpr} {sa : LetSplit} {sb sc sd : Nat → LetSplit}
    (hA : (sa.1.map (·.1)).Nodup → (∀ x ∈ sa.1.map (·.1), x ∈ M) →
      SplitSpec ops M env sa.1 [sa.2.1] [a])
    (hB : ∀ k, ((sb k).1.map (·.1)).Nodup → (∀ x ∈ (sb k).1.map (·.1), x ∈ M) →
      SplitSpec ops M env (sb k).1 [(sb k).2.1] [b])
    (hC : ∀ k, ((sc k).1.map (·.1)).Nodup → (∀ x ∈ (sc k).1.map (·.1), x ∈ M) →
      SplitSpec ops M env (sc k).1 [(sc k).2.1] [t])
    (hD : ∀ k, ((sd k).1.map (·.1)).Nodup → (∀ x ∈ (sd k).1.map (·.1), x ∈ M) →
      SplitSpec ops M env (sd k).1 [(sd k).2.1] [f])
    (hnd : ((LetSplit.four sa sb sc sd).1.map (·.1)).Nodup)
    (hM : ∀ x ∈ (LetSplit.four sa sb sc sd).1.map (·.1), x ∈ M) :
    SplitSpec ops M env (LetSplit.four sa sb sc sd).1 [(LetSplit.four sa sb sc sd).2.1]
      [.selectLt a b t f] := by
  obtain ⟨da, a', k1⟩ := sa
  rcases hsb : sb k1 with ⟨db, b', k2⟩
  rcases hsc : sc k2 with ⟨dc, t', k3⟩
  rcases hsd : sd k3 with ⟨dd, f', k4⟩
  have hB' := hB k1; have hC' := hC k2; have hD' := hD k3
  rw [hsb] at hB'; rw [hsc] at hC'; rw [hsd] at hD'
  simp only [LetSplit.four, hsb, hsc, hsd] at hnd hM ⊢
  have s := ((((hA (nodup_prefix (nodup_prefix (nodup_prefix hnd)))
    (sub_prefix (sub_prefix (sub_prefix hM)))).append
    (hB' (nodup_suffix (nodup_prefix (nodup_prefix hnd))) (sub_suffix (sub_prefix (sub_prefix hM))))
    (nodup_prefix (nodup_prefix hnd))).append
    (hC' (nodup_suffix (nodup_prefix hnd)) (sub_suffix (sub_prefix hM))) (nodup_prefix hnd)).append
    (hD' (nodup_suffix hnd) (sub_suffix hM)) hnd)
  refine SplitSpec.node s (fun f g h => ?_) (fun g h => ?_)
  · simp only [List.map_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      List.cons.injEq, and_true] at h
    simp only [FExpr.evalWith, h]
  · simp only [List.map_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at h
    simp only [FExpr.evalWith]
    rcases h with h | h | h | h <;> rw [← h] <;> simp <;>
      cases a.evalWith ops env g <;> simp <;> cases b.evalWith ops env g <;> simp <;>
      cases t.evalWith ops env g <;> simp

/-- The split of an expression computes what the expression computes, where no name of `M`
(which holds the names made) is mentioned by it and the names made are distinct. -/
theorem FExpr.letSplit_spec (e : FExpr) : ∀ k, (∀ x ∈ M, e.mentions x = false) →
    ((e.letSplit k).1.map (·.1)).Nodup → (∀ x ∈ (e.letSplit k).1.map (·.1), x ∈ M) →
    SplitSpec ops M env (e.letSplit k).1 [(e.letSplit k).2.1] [e] := by
  induction e with
  | add a b iha ihb | sub a b iha ihb | mul a b iha ihb | div a b iha ihb =>
    intro k hm
    simp only [FExpr.mentions, Bool.or_eq_false_iff] at hm
    simp only [FExpr.letSplit]
    exact LetSplit.two_spec _ (fun _ _ _ => rfl) (iha k fun x hx => (hm x hx).1)
      (fun k => ihb k fun x hx => (hm x hx).2)
  | neg a ih | sqrt a ih | trunc a ih | floor a ih =>
    intro k hm hnd hM
    simp only [FExpr.mentions] at hm
    simp only [FExpr.letSplit] at hnd hM ⊢
    exact LetSplit.one_spec _ (fun _ _ => rfl) (ih k hm hnd hM)
  | selectLt a b t f iha ihb iht ihf =>
    intro k hm hnd hM
    simp only [FExpr.mentions, Bool.or_eq_false_iff] at hm
    simp only [FExpr.letSplit] at hnd hM ⊢
    exact LetSplit.four_spec (iha k fun x hx => (hm x hx).1.1.1)
      (fun k => ihb k fun x hx => (hm x hx).1.1.2) (fun k => iht k fun x hx => (hm x hx).1.2)
      (fun k => ihf k fun x hx => (hm x hx).2) hnd hM
  | var _ | lit _ _ | ofU32 _ | pow _ _ | ofBits _ | exponentField _ =>
    intro k hm _ _; exact SplitSpec.leaf hm

theorem LookupAgree.cons {f g : List (String × F)} (h : LookupAgree M f g) (n : String) (v : F) :
    LookupAgree M ((n, v) :: f) ((n, v) :: g) := fun x hx => by
  simp only [List.lookup]; split <;> simp_all [h x hx]

/-- The split declarations and result compute what the declarations and result compute. -/
theorem letSplitDecls_spec {r : FExpr} (hr : ∀ x ∈ M, r.mentions x = false) :
    ∀ (ds : List (String × FExpr)) (k : Nat) (f g : List (String × F)),
      (∀ d ∈ ds, ∀ x ∈ M, d.2.mentions x = false) → ((letSplitDecls r k ds).2.2).Nodup →
      (∀ x ∈ (letSplitDecls r k ds).2.2, x ∈ M) → LookupAgree M f g →
      (execFDecls ops env (letSplitDecls r k ds).1 f).bind
          ((letSplitDecls r k ds).2.1.evalWith ops env) =
        (execFDecls ops env ds g).bind (r.evalWith ops env)
  | [], k, f, g, _, hnd, hM, hfg => by
    have spec := r.expandPow.letSplit_spec (ops := ops) (env := env) k
      fun x hx => FExpr.mentions_expandPow _ (hr x hx)
    rcases hs : r.expandPow.letSplit k with ⟨d, r', k'⟩
    rw [hs] at spec
    simp only [letSplitDecls, hs] at hnd hM ⊢
    rcases spec hnd hM f g hfg with ⟨h1, h2⟩ | ⟨f', h1, _, hS⟩
    · simp only [List.map_cons, List.map_nil, List.mem_singleton, FExpr.evalWith_expandPow] at h2
      simp [h1, execFDecls, ← h2]
    · have key := hS f' (by assumption) fun _ _ => rfl
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true,
        FExpr.evalWith_expandPow] at key
      simp [h1, execFDecls, key]
  | (n, e) :: ds, k, f, g, hd, hnd, hM, hfg => by
    have spec := e.expandPow.letSplit_spec (ops := ops) (env := env) k
      fun x hx => FExpr.mentions_expandPow _ (hd (n, e) (by simp) x hx)
    rcases hs : e.expandPow.letSplit k with ⟨d, e', k1⟩
    rw [hs] at spec
    have ih := letSplitDecls_spec hr ds k1
    rcases hr' : letSplitDecls r k1 ds with ⟨rest, r', made⟩
    rw [hr'] at ih
    simp only [letSplitDecls, hs, hr'] at hnd hM ⊢
    have hnd' := hnd; simp only [List.Nodup, List.pairwise_append] at hnd'
    rcases spec hnd'.1 (fun x hx => hM x (List.mem_append_left _ hx)) f g hfg with
      ⟨h1, h2⟩ | ⟨f', h1, hag, hS⟩
    · simp only [List.map_cons, List.map_nil, List.mem_singleton, FExpr.evalWith_expandPow] at h2
      simp [execFDecls_append, h1, execFDecls, ← h2]
    · have key := hS f' hag fun _ _ => rfl
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true,
        FExpr.evalWith_expandPow] at key
      rw [execFDecls_append, h1]
      simp only [execFDecls, key, Option.bind_eq_bind, Option.bind_some]
      cases e.evalWith ops env g with
      | none => rfl
      | some v =>
        exact ih _ _ (fun d hd' => hd d (by simp [hd'])) hnd'.2.1
          (fun x hx => hM x (List.mem_append_right _ hx)) (hag.cons n v)

theorem letSplitDecls_sublist (r : FExpr) : ∀ (ds : List (String × FExpr)) (k : Nat),
    (letSplitDecls r k ds).2.2.Sublist ((letSplitDecls r k ds).1.map (·.1))
  | [], k => by
    rcases hs : r.expandPow.letSplit k with ⟨d, r', k'⟩
    simp only [letSplitDecls, hs]; exact List.Sublist.refl _
  | (n, e) :: ds, k => by
    rcases hs : e.expandPow.letSplit k with ⟨d, e', k1⟩
    have ih := letSplitDecls_sublist r ds k1
    rcases hr : letSplitDecls r k1 ds with ⟨rest, r', made⟩
    rw [hr] at ih
    simp only [letSplitDecls, hs, hr, List.map_append, List.map_cons]
    exact (List.Sublist.refl _).append (ih.cons n)

/-! ## The theorems of H1 -/

variable (ops)

/-- **The let-split program returns what the program returns**, over every binary32 interface,
on every list of arguments, for every program. -/
theorem F32Program.letSplit_evalWith (p : F32Program) (args : List (BitVec 32 ⊕ F)) :
    p.letSplit.1.evalWith ops args = p.evalWith ops args := by
  rcases hs : letSplitDecls p.result 0 p.decls with ⟨ds, r, made⟩
  have hc : p.letSplitCore = ({ p with decls := ds, result := r }, made) := by
    simp only [F32Program.letSplitCore, hs]
  unfold F32Program.letSplit
  split
  · next h =>
    simp only [F32Program.letSplitOk, hc, Bool.and_eq_true] at h
    obtain ⟨-, hg, hck⟩ := h
    have hf : F32Program.declNamesFresh { p with decls := ds, result := r } = true := by
      simp only [F32Program.checked, Bool.and_eq_true] at hck; exact hck.1.1.1.1.1.1.1.2
    rw [F32Program.declNamesFresh_eq] at hf
    simp only [Bool.and_eq_true, decide_eq_true_eq, F32Program.declNames] at hf
    have hsub := letSplitDecls_sublist p.result p.decls 0
    rw [hs] at hsub
    have hx : ∀ x ∈ made, (∀ d ∈ p.decls, d.2.mentions x = false) ∧ p.result.mentions x = false :=
      fun x hx => by
        have := List.all_eq_true.mp hg x hx
        simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false] at this
        exact ⟨fun d hd => by simpa using this.1.2 d hd, this.2⟩
    simp only [hc]
    refine F32Program.evalWith_congr ops p { p with decls := ds, result := r } rfl rfl
      (fun env fenv => ?_) args
    have := letSplitDecls_spec (ops := ops) (M := made) (env := env) (fun x h => (hx x h).2)
      p.decls 0 fenv fenv (fun d hd x h => (hx x h).1 d hd)
      (by rw [hs]; exact hsub.nodup (of_decide_eq_true hf.1))
      (by rw [hs]; exact fun _ h => h) (fun _ _ => rfl)
    rw [hs] at this; exact this
  · rfl

/-- `letSplit_evalWith` in the IR's semantics `Binary32.rne`: the same bits on every list of
arguments. NaN results are the model's single quiet NaN. -/
theorem F32Program.letSplit_eval (p : F32Program) (args : List (BitVec 32 ⊕ BitVec 32)) :
    p.letSplit.1.eval args = p.eval args :=
  F32Program.letSplit_evalWith Binary32.rne p args

/-- A checked program stays checked (by the guard; it holds whether or not the split happens). -/
theorem F32Program.letSplit_checked (p : F32Program) (h : p.checked = true) :
    p.letSplit.1.checked = true := by
  by_cases hg : (!p.letSplitCore.2.isEmpty && p.letSplitOk) = true
  · rw [p.letSplit_eq_core_of_guard hg]
    simp only [F32Program.letSplitOk, Bool.and_eq_true] at hg; exact hg.2.2
  · simp only [F32Program.letSplit, hg]; exact h

/-- Composed with the checked lowering to WGSL. -/
theorem F32Program.letSplit_toWgsl?_eval (name : String) (p : F32Program) (f : Wgsl.F32FnDef)
    (hf : p.letSplit.1.toWgsl? name = .ok f) (args : List (BitVec 32 ⊕ F)) :
    f.evalF32 ops args = p.evalWith ops args := by
  rw [Ir.F32Program.toWgsl?_eval ops name _ f hf, F32Program.letSplit_evalWith]

/-- Composed with the checked lowering to Rust. -/
theorem F32Program.letSplit_toRust?_eval (name : String) (p : F32Program) (f : Rust.F32FnDef)
    (hf : p.letSplit.1.toRust? name = .ok f) (args : List (BitVec 32 ⊕ F)) :
    f.evalF32 ops args = p.evalWith ops args := by
  rw [Ir.F32Program.toRust?_eval ops name _ f hf, F32Program.letSplit_evalWith]

end LetSplit

end Evidentc.Ir
