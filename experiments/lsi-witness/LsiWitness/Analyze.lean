import LsiWitness.Op

/-!
# The checker: a convolution with its impulse response, a checked counterexample, or unknown

`analyze n m op` returns one of four verdicts:

* `lsi h`: `structural` recognized the operator from `input`, `shift`, `scale` and `add`, and
  `h` (a list of `n` residues) is its impulse response. `recognition_sound`: the operator is
  the cyclic convolution with `h` modulo `m` (`NttConvolution.cconv`) on every input and every
  index below `n`; so it is linear and shift invariant (`lsi_linear`, `lsi_shiftInvariant`).
* `notLinear w`, `notShiftInvariant w`: a counterexample found in a fixed finite set of probes
  (`linCandidates`, `siCandidates`) and checked by evaluating the whole operator
  (`LinWitness.breaks`, `SiWitness.breaks`). `refutation_sound_linear`,
  `refutation_sound_shift`: the witness breaks the property when evaluated, so the property
  does not hold.
* `unknown`: neither.

Children are never refuted on their own: a parent of a nonlinear child can be linear, as
`scale 0 (square input)` is. A negative verdict is about the whole operator. The checker is
complete on the fragment of `input`, `shift`, `scale` and `add` (`fragment_complete`) and
incomplete outside it (`LsiWitness.Examples`).

This module imports Lean core and `NttConvolution` only; through `NttConvolution` it depends
transitively on `experiments/modular-arithmetic` and evidentc.
-/

namespace LsiWitness

open NttConvolution

/-- `(List.range n).map f` read at an index below `n` is `f` there. -/
theorem getD_map_range {n j : Nat} (hj : j < n) (f : Nat → Nat) :
    ((List.range n).map f).getD j 0 = f j := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_range hj]

/-- The impulse response of an operator of `input`, `shift`, `scale` and `add`, and nothing
for any other constructor or for a child without one. -/
def structural (n m : Nat) : Op → Option (List Nat)
  | .input => some ((List.range n).map fun j => if j = 0 then 1 % m else 0)
  | .shift k a => (structural n m a).map fun h => (List.range n).map fun j => h.getD (cidx n k j) 0
  | .scale c a => (structural n m a).map fun h => (List.range n).map fun j => c * h.getD j 0 % m
  | .add a b =>
    match structural n m a, structural n m b with
    | some ha, some hb => some ((List.range n).map fun j => (ha.getD j 0 + hb.getD j 0) % m)
    | _, _ => none
  | _ => none

/-- `structural` is sound: the operator is the convolution with its result modulo `m`. -/
theorem structural_sound {n m : Nat} :
    ∀ {op : Op} {h : List Nat}, structural n m op = some h →
      ∀ x k, k < n → eval n m op x k = cv n (ofList h) x k % m
  | .input, h, hs, x, k, hk => by
    simp only [structural, Option.some.injEq] at hs
    subst hs
    have hd : ∀ j, j < n →
        ofList ((List.range n).map fun j => if j = 0 then 1 % m else 0) j % m =
          (if j = 0 then 1 else 0) % m := by
      intro j hj
      rw [ofList, getD_map_range hj]
      split <;> simp
    rw [cv_congr hd, cv_delta (fun _ _ => rfl) x hk]
    rfl
  | .shift s a, h, hs, x, k, hk => by
    simp only [structural, Option.map_eq_some_iff] at hs
    obtain ⟨ha, hsa, rfl⟩ := hs
    show eval n m a x (cidx n s k) = _
    rw [structural_sound hsa x _ (cidx_lt hk), ← cv_shift s _ x hk]
    congr 1
    unfold cv
    exact sum_congr fun j hj => by rw [ofList, getD_map_range hj]; rfl
  | .scale c a, h, hs, x, k, hk => by
    simp only [structural, Option.map_eq_some_iff] at hs
    obtain ⟨ha, hsa, rfl⟩ := hs
    show c * eval n m a x k % m = _
    rw [structural_sound hsa x k hk, Nat.mul_mod_mod, ← cv_scale_left]
    exact cv_congr (fun j hj => by simp only [ofList, getD_map_range hj, Nat.mod_mod]) x k
  | .add a b, h, hs, x, k, hk => by
    simp only [structural] at hs
    split at hs
    · next ha hb hsa hsb =>
      simp only [Option.some.injEq] at hs
      subst hs
      show (eval n m a x k + eval n m b x k) % m = _
      rw [structural_sound hsa x k hk, structural_sound hsb x k hk, ← Nat.add_mod,
        ← cv_add_left]
      exact cv_congr (fun j hj => by simp only [ofList, getD_map_range hj, Nat.mod_mod]) x k
    · cases hs
  | .mul _ _, _, hs, _, _, _ | .addConst _ _, _, hs, _, _, _ | .square _, _, hs, _, _, _
  | .zshift _ _, _, hs, _, _, _ | .trunc _ _, _, hs, _, _, _ => by simp [structural] at hs

/-! ## Counterexamples -/

/-- A counterexample to linearity: to additivity on the inputs `x` and `y`, or to
homogeneity with the scalar `c` on the input `x`, at the index `i`. -/
inductive LinWitness where
  | additive (x y : List Nat) (i : Nat)
  | homogeneous (c : Nat) (x : List Nat) (i : Nat)
  deriving Repr, DecidableEq

/-- A counterexample to shift invariance: the input `x`, the delay `s`, the index `i`. -/
structure SiWitness where
  x : List Nat
  s : Nat
  i : Nat
  deriving Repr, DecidableEq

/-- The witness breaks linearity, checked by evaluating the operator. -/
def LinWitness.breaks (n m : Nat) (op : Op) : LinWitness → Bool
  | .additive x y i => decide (i < n) &&
    eval n m op (fun j => ofList x j + ofList y j) i !=
      (eval n m op (ofList x) i + eval n m op (ofList y) i) % m
  | .homogeneous c x i => decide (i < n) &&
    eval n m op (fun j => c * ofList x j) i != c * eval n m op (ofList x) i % m

/-- The witness breaks shift invariance, checked by evaluating the operator. -/
def SiWitness.breaks (n m : Nat) (op : Op) (w : SiWitness) : Bool :=
  decide (w.i < n) &&
    eval n m op (cshift n w.s (ofList w.x)) w.i != cshift n w.s (eval n m op (ofList w.x)) w.i

theorem LinWitness.breaks_not_linear {n m : Nat} {op : Op} {w : LinWitness}
    (hw : w.breaks n m op = true) : ¬ Linear n m op := by
  intro ⟨hadd, hhom⟩
  cases w with
  | additive x y i =>
    simp only [LinWitness.breaks, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hw
    exact hw.2 (hadd _ _ _ hw.1)
  | homogeneous c x i =>
    simp only [LinWitness.breaks, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hw
    exact hw.2 (hhom _ _ _ hw.1)

theorem SiWitness.breaks_not_shiftInvariant {n m : Nat} {op : Op} {w : SiWitness}
    (hw : w.breaks n m op = true) : ¬ ShiftInvariant n m op := by
  intro hsi
  simp only [SiWitness.breaks, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hw
  exact hw.2 (hsi _ _ _ hw.1)

/-! ## Probes -/

/-- The impulse at `j`, of length `n`. -/
def delta (n j : Nat) : List Nat := (List.range n).map fun i => if i = j then 1 else 0

/-- The probe inputs: zero, the impulses, all ones, and the ramp `1, 2, ..., n`. -/
def probes (n : Nat) : List (List Nat) :=
  [List.replicate n 0] ++ (List.range n).map (delta n) ++
    [List.replicate n 1, (List.range n).map (· + 1)]

/-- The candidates for a counterexample to linearity: every ordered pair of probes for
additivity, then the scalars `2` and `m - 1` with every probe for homogeneity, at every index
below `n`. -/
def linCandidates (n m : Nat) : List LinWitness :=
  ((probes n).flatMap fun x => (probes n).flatMap fun y => (List.range n).map (.additive x y)) ++
  ([2, m - 1].flatMap fun c => (probes n).flatMap fun x => (List.range n).map (.homogeneous c x))

/-- The candidates for a counterexample to shift invariance: every probe, every delay from
`1` to `n - 1`, every index below `n`. -/
def siCandidates (n : Nat) : List SiWitness :=
  (probes n).flatMap fun x => ((List.range n).drop 1).flatMap fun s =>
    (List.range n).map fun i => ⟨x, s, i⟩

def findLin (n m : Nat) (op : Op) : Option LinWitness := (linCandidates n m).find? (·.breaks n m op)

def findSi (n m : Nat) (op : Op) : Option SiWitness := (siCandidates n).find? (·.breaks n m op)

/-! ## The checker -/

inductive Verdict where
  | lsi (h : List Nat)
  | notLinear (w : LinWitness)
  | notShiftInvariant (w : SiWitness)
  | unknown
  deriving Repr, DecidableEq

def analyze (n m : Nat) (op : Op) : Verdict :=
  match structural n m op with
  | some h => .lsi h
  | none =>
    match findLin n m op with
    | some w => .notLinear w
    | none =>
      match findSi n m op with
      | some w => .notShiftInvariant w
      | none => .unknown

theorem analyze_lsi {n m : Nat} {op : Op} {h : List Nat} (ha : analyze n m op = .lsi h) :
    structural n m op = some h := by
  unfold analyze at ha
  split at ha
  · cases ha; assumption
  · split at ha
    · cases ha
    · split at ha <;> cases ha

/-- **Soundness of recognition.** If the checker returns `lsi h`, the operator is the cyclic
convolution with `h` modulo `m`, on every input and every index below `n`. -/
theorem recognition_sound {n m : Nat} {op : Op} {h : List Nat} (ha : analyze n m op = .lsi h)
    (x : Nat → Nat) {k : Nat} (hk : k < n) : eval n m op x k = cconv n (ofList h) x k % m := by
  rw [cconv_eq_cv hk]
  exact structural_sound (analyze_lsi ha) x k hk

theorem lsi_linear {n m : Nat} {op : Op} {h : List Nat} (ha : analyze n m op = .lsi h) :
    Linear n m op :=
  cv_linear (h := ofList h) fun x _ hk => structural_sound (analyze_lsi ha) x _ hk

theorem lsi_shiftInvariant {n m : Nat} {op : Op} {h : List Nat} (ha : analyze n m op = .lsi h) :
    ShiftInvariant n m op :=
  cv_shiftInvariant (h := ofList h) fun x _ hk => structural_sound (analyze_lsi ha) x _ hk

/-- **Soundness of refutation (linearity).** -/
theorem refutation_sound_linear {n m : Nat} {op : Op} {w : LinWitness}
    (ha : analyze n m op = .notLinear w) : w.breaks n m op = true ∧ ¬ Linear n m op := by
  unfold analyze at ha
  split at ha
  · cases ha
  · split at ha
    · next w' hf =>
      cases ha
      have hb : w.breaks n m op = true := List.find?_some hf
      exact ⟨hb, LinWitness.breaks_not_linear hb⟩
    · split at ha <;> cases ha

/-- **Soundness of refutation (shift invariance).** -/
theorem refutation_sound_shift {n m : Nat} {op : Op} {w : SiWitness}
    (ha : analyze n m op = .notShiftInvariant w) :
    w.breaks n m op = true ∧ ¬ ShiftInvariant n m op := by
  unfold analyze at ha
  split at ha
  · cases ha
  · split at ha
    · cases ha
    · split at ha
      · next w' hf =>
        cases ha
        have hb : w.breaks n m op = true := List.find?_some hf
        exact ⟨hb, SiWitness.breaks_not_shiftInvariant hb⟩
      · cases ha

/-! ## Completeness on a fragment -/

/-- Built from `input`, `shift`, `scale` and `add` only. -/
def Op.basic : Op → Bool
  | .input => true
  | .shift _ a | .scale _ a => a.basic
  | .add a b => a.basic && b.basic
  | _ => false

theorem structural_isSome {n m : Nat} : ∀ {op : Op}, op.basic = true → (structural n m op).isSome
  | .input, _ => rfl
  | .shift _ a, hb => by
    have ih := structural_isSome (n := n) (m := m) (op := a) hb
    rw [structural]
    cases hs : structural n m a with
    | none => rw [hs] at ih; cases ih
    | some _ => rfl
  | .scale _ a, hb => by
    have ih := structural_isSome (n := n) (m := m) (op := a) hb
    rw [structural]
    cases hs : structural n m a with
    | none => rw [hs] at ih; cases ih
    | some _ => rfl
  | .add a b, hb => by
    simp only [Op.basic, Bool.and_eq_true] at hb
    have ha := structural_isSome (n := n) (m := m) hb.1
    have hb' := structural_isSome (n := n) (m := m) hb.2
    simp only [structural]
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp ha
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hb'
    rw [hu, hv]; rfl

/-- **Completeness on the fragment.** Every operator of `input`, `shift`, `scale` and `add` is
recognized. -/
theorem fragment_complete {n m : Nat} {op : Op} (hb : op.basic = true) :
    ∃ h, analyze n m op = .lsi h := by
  obtain ⟨h, hs⟩ := Option.isSome_iff_exists.mp (structural_isSome (n := n) (m := m) hb)
  exact ⟨h, by unfold analyze; rw [hs]⟩

end LsiWitness
