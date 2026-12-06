import ConvFusion.Pipeline
import NttConvolution.Controls

/-!
# Tabulated evaluation, for the generator

The definitions of `Pipeline` evaluate a chain as nested functions, so a compiled evaluation
recomputes the values of each step for every use. The generator evaluates on lists instead:
after each step, the values on the indices below `n` are tabulated (`runChainL`, `runPlanL`,
`lconvL`). These theorems show that the tabulated values are those of the definitions on the
indices below `n` (below `2 * n` for the linear convolution), because every step reads its
signal on these indices only. `seq` is `NttConvolution.seq`: the list read as a sequence,
zero after its end.

This module depends on Lean core and `NttConvolution` only.
-/

namespace ConvFusion

open NttConvolution

theorem seq_map_range {n j : Nat} (g : Nat → Nat) (hj : j < n) :
    seq ((List.range n).map g) j = g j := by
  simp [seq, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]

theorem runChain_congr {m n w winv ninv : Nat} (ss : List Step) {y y' : Nat → Nat}
    (hy : ∀ j, j < n → y j = y' j) (k : Nat) (hk : k < n) :
    runChain m n w winv ninv ss y k = runChain m n w winv ninv ss y' k := by
  induction ss generalizing y y' with
  | nil => exact hy k hk
  | cons s rest ih => exact ih (fun j hj => s.run_congr hy j hj)

/-- A chain on lists: the values below `n` after each step. -/
def runChainL (m n w winv ninv : Nat) : List Step → List Nat → List Nat
  | [], l => l
  | s :: rest, l =>
    runChainL m n w winv ninv rest ((List.range n).map (s.run m n w winv ninv (seq l)))

/-- A plan on lists: the values below `n` after each step. -/
def runPlanL (m n w winv ninv : Nat) : List Plan → List Nat → List Nat
  | [], l => l
  | p :: rest, l =>
    runPlanL m n w winv ninv rest ((List.range n).map (p.run m n w winv ninv (seq l)))

theorem runChainL_eq {m n w winv ninv : Nat} (ss : List Step) (l : List Nat) {k : Nat}
    (hk : k < n) :
    seq (runChainL m n w winv ninv ss l) k = runChain m n w winv ninv ss (seq l) k := by
  induction ss generalizing l with
  | nil => rfl
  | cons s rest ih =>
    rw [runChainL, ih, runChain]
    exact runChain_congr rest (fun j hj => seq_map_range _ hj) k hk

theorem runPlanL_eq {m n w winv ninv : Nat} (ps : List Plan) (l : List Nat) {k : Nat}
    (hk : k < n) :
    seq (runPlanL m n w winv ninv ps l) k = runPlan m n w winv ninv ps (seq l) k := by
  induction ps generalizing l with
  | nil => rfl
  | cons p rest ih =>
    rw [runPlanL, ih, runPlan]
    exact runPlan_congr rest (fun j hj => seq_map_range _ hj) k hk

/-- The staged and the fused forms are a chain and a plan. -/
theorem staged_chain (m n w winv ninv : Nat) (x h1 h2 : Nat → Nat) :
    staged m n w winv ninv x h1 h2 = runChain m n w winv ninv [.filter h1, .filter h2] x := rfl

theorem fused_plan (m n w winv ninv : Nat) (x h1 h2 : Nat → Nat) :
    fused m n w winv ninv x h1 h2 =
      runPlan m n w winv ninv [.spectral (spec12 m n w h1 h2)] x := rfl

/-- The linear convolution reads its operands on the indices below its length only. -/
theorem lconv_congr {n : Nat} {a a' b : Nat → Nat} (ha : ∀ i, i < n → a i = a' i) (k : Nat) :
    lconv n a b k = lconv n a' b k :=
  sum_congr fun i hi => sum_congr fun j _ => by rw [ha i hi]

/-- Two linear convolutions of length `L`, the inner one tabulated. -/
def lconvL (L : Nat) (x h1 h2 : Nat → Nat) : List Nat :=
  (List.range L).map (lconv L (seq ((List.range L).map (lconv L x h1))) h2)

theorem lconvL_eq {L k : Nat} (x h1 h2 : Nat → Nat) (hk : k < L) :
    seq (lconvL L x h1 h2) k = lconv L (lconv L x h1) h2 k := by
  rw [lconvL, seq_map_range _ hk]
  exact lconv_congr (fun i hi => seq_map_range _ hi) k

end ConvFusion
