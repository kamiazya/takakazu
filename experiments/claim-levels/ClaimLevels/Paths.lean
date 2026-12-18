import Evidentc.Claim

/-!
# (f) Keeping guarantees when a CPU fallback runs

An API can run one of several paths (`cpu`, `gpu`, `hybrid`). A requirement is on the API: the
contract its caller sees, whichever path runs. Each path has its own claim, with id
`x@<path>`. The API's claim for `x` is `deriveFrom` over the claims of the paths that can run:
its status is the meet of theirs, and a path without a claim refuses the derivation.

* `apiClaim_le_path`: the API claim is not stronger than the claim of any path that can run;
* `apiClaim_mono`: adding a path never raises the API's status, as long as some path could
  run before (`apiClaim_raise_from_none`: from no path at all, adding one raises `unknown`);
* `not_satisfied_of_missing_path`, `not_satisfied_of_path_below`: an API requirement is unmet
  when a path that can run has no claim, or only claims below it. A GPU-only claim therefore
  never meets an API requirement while a CPU fallback can run without that claim.

The meet is per property. That every path meets a bound does not make the paths agree: equality
between paths (the same bits whichever ran) is a claim of its own, on a pair of paths, and is
not derived here.
-/

namespace ClaimLevels.Paths

open Evident.Verification.Assurance (Claim Status deriveFrom derive combineStatus
  combineStatus_le le_combineStatus Conclusion Support SupportRequirement)

inductive Path where
  | cpu
  | gpu
  | hybrid
  deriving DecidableEq, Repr

def Path.name : Path → String
  | .cpu => "cpu"
  | .gpu => "gpu"
  | .hybrid => "hybrid"

/-- The id of the claim of property `x` on path `p`. -/
def pathId (x : String) (p : Path) : String := x ++ "@" ++ p.name

/-- The claim of property `x` for an API that can run `paths`: the meet over their claims, or
`none` when one of them has no claim. -/
def apiClaim (cs : List Claim) (x : String) (paths : List Path) : Option Claim :=
  deriveFrom cs ("api:" ++ x) "meet over the paths that can run" "" (paths.map (pathId x))

/-- The API requirement: the API claim of `x` exists and reaches `required`. -/
def ApiSatisfied (cs : List Claim) (x : String) (paths : List Path) (required : Status) :
    Prop :=
  ∃ c, apiClaim cs x paths = some c ∧ required ≤ c.status

instance (cs : List Claim) (x : String) (paths : List Path) (s : Status) :
    Decidable (ApiSatisfied cs x paths s) :=
  match h : apiClaim cs x paths with
  | none => isFalse fun ⟨_, hc, _⟩ => by simp [h] at hc
  | some c =>
    if hs : s ≤ c.status then isTrue ⟨c, h, hs⟩
    else isFalse fun ⟨c', hc, hs'⟩ => by rw [h] at hc; cases hc; exact hs hs'

/-! ## Lookups -/

theorem mapM_some_mem {α β : Type} {f : α → Option β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys →
      ∀ x ∈ xs, ∃ y, f x = some y ∧ y ∈ ys
  | [], _, _, x, hx => by cases hx
  | a :: as, ys, h, x, hx => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def] at h
    cases hfa : f a with
    | none => simp [hfa] at h
    | some b =>
      cases hrest : as.mapM f with
      | none => simp [hfa, hrest] at h
      | some bs =>
        simp only [hfa, hrest, Option.bind_some, Option.some.injEq] at h
        subst h
        cases hx with
        | head => exact ⟨b, hfa, List.mem_cons_self ..⟩
        | tail _ hx =>
          obtain ⟨y, hy, hm⟩ := mapM_some_mem hrest x hx
          exact ⟨y, hy, List.mem_cons_of_mem _ hm⟩

theorem mapM_some_mem' {α β : Type} {f : α → Option β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys →
      ∀ y ∈ ys, ∃ x ∈ xs, f x = some y
  | [], ys, h, y, hy => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h; cases hy
  | a :: as, ys, h, y, hy => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def] at h
    cases hfa : f a with
    | none => simp [hfa] at h
    | some b =>
      cases hrest : as.mapM f with
      | none => simp [hfa, hrest] at h
      | some bs =>
        simp only [hfa, hrest, Option.bind_some, Option.some.injEq] at h
        subst h
        cases hy with
        | head => exact ⟨a, List.mem_cons_self .., hfa⟩
        | tail _ hy =>
          obtain ⟨x, hx, hfx⟩ := mapM_some_mem' hrest y hy
          exact ⟨x, List.mem_cons_of_mem _ hx, hfx⟩

theorem apiClaim_eq {cs : List Claim} {x : String} {paths : List Path} {c : Claim}
    (h : apiClaim cs x paths = some c) :
    ∃ ps, (paths.map (pathId x)).mapM (fun i => cs.find? (·.id == i)) = some ps ∧
      c.status = combineStatus ps := by
  unfold apiClaim deriveFrom at h
  cases hm : (paths.map (pathId x)).mapM (fun i => cs.find? (·.id == i)) with
  | none => simp [hm] at h
  | some ps =>
    simp only [hm, Option.map_some, Option.some.injEq] at h
    exact ⟨ps, rfl, by rw [← h]; rfl⟩

/-! ## Theorems -/

/-- The API claim is not stronger than the claim found for any path that can run. -/
theorem apiClaim_le_path {cs : List Claim} {x : String} {paths : List Path} {c : Claim}
    {p : Path} (h : apiClaim cs x paths = some c) (hp : p ∈ paths) :
    ∃ d, cs.find? (·.id == pathId x p) = some d ∧ c.status ≤ d.status := by
  obtain ⟨ps, hm, hs⟩ := apiClaim_eq h
  obtain ⟨d, hd, hdm⟩ := mapM_some_mem hm (pathId x p) (List.mem_map_of_mem hp)
  exact ⟨d, hd, hs ▸ combineStatus_le hdm⟩

/-- Adding paths never raises the API's status, as long as some path could run before. -/
theorem apiClaim_mono {cs : List Claim} {x : String} {paths paths' : List Path} {c c' : Claim}
    (hsub : paths ⊆ paths') (hne : paths ≠ []) (h : apiClaim cs x paths = some c)
    (h' : apiClaim cs x paths' = some c') : c'.status ≤ c.status := by
  obtain ⟨ps, hm, hs⟩ := apiClaim_eq h
  obtain ⟨ps', hm', hs'⟩ := apiClaim_eq h'
  rw [hs, hs']
  have hpsne : ps ≠ [] := by
    obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil paths hne
    obtain ⟨d, _, hd⟩ := mapM_some_mem hm (pathId x p) (List.mem_map_of_mem hp)
    exact List.ne_nil_of_mem hd
  apply le_combineStatus hpsne
  intro q hq
  obtain ⟨i, hi, hfi⟩ := mapM_some_mem' hm q hq
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hi
  obtain ⟨q', hq', hq'm⟩ := mapM_some_mem hm' (pathId x p) (List.mem_map_of_mem (hsub hp))
  rw [hfi] at hq'
  cases hq'
  exact combineStatus_le hq'm

/-- An API requirement is unmet when a path that can run has no claim. -/
theorem not_satisfied_of_missing_path {cs : List Claim} {x : String} {paths : List Path}
    {p : Path} {s : Status} (hp : p ∈ paths) (hmiss : ∀ d ∈ cs, d.id ≠ pathId x p) :
    ¬ ApiSatisfied cs x paths s := fun ⟨c, hc, _⟩ => by
  obtain ⟨d, hd, _⟩ := apiClaim_le_path hc hp
  have := List.find?_some hd
  exact hmiss d (List.mem_of_find?_eq_some hd) (by simpa using this)

/-- An API requirement is unmet when a path that can run has only claims below it. -/
theorem not_satisfied_of_path_below {cs : List Claim} {x : String} {paths : List Path}
    {p : Path} {s : Status} (hp : p ∈ paths)
    (hbelow : ∀ d ∈ cs, d.id = pathId x p → ¬ s ≤ d.status) :
    ¬ ApiSatisfied cs x paths s := fun ⟨c, hc, hs⟩ => by
  obtain ⟨d, hd, hle⟩ := apiClaim_le_path hc hp
  have := List.find?_some hd
  exact hbelow d (List.mem_of_find?_eq_some hd) (by simpa using this)
    (Evident.Verification.Assurance.Status.le_trans hs hle)

/-! ## Controls: a two-stage program (q, then reflectance) with a CPU fallback -/

private def claim (id : String) (status : Status) : Claim :=
  { id, status, evidence := "", scope := "", premises := [], assumptions := [] }

/-- The GPU path, tested on lavapipe; no claim for the CPU path. -/
def gpuOnly : List Claim := [claim (pathId "within_4ulp" .gpu) .tested]

/-- Negative control: with a CPU fallback that can run, the GPU-only claim does not meet the
API requirement. -/
theorem fallback_without_claim_unmet :
    ¬ ApiSatisfied gpuOnly "within_4ulp" [.gpu, .cpu] .tested := by
  decide

theorem gpu_pinned_met : ApiSatisfied gpuOnly "within_4ulp" [.gpu] .tested := by
  decide

/-- Edge case: with no path that can run, the API claim is `unknown`; adding a path raises
it. -/
theorem apiClaim_raise_from_none :
    (apiClaim gpuOnly "within_4ulp" []).map (·.status) = some .unknown ∧
      (apiClaim gpuOnly "within_4ulp" [.gpu]).map (·.status) = some .tested := by
  decide

-- A CPU claim proven and a GPU claim tested: the API is `tested`, not `proven`.
#guard decide (ApiSatisfied (claim (pathId "within_4ulp" .cpu) .proven :: gpuOnly)
                 "within_4ulp" [.gpu, .cpu] .tested)
#guard !decide (ApiSatisfied (claim (pathId "within_4ulp" .cpu) .proven :: gpuOnly)
                  "within_4ulp" [.gpu, .cpu] .proven)
-- A CPU claim `assumed` (Rust under round-to-nearest-even) and a GPU claim `tested`: their meet
-- is `unknown`, so the API meets neither `tested` nor `assumed`.
#guard (apiClaim (claim (pathId "within_4ulp" .cpu) .assumed :: gpuOnly) "within_4ulp"
          [.gpu, .cpu]).map (·.status) = some .unknown
-- A hybrid path (resuming from GPU state on the CPU) needs its own claim.
#guard !decide (ApiSatisfied (claim (pathId "within_4ulp" .cpu) .proven :: gpuOnly)
                  "within_4ulp" [.gpu, .cpu, .hybrid] .tested)

-- The hazard the meet removes: the CPU path's claim (`unknown`) and the GPU path's test
-- (`tested`) recorded as two independent supports of one conclusion (`addSupports`). Either
-- support meets a requirement, so the GPU test alone meets `tested` although the CPU path,
-- which can run, has no evidence. The meet over paths does not meet it.
#guard ({ conclusion := "within_4ulp", required := .tested, allowed := [] } :
          SupportRequirement).holds
         [(Conclusion.ofClaim (claim "within_4ulp" .unknown)).addSupports
            [(claim "within_4ulp" .tested).support]]
#guard !decide (ApiSatisfied (claim (pathId "within_4ulp" .cpu) .unknown :: gpuOnly)
                  "within_4ulp" [.gpu, .cpu] .tested)
-- Control: with the CPU support alone, the requirement is unmet.
#guard !({ conclusion := "within_4ulp", required := .tested, allowed := [] } :
           SupportRequirement).holds
          [Conclusion.ofClaim (claim "within_4ulp" .unknown)]

end ClaimLevels.Paths
