import ConvCostModel.Cost

/-!
# Negative controls, decided by the kernel

Each control is one request (and, for the mutant selector, one input). It shows that a
condition or a term is used, not how often it matters.

* `length_not_power_of_two`: length 12 modulo 65521, with admissible parameters: the quadratic
  route applies, the radix-2 route does not.
* `root_not_admissible`: `7669` has order 8 modulo 65521, so `7669^16 = 1` but it is not a
  principal 16-th root: no transform candidate applies and the selector returns `direct`.
* `padding_insufficient`: a linear request with lengths 5 and 5 and transforms of length 8
  (`5 + 5 > 9`): no transform candidate applies; with 5 and 4 they do.
* `generated_modulus_bound`: length 8 modulo `998244353`, admissible: `conv8` does not apply
  (`m > 2^16`), the transforms do.
* `mutant_selector`: without the filter, the selector picks the radix-2 route with the root
  `7669` for the length 16 (it is the cheapest by `costMul`), and its result differs from the
  reference: `0` where the reference is `1`.
* `mutant_cost_plans`, `mutant_cost_select`: the cost model without the transforms of the
  filters changes the ranking of the plans (the pre-registered case) and the selection.
-/

namespace ConvCostModel

/-- A sequence that is 1 at `i` and 0 elsewhere. -/
def delta (i : Nat) : Nat → Nat := fun j => if j = i then 1 else 0

def p12 : Params := ⟨12, 53059, 11835, 60061⟩

theorem length_not_power_of_two :
    let r : Req := ⟨65521, .cyclic 12, [12], 1, [p12]⟩
    applicableB r (.nttStaged p12) = true ∧ applicableB r (.radix2Staged p12) = false ∧
      applicableB r (.conv8 p12) = false := by
  decide +kernel

/-- `7669`, of order 8 modulo 65521, as a root of length 16 (`7669^15 = 57490`,
`16 * 61426 = 1` modulo 65521). -/
def pBad : Params := ⟨16, 7669, 57490, 61426⟩

theorem root_not_admissible :
    let r : Req := ⟨65521, .cyclic 16, [16, 16], 16, [pBad]⟩
    (cands r).all (fun c => !applicableB r c) = true ∧ select r costOps = .direct ∧
      select r costMul = .direct := by
  decide +kernel

/-- The parameters of length 8 modulo 65521 (ntt-convolution's instance). -/
def p8 : Params := ⟨8, 7669, 57490, 57331⟩

theorem padding_insufficient :
    let short : Req := ⟨65521, .linear 5, [5], 1, [p8]⟩
    let enough : Req := ⟨65521, .linear 5, [4], 1, [p8]⟩
    (cands short).all (fun c => !applicableB short c) = true ∧
      applicableB enough (.nttStaged p8) = true ∧ applicableB enough (.radix2Staged p8) = true ∧
      applicableB enough (.conv8 p8) = false := by
  decide +kernel

/-- Admissible parameters of length 8 modulo 998244353. -/
def pBig : Params := ⟨8, 372528824, 509520358, 873463809⟩

theorem generated_modulus_bound :
    let r : Req := ⟨998244353, .cyclic 8, [8], 1, [pBig]⟩
    applicableB r (.conv8 pBig) = false ∧ applicableB r (.radix2Staged pBig) = true ∧
      applicableB r (.nttStaged pBig) = true := by
  decide +kernel

theorem mutant_selector :
    let r : Req := ⟨65521, .cyclic 16, [16], 1, [pBad]⟩
    selectNoFilter r costMul = .radix2Staged pBad ∧ select r costMul = .direct ∧
      run r (.radix2Staged pBad) (fun _ => delta 1) (delta 1) 2 = 0 ∧
      ref r (fun _ => delta 1) (delta 1) 2 = 1 := by
  decide +kernel

/-- The parameters of length 8 modulo 998244353 as a plan list: every plan of the model. -/
def allPlans (p : Params) : List Plan :=
  [.directCombined, .nttStaged p, .nttFused p, .radix2Staged p, .radix2Fused p, .conv8 p]

theorem mutant_cost_plans :
    let r : Req := ⟨998244353, .cyclic 8, [8, 8], 2, [pBig]⟩
    argminFirst (planCost wOps true r) .direct (allPlans pBig) = .directCombined ∧
      argminFirst (planCost wOps false r) .direct (allPlans pBig) = .radix2Fused pBig ∧
      (allPlans pBig).map (planCost wOps true r) = [576, 1984, 1200, 1208, 728, 2368] ∧
      planCost wOps true r .direct = 768 ∧
      planCost wOps false r (.radix2Fused pBig) = 512 := by
  decide +kernel

/-- The parameters of length 16 modulo 65521 (root `11938`). -/
def p16 : Params := ⟨16, 11938, 48666, 61426⟩

theorem mutant_cost_select :
    let r : Req := ⟨65521, .cyclic 16, [16], 1, [p16]⟩
    select r costOps = .direct ∧ select r costOpsNoSpectra = .radix2Staged p16 ∧
      costOps r .direct = 768 ∧ costOps r (.radix2Staged p16) = 928 ∧
      costOpsNoSpectra r (.radix2Staged p16) = 640 := by
  decide +kernel

end ConvCostModel
