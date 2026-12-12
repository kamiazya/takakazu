import CardinalityBounds.Controls
import Evidentc

/-!
Generator. `manifest` prints the claims of PREREGISTRATION.md section 10. The theorems are
named in the claims as text, and Axioms.lean prints their axioms.

Usage: `lake exe generate manifest`.
-/

open Evidentc

def claims : List Claim := [
  ⟨"witness_sound", .proven, "CardinalityBounds.witness_sound, CardinalityBounds.lower_bound",
    "for every n, membership predicate P, conflict relation R and list S over Fin n: if checkWitness P R S is true, S is feasible (no repeated element, every element a member, no two elements in conflict), so a feasible selection of S.length elements exists"⟩,
  ⟨"upper_by_count", .proven, "CardinalityBounds.length_le_of_nodup_subset, CardinalityBounds.upper_by_count",
    "for every n, P, R and feasible S over Fin n: S has at most as many elements as Fin n has members"⟩,
  ⟨"upper_by_cover", .proven, "CardinalityBounds.upper_by_cover",
    "for every n, P, R, k, feasible S over Fin n and block cover block : Fin n → Fin k that passes checkCover (any two distinct members in one block conflict): S has at most k elements; R need not be symmetric"⟩,
  ⟨"universe_bounds", .proven, "CardinalityBounds.boundsA, CardinalityBounds.boundsB, CardinalityBounds.symmA, CardinalityBounds.symmB, CardinalityBounds.memberCountA, CardinalityBounds.memberCountB (decide +kernel)",
    "universe A (Fin 16, the values 0 and 15 reserved, conflict at Hamming distance 1): 14 members, a feasible selection of 8 elements and none of more; universe B (Fin 32, conflict at Hamming distance at most 2): 32 members, a feasible selection of 4 elements and none of more than 8; both conflict relations are symmetric. Bounds on these two universes only"⟩,
  ⟨"certificate_controls", .proven, "CardinalityBounds.c1_repeated, CardinalityBounds.c2_reserved, CardinalityBounds.c3_conflict, CardinalityBounds.c4_cover, CardinalityBounds.c5_bound (decide +kernel)",
    "in universe A, the witnesses [1, 1], [0, 7] and [1, 3] and the cover by blocks of four are rejected, and the bound of 7 is refuted"⟩,
  ⟨"exhaustive_values", .tested, "check.sh: exhaustive.py, written from PREREGISTRATION.md section 4 independently of the Lean code, run by python3 on x86_64 Linux",
    "an exhaustive search over every set of members gives 14 members and a largest feasible size of 8 in universe A, and 32 members and a largest feasible size of 4 in universe B; its own checker accepts the witnesses and covers of section 5"⟩,
  ⟨"exhaustive_controls", .tested, "check.sh: exhaustive.py --controls, run by python3 on x86_64 Linux",
    "the checker of exhaustive.py rejects the 3 bad witnesses and the bad cover of C1–C4, and the search fails when told to expect 7 in universe A"⟩
]

def places : String → Option (Report.Target × Report.Layer)
  | _ => some (.shared, .model)

#guard Report.allPlaced places claims

def manifest : Except String String := do
  return Json.objectLines 0 [
    ("model", Json.str "certified lower and upper bounds on the largest feasible selection of a finite universe Fin n with a decidable membership predicate and an implicit conflict relation, where feasible means no repeated element, every element a member and no two elements in conflict (pairwise constraints only)"),
    ("claims", (← Report.placedClaimsJson 1 places claims))]

def main (args : List String) : IO UInt32 := do
  match args with
  | ["manifest"] => IO.println (← IO.ofExcept manifest); pure 0
  | _ => IO.eprintln "usage: generate manifest"; pure 2
