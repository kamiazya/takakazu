import sys
src, ins, bul, out = sys.argv[1:5]
L = open(src, encoding='utf-8').read().split('\n')
old = ["* new: `Candidate.profile_of_own_nil`, `Candidate.facts_of_own_nil` and",
       "  `Candidate.excluded_of_no_own_claim_about`."]
assert L[411:413] == old, L[411:413]
# end of excluded_of_no_own_claim_about: line 1771 (index 1770), then blank at 1772
assert L[1770] == "      (Assurance.check_met_iff.1 hmet _ (List.mem_append_left _ hr))" and L[1771] == ""
assert L[1764].startswith("theorem Candidate.excluded_of_no_own_claim_about")
insl = open(ins, encoding='utf-8').read().split('\n')[:-1]   # ends with blank line
bl = open(bul, encoding='utf-8').read().split('\n')[:-1]
N = L[:411] + bl + L[413:1772] + insl + L[1772:]
open(out, 'w', encoding='utf-8').write('\n'.join(N))
