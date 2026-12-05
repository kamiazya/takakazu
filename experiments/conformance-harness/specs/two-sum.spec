# The test specification of experiments/two-sum, on the lines of `lake exe generate vectors`
# ("a b s fast two p fma dekker", decimal binary32 bit patterns). The expected words are the
# Lean model's, checked independently by experiments/two-sum/check_vectors.py. The model's NaN
# is the one quiet NaN 0x7FC00000 and a target's NaN is any NaN (scripts/f32_results.rs), so
# every result is compared up to NaN.
model two-sum
fields 8
inputs 0 1
op sum nan-equal 2
op fast_two_sum_err nan-equal 3
op two_sum_err nan-equal 4
op product nan-equal 5
op fma_err nan-equal 6
op dekker_two_prod_err nan-equal 7
