# The test specification of experiments/splitmix64, on the lines of `lake exe generate vectors`
# ("s_hi s_lo x_hi x_lo z_hi z_lo", decimal u32 words: the halves of a state, of the next state
# and of the output). The expected words are the Lean model's, checked independently by
# experiments/splitmix64/check_vectors.py. Integer words: exact bits.
model splitmix64
fields 6
inputs 0 1
op next_state exact-bits 2 3
op output exact-bits 4 5
