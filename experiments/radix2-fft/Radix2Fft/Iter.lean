/-!
# The iterative network with the bit-reversal permutation

The form of the radix-2 transform that implementations use: the inputs are read in the order of
their bit-reversed indices, then `s` stages of butterflies update an array in place. Stage `st`
joins the transforms of the blocks of `2^st` terms into transforms of `2^(st+1)` terms, with the
root `w^(2^(s - st - 1))` of order `2^(st+1)`.

Nothing here is proven: that `fftIter` equals `Radix2Fft.fft` (and so `NttConvolution.ntt`)
is tested on the vectors of the generator only. `fftIterNoBitrev` is the same network on the
inputs in their natural order, a negative control.

This module depends on Lean core only.
-/

namespace Radix2Fft

/-- The index `j` with its `s` lowest bits reversed. -/
def bitrev (s j : Nat) : Nat := (List.range s).foldl (fun acc b => 2 * acc + j / 2 ^ b % 2) 0

/-- Stage `st` of the network of length `2^s`: every pair `(p, p + 2^st)` of a block of
`2^(st+1)` terms is replaced by `(u + v, u - v)` modulo `m`, with `v` the second term times the
twiddle `wl^j`. -/
def stage (m w s st : Nat) (a : Array Nat) : Array Nat :=
  let half := 2 ^ st
  let len := 2 * half
  let wl := w ^ 2 ^ (s - st - 1) % m
  (List.range (2 ^ s / len)).foldl (fun a blk =>
    (List.range half).foldl (fun a j =>
      let p := blk * len + j
      let u := a[p]!
      let v := wl ^ j % m * a[p + half]! % m
      (a.set! p ((u + v) % m)).set! (p + half) ((u + (m - v)) % m)) a) a

/-- The `s` stages, in order. -/
def stages (m w s : Nat) (a : Array Nat) : Array Nat :=
  (List.range s).foldl (fun a st => stage m w s st a) a

/-- The iterative transform of the first `2^s` terms of `xs` (missing terms are `0`). -/
def fftIter (m w s : Nat) (xs : List Nat) : List Nat :=
  (stages m w s ((List.range (2 ^ s)).map fun j => xs.getD (bitrev s j) 0 % m).toArray).toList

/-- Negative control: the same network without the bit-reversal permutation. -/
def fftIterNoBitrev (m w s : Nat) (xs : List Nat) : List Nat :=
  (stages m w s ((List.range (2 ^ s)).map fun j => xs.getD j 0 % m).toArray).toList

end Radix2Fft
