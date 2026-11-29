<p align="center">
  <img src="assets/logo.svg" alt="Concrete" width="300">
</p>

## The Problem

A Lean theorem `∃ w, Solves w` says a solution exists. 
But it does not say that it can be efficiently produced.
Lean proofs can use classical reasoning, or the fact that a function computing a term is definitionally equivalent to the literal computed:
for instance, a proof can provide a function which runs in exponential time to produce a solution.
Concrete solves that: it guarantees that the solution `p` is actually produced at `lake build` time.

## The Fix

The fix is motivated by heuristic instantiations of the "Random Oracle Model",
in brief, we ask the prover to additional prove that the literal (a natural number), 
when hashed using SHA3 produces a numerically large digest.
This is easy to prove for concrete values, because you can simply evaluate SHA3,
but hard to do without evaluating SHA3 because it requires proving a "non-trivial" property about SHA3,
this gives us the following "win-win":

Either:

1. The proof shows a non-trivial property about SHA3, a hash function regularly used to heuristically instantiate a random oracle, thus calling into question the security of SHA3 and it's suitability in this setting.
2. The proof evaluates SHA3 on a solution `w`, which forces the bits of the solution to be explicitly written out so that SHA3 can be computed. A feasible random oracle model where the proof system has query access to the oracle, this allows us to efficiently extract the solution.
