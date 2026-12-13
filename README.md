<p align="center">
  <img src="assets/logo.svg" alt="Concrete" width="300">
</p>

## The Problem

A Lean theorem `∃ w, Solves w` says a solution exists.
But it does not say that it can be efficiently produced.
Lean proofs can use classical reasoning, or the fact that a function computing a term is definitionally equivalent to the literal computed:
for instance, a proof can provide a function which runs in exponential time to produce a solution.
Concrete solves that: a proof of a Concrete claim must evaluate SHA3 on a solution `w`, so `w`
must actually be produced, under the assumption below.

## The Fix

The fix is motivated by heuristic instantiations of the "Random Oracle Model",
in brief, we ask the prover to additionally prove that the solution,
when hashed using SHA3 produces a numerically large digest.
This is easy to prove for concrete values, because you can simply evaluate SHA3,
but hard to do without evaluating SHA3 because it requires proving a "non-trivial" property about SHA3,
this gives us the following "win-win":

Either:

1. The proof shows a non-trivial property about SHA3, a hash function regularly used to heuristically instantiate a random oracle, thus calling into question the security of SHA3 and its suitability in this setting.
2. The proof evaluates SHA3 on a solution `w`, which forces the bits of the solution to be explicitly written out so that SHA3 can be computed. In a random oracle model where the proof system has query access to the oracle, this allows us to efficiently extract the solution.

## In Lean

A tree of bytes has a Merkle SHA3-256 digest, and a claim states it together with the gate:

```lean
def ConcreteTree (t : Tree) (D : Nat) : Prop := t.digest? = some D ∧ Typical D
def Typical (D : Nat) : Prop := 2 ^ 128 ≤ D
```

A verifier fixes the property `Q` and states the claim; a prover writes the tree out and proves
its digest:

```lean
def ProgramClaim (D : Nat) : Prop := ∃ t, IsGoodProgram t ∧ ConcreteTree t D

theorem solved : ProgramClaim 0x6bff…2dc2 := ⟨witness% myProgram, proof, by concrete_tree⟩

#check_claim solved : ProgramClaim
```

`#check_claim` also checks that the digest is a numeral, that the proof uses only the standard
axioms, and that the tree is written out in the proof; it hands the tree back to the verifier.
Parts of a tree can be named with `concrete_witness`, which proves their digest once for reuse.

A claim may instead state the tree itself, `Q ∧ ConcreteTree t D`:

```lean
def MyProgramClaim (D : Nat) : Prop := IsGood myProgram ∧ ConcreteTree myProgram.encode D

theorem stated : MyProgramClaim 0x6bff…2dc2 := ⟨good, by concrete_tree⟩

#check_claim stated : MyProgramClaim
```

`#check_claim` makes the same digest, claim and axiom checks, then takes the shape from the
verifier's claim. The proof need not write `t` out, and SHA3 need not have been evaluated on `t`
itself: a term like `Classical.choose` can name another tree with digest `D`. A claim that names
a definition such as `myProgram` pins the tree; to get the tree back, use the existential shape.
Why `2 ^ 128 ≤ D` works, and what any such gate needs, is documented at `Typical`.

The assumption is that no feasible proof establishes `Typical` for a digest it did not evaluate,
by the inside of Keccak or otherwise. A proof may reuse digests evaluated in an earlier build, so
the evaluation happened when some build checked them, not necessarily the current one. Run
`#check_claim` in an environment you control on a kernel-replayed submission: in the claimant's
own file it is no evidence.

## Caliper programs

[Caliper](https://github.com/zksecurity/caliper) states what a program does; Concrete commits to
which program it is. The `ConcreteCaliper` library (`lake build ConcreteCaliper`; the checker
library `Concrete` does not import it) writes a Caliper program `c : Stmt ι w` as a tree
`c.tree` (oracles through `Encodable`, injective), reads trees and DAGs back, and names programs
with `concrete_program p`, which proves `p.witness_eq : p.tree = p.witness`. Both claim shapes
apply:

```lean
-- Stated: `prog` meets the verifier's `sumSpec`, and its tree has digest `D`.
def SumClaim (D : ℕ) : Prop := sumSpec.Holds prog ∧ ConcreteTree prog.tree D

theorem sumClaim : SumClaim 0xdcdc…c1ee := ⟨holds, by rw [prog.witness_eq]; concrete_tree⟩

#check_claim sumClaim : SumClaim

-- Existential: some program with property `R` has digest `D`; the tree is read back.
def AnyProgram : ℕ → Prop := ConcreteProgram (ι := Empty) (w := 64) fun _ => True
```

See [docs/caliper.md](docs/caliper.md) for the encoding, named programs and the worked examples
in `ConcreteCaliperTest`.
