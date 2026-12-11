import Concrete.Tree

/-!
# Concrete trees

`ConcreteTree t D`: the tree `t` has digest `D`, and `D` is `Typical`.

A verifier states a claim as `∃ t, Q t ∧ ConcreteTree t D`. Without the gate, it can be proved
for `D` defined as the digest of `f x` by reasoning about `f`, without evaluating `f x`. With it,
the proof must also show `Typical D`. The working assumption is that no feasible proof does so without evaluating
SHA3 on the messages of a tree satisfying `Q`, for a `Q` that does not refer to the gate.
`Concrete.Check` also requires `D` to be a numeral and the tree to be written out, so that the
verifier gets the tree back.
-/

namespace Concrete

/-- The gate on a claimed digest. For a digest, below `2 ^ 256`, it says that the first 16 bytes
are not all zero.

A gate works through the set `R` of digests it rejects, and only through its size:

* `R` is too small to hit: taking SHA3's output as uniform, a tree fails with probability
  `|R| / 2 ^ 256 = 2 ^ -128`, so an honest prover needs no retry.
* `R` is too large to enumerate: a failing digest is still one of `2 ^ 128` values, so a proof
  cannot case on it and hash a known message instead. That is how `D ≠ 0`, with `|R| = 1`,
  collapses to plain existence.

Any `R` of about this size would do; this one is the cheapest to state and decide. The gate must
not mention the hash, and the claimed property `Q` must not mention the gate. -/
def Typical (D : Nat) : Prop := 2 ^ 128 ≤ D

instance : DecidablePred Typical := fun D => inferInstanceAs (Decidable (2 ^ 128 ≤ D))

/-- The tree `t` has digest `D`, and `D` is `Typical`. -/
def ConcreteTree (t : Tree) (D : Nat) : Prop := t.digest? = some D ∧ Typical D

instance (t : Tree) (D : Nat) : Decidable (ConcreteTree t D) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Two concrete trees with the same digest are equal, or SHA3-256 has a collision between two
of the messages hashed for them. -/
theorem ConcreteTree.binding {t t' : Tree} {D : Nat} (h : ConcreteTree t D)
    (h' : ConcreteTree t' D) : t = t' ∨ CollidesIn t.inputs t'.inputs :=
  Tree.digest?_located t t' h.1 h'.1

end Concrete
