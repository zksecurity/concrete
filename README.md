# concrete

Lean statements that a number or a tree was computed while the proof was checked, enforced by
the Lean kernel plus one check on a theorem's type. No dependencies beyond core Lean.

## Statements

```lean
ConcreteTree (t : Tree) (D : Nat) : Prop   -- t has digest D
ConcreteNat  (n D : Nat)          : Prop   -- n, as a leaf of its bytes, has digest D
```

A `Tree` is a leaf holding a byte string or a node holding a list of trees. Its digest is a
SHA3-256 Merkle hash:

- a leaf holding `bs` hashes `0x00 ‖ bs`;
- a node hashes `0x01 ‖ d₁ ‖ … ‖ dₖ`, the 32-byte little-endian digests of its children.

A claim is a theorem whose type is `claim D`, where `claim : Nat → Prop` is fixed by the
verifier and `D` is a numeral, for example

```lean
def FactorClaim (D : Nat) : Prop := ∃ m, HasFactor m ∧ ConcreteNat m D
theorem factor : FactorClaim 0x3938…e7e1 := ⟨1000003, by decide, by decide +kernel⟩
```

`Concrete.Check.check` (or `#check_claim factor : FactorClaim`) accepts it when the type is
exactly `FactorClaim` applied to a numeral below `2 ^ 256` and only the standard axioms are
used. It reads the type, not the proof. Run it in a trusted tool after replaying the
declarations through the kernel: importing an untrusted module can run code.

## Why a numeral

No proposition can force knowledge of a value: if `a` and `b` both satisfy it, so does
`if hardBit then a else b`, without anyone evaluating `hardBit`. A numeral digest in the
statement closes this: covering both candidates would need `a` and `b` to have the same digest,
a SHA3-256 collision (`ConcreteTree.binding`). The verifier must fix all of `claim`, including
how values become trees, since an encoding that cannot be inverted efficiently would let
someone commit to an encoded value without knowing it.

Assumed: SHA3-256 is collision resistant, and no feasible proof uses the structure of
Keccak-f to show `ConcreteTree t D` for a tree whose hash inputs were not evaluated.

## Composing

`Concrete t` is a class carrying a digest of `t` and its proof. Declare an instance for each
part with a proved digest; a tree built from parts then has an instance whose digest is
computed from theirs, without hashing the parts again:

```lean
theorem part_concrete : ConcreteTree part 0x… := by decide +kernel
instance : Concrete part := ⟨_, part_concrete⟩
abbrev whole : Tree := .node [part, .leaf [5], part]
theorem whole_concrete : ConcreteTree whole 0x… := ConcreteTree.of_instance whole (by decide +kernel)
```

`ConcreteTree.node` does the same with the children's digests given explicitly.

## Cost

Kernel time with Lean 4.32.2: about 7 ms per small leaf (one SHA3 permutation), and about
1.5 ms per child in a node (32 bytes of a 136-byte block). An application chooses how much
goes in one leaf.

## Layout

- `Concrete/Sha3.lean`: SHA3-256 on numbers, for the kernel.
- `Concrete/Bytes.lean`: numbers as little-endian byte strings.
- `Concrete/Tree.lean`: trees, digests, `Tree.digest_located` (binding), `nodeDigest`.
- `Concrete/Basic.lean`: `ConcreteTree`, `ConcreteNat`, the `Concrete` class.
- `Concrete/Check.lean`: the numeral check.
- `ConcreteTest/`: SHA3 vectors, claims, composition, rejected claims.

Build: `lake build Concrete ConcreteTest`.
