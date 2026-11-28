# concrete

Lean statements that a number or a tree was evaluated in a build, enforced by the Lean kernel
plus one check on a theorem's type. No dependencies beyond core Lean.

## Statements

```lean
ConcreteTree (t : Tree) (D : Nat) : Prop   -- t has digest D
ConcreteNat  (n D : Nat)          : Prop   -- n, as a leaf of its bytes, has digest D
```

A `Tree` is a leaf holding a byte string or a node holding a list of trees. Its digest is a
SHA3-256 Merkle hash:

- a leaf holding `bs` hashes `0x00 ‖ bs`;
- a node hashes `0x01 ‖ d₁ ‖ … ‖ dₖ`, the 32-byte digests of its children.

A digest is a number whose 32 little-endian bytes are the SHA3-256 output; `toHex` prints it in
the usual SHA3 notation and `ofHex?` reads it back.

## Claims

A claim is a theorem whose type is `claim D`, where `claim : Nat → Prop` is a constant fixed by
the verifier and `D` is a numeral:

```lean
def FactorClaim : Nat → Prop := ClaimNat HasFactor   -- ∃ n, HasFactor n ∧ ConcreteNat n D
theorem factor : FactorClaim 2588…7409 := ⟨1000003, by unfold HasFactor; decide, by decide +kernel⟩
#check_claim factor : FactorClaim
```

`Concrete.Check.check` accepts it when the type is exactly `FactorClaim` applied to a numeral
below `2 ^ 256` and the proof uses only `propext`, `Classical.choice` and `Quot.sound`.

## What an accepted claim shows

Every distinct hash input of the witness was evaluated in some build, so someone knew the
witness, provided:

- **The property does not refer to hashing.** Use `ClaimNat P` or `ClaimTree P` with `P` free of
  digests. A claim such as "the least number with digest `D`" is provable from any number with
  digest `D`, while its witness is unknown.
- **The verifier fixes the whole claim,** including how values become trees. An encoding that
  cannot be inverted efficiently would let someone commit to an encoded value without knowing it.
- **SHA3-256 is collision resistant, and no feasible proof uses the structure of Keccak-f** to
  show `ConcreteTree t D` for a tree whose hash inputs were not evaluated.

It does not show:

- **Who evaluated it.** An accepted theorem can be reused: a new claim about the same witness
  can be proved from it without hashing anything.
- **That the expanded tree was built.** Identical subtrees are hashed once, so a tree with
  `2 ^ 40` leaves can have a digest computed from 41 hashes.

Why a numeral: no proposition can force knowledge of a value, since if `a` and `b` satisfy it so
does `if hardBit then a else b`, without evaluating `hardBit`. With a numeral digest in the
statement, covering both would need `a` and `b` to have the same digest, a SHA3-256 collision
(`ConcreteTree.binding`).

`ConcreteTest.Limits` checks each of these cases.

## Checking untrusted claims

`#check_claim` runs in the claimant's Lean process, so it is only meaningful when the imports are
trusted. For an untrusted submission, replay it through the kernel with standard tooling
(`leanchecker --fresh`, or a comparator), then run `check` on the replayed theorem with the
claim constant taken from the verifier's own environment. The digest is read from the type; the
axioms are collected from the proofs, and must be collected where the submission's declarations
were replayed, not from summaries stored in its files.

## Composing

`Concrete t` is a class carrying a digest of `t` and its proof. Declare an instance for each
part with a proved digest; a tree built from parts then has an instance whose digest is
computed from theirs, without hashing the parts again:

```lean
theorem part_concrete : ConcreteTree part 9438…9799 := by decide +kernel   -- digests shortened
instance : Concrete part := ⟨_, part_concrete⟩
abbrev whole : Tree := .node [part, .leaf [5], part]
theorem whole_concrete : ConcreteTree whole 9658…5696 := ConcreteTree.of_instance whole (by decide +kernel)
```

With the children's proofs at hand, `ConcreteTree.node (.cons ha (.cons hb .nil)) (by decide +kernel)`
does the same.

## Cost

Kernel time with Lean 4.32.2: about 7 ms per small leaf (one SHA3 permutation), and about
1.5 ms per child in a node (32 bytes of a 136-byte block). An application chooses how much goes
in one leaf.

## Layout

- `Concrete/Sha3.lean`: SHA3-256 on numbers, for the kernel.
- `Concrete/Bytes.lean`: numbers as little-endian byte strings.
- `Concrete/Tree.lean`: trees, digests, `Tree.digest_located` (binding), `nodeDigest`.
- `Concrete/Basic.lean`: `ConcreteTree`, `ConcreteNat`, `ClaimNat`, `ClaimTree`, the `Concrete`
  class.
- `Concrete/Hex.lean`: digests in SHA3 hexadecimal notation.
- `Concrete/Check.lean`: the numeral check.
- `ConcreteTest/`: known answers, claims and composition (`Basic`), fixed digests (`Vectors`),
  and the limits above (`Limits`).

Build: `lake build Concrete ConcreteTest`.

The SHA3 implementation is checked against known answers, not proved equal to a specification.
