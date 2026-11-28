# concrete

Lean statements that a number or a tree was evaluated in a build, enforced by the Lean kernel
plus one check on a theorem's type, which also reads back the witness. Tracks Mathlib `master`; SHA3-256 is proved against wychelean's FIPS 202 specification.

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
theorem factor : FactorClaim 2588…7409 := ⟨1000003, by unfold HasFactor; decide, by decide +kernel⟩  -- witness 1000003
#check_claim factor : FactorClaim
```

`Concrete.Check.check` accepts it when the type is exactly `FactorClaim` applied to a numeral
below `2 ^ 256`, the proof uses only `propext`, `Classical.choice` and `Quot.sound`, and, as
the claim is existential, the proof is `Exists.intro` with the witness written out. It returns
the witness.

## Witnesses

A tree witness is a term built only from `Tree.leaf`, `Tree.node`, list constructors and bytes
`BitVec.ofNat 8 n`; a number witness is a numeral. Identical subtrees can be one object, so a
tree with `2 ^ 128` leaves can be a term of a few hundred objects. The check reads it back as a
`Dag`, one node per distinct subtree, in time linear in the number of objects.

```lean
def doubleShared : Nat → Tree
  | 0 => .leaf [7]
  | n + 1 => let t := doubleShared n; .node [t, .leaf [n.toUInt8.toBitVec], t]

theorem big : AnyTree 3876…8711 := ⟨witness% doubleShared 128, trivial, by concrete_tree⟩
-- accepted: … witness of 256 distinct nodes, 680564733841876926926749214863536422911 leaves
```

`witness% t` evaluates `t` with compiled code and builds the term, one object per distinct
subtree. `concrete_tree` proves its digest with one hash per distinct subtree. Kernel time for
the example: about 0.5 s; `leanchecker` and `nanoda` replay it in about a second.

## What an accepted claim shows

For an existential claim, the witness itself: it is in the proof, and the check returns it. `D`
is its digest, so two accepted claims with the same `D` have the same witness unless SHA3-256 has
a collision (`ConcreteTree.binding`). A claim that names its tree, such as
`ConcreteTree (doubleTree 40) D`, has no hidden witness: the tree is in the claim.

It does not show:

- **Who computed the witness.** It is public; anyone can restate it in a new claim.
- **Values inside `Q`.** Only the committed value is extracted. A `Q` that asserts other trees
  exist does not make them extractable.

The check unfolds the claim, at any transparency, and accepts only `∃ t : Tree, Q t ∧
ConcreteTree t D`, `∃ n : Nat, Q n ∧ ConcreteNat n D` (`ClaimTree`, `ClaimNat`), or a claim
that states its value. The witness is then the committed value itself. A program is claimed
through its tree, with `Q` decoding it (`ConcreteTest.Shapes`); a claim `∃ p, Q p ∧
ConcreteTree (enc p) D` is refused, as `p` need not determine the tree efficiently, or at
all. Equal subtrees are merged by content, not digest, and a list cell reached twice is
refused, so the `Dag` is at most as large as the witness term. The check recomputes the digest
of what it read and compares it with `D`.

Why a numeral: no proposition can force knowledge of a value, since if `a` and `b` satisfy it so
does `if hardBit then a else b`. The written witness rules this out for the witness, and the
numeral rules it out for `D`.

`ConcreteTest.Limits`, `ConcreteTest.Witness` and `ConcreteTest.Shapes` check these cases.

## Checking untrusted claims

`#check_claim` runs in the claimant's Lean process, so it is only meaningful when the imports are
trusted. For an untrusted submission, replay it through the kernel with standard tooling
(`leanchecker --fresh`, or a comparator), then run `check` on the replayed theorem with the
claim constant taken from the verifier's own environment. The digest is read from the type
and the witness from the replayed proof; the axioms are collected from the proofs, and must be
collected where the submission's declarations were replayed, not from summaries stored in its
files.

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

Kernel time with Lean 4.37.0-rc1: about 7 ms per small leaf (one SHA3 permutation), and about
1.5 ms per child in a node (32 bytes of a 136-byte block). An application chooses how much goes
in one leaf.

The hash input of a node or leaf is packed into one number and cut into blocks by shifting, so
hashing it takes time quadratic in its length: 39 ms to pack 1,024 child digests, 1.1 s for
4,096. Keep leaves short and nodes narrow; deep trees cost nothing extra. Extraction is linear in
the number of distinct nodes for bounded arity and leaf length. The leaf count printed by
`#check_claim` is exact and can be a large number; `check` does not compute it.

## Layout

- `Concrete/Sha3.lean`: SHA3-256 on numbers, for the kernel.
- `Concrete/Bytes.lean`: numbers as little-endian byte strings.
- `Concrete/Tree.lean`: trees, digests, `Tree.digest_located` (binding), `nodeDigest`.
- `Concrete/Basic.lean`: `ConcreteTree`, `ConcreteNat`, `ClaimNat`, `ClaimTree`, the `Concrete`
  class.
- `Concrete/Hex.lean`: digests in SHA3 hexadecimal notation.
- `Concrete/Spec.lean`, `Concrete/Sha3Spec/`: `sha3_eq_spec`, the packed SHA3 against FIPS 202.
- `Concrete/Witness.lean`: witness terms, `Dag`, `witness%`, `concrete_tree`.
- `Concrete/Check.lean`: the check and extraction.
- `ConcreteTest/`: known answers, claims and composition (`Basic`), fixed digests (`Vectors`),
  the limits above (`Limits`), witnesses (`Witness`), and refused claim shapes (`Shapes`).

Build: `lake build Concrete ConcreteTest`.

`sha3`, which the kernel evaluates, is proved equal to SHA3-256 as specified in FIPS 202
(wychelean): `Concrete.sha3_eq_spec`, with the standard axioms only. Proofs keep using
`decide +kernel` on the packed implementation.
