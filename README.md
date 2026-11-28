<p align="center">
  <img src="assets/logo.svg" alt="Concrete" width="300">
</p>

Commit to a concrete number or tree in a Lean theorem, and read it back from the proof.

## Trees and digests

```lean
inductive Tree | leaf (bytes : List Byte) | node (children : List Tree)

ConcreteTree (t : Tree) (D : Nat) : Prop   -- t.digest = D
ConcreteNat  (n D : Nat)          : Prop   -- the leaf of n's bytes has digest D
```

The digest is a SHA3-256 Merkle hash: a leaf hashes `0x00 ‖ bytes`, a node hashes
`0x01 ‖ d₁ ‖ … ‖ dₖ` over its children's 32-byte digests. `sha3_eq_spec` proves the kernel
implementation equal to FIPS 202 (wychelean's specification), so proofs can use
`decide +kernel` on the fast version.

## Claims

A verifier fixes a claim `Nat → Prop`. A prover submits a theorem `claim D` with `D` a numeral:

```lean
def FactorClaim : Nat → Prop := ClaimNat HasFactor        -- ∃ n, HasFactor n ∧ ConcreteNat n D
theorem factor : FactorClaim 2588…7409 := ⟨1000003, by unfold HasFactor; decide, factor_digest⟩
#check_claim factor : FactorClaim   -- accepted …; witness 1000003
```

`Concrete.Check.check` accepts the theorem when:

- its type is the verifier's claim applied to a numeral below `2 ^ 256`;
- its proof uses only `propext`, `Classical.choice` and `Quot.sound`;
- the claim unfolds to `ClaimTree Q`, `ClaimNat Q`, or states its value (`ConcreteTree T D`);
- for `ClaimTree` and `ClaimNat`, the proof is `Exists.intro` with the witness written out:
  a numeral, or a term of `Tree.leaf`, `Tree.node`, list constructors and `BitVec.ofNat 8 n`.

It returns the witness. By collision resistance, `D` determines it.

## Large trees

Equal subtrees can be one shared term, so a tree with `2 ^ 128` leaves fits in a few hundred
objects. `witness%` builds such a term and `concrete_tree` proves its digest with one hash per
distinct subtree. The check reads it back as a `Dag` in time linear in the term.

```lean
def doubleShared : Nat → Tree
  | 0 => .leaf [7]
  | n + 1 => let t := doubleShared n; .node [t, .leaf [n.toUInt8.toBitVec], t]

theorem big : AnyTree 3876…8711 := ⟨witness% doubleShared 128, trivial, by concrete_tree⟩
-- 256 distinct nodes, about 2 ^ 129 leaves; 0.5 s in the kernel
```

Hashing one node or leaf is quadratic in its length, so keep nodes narrow and leaves short.

## Programs

Claim a program through its tree: `ClaimTree (fun t => Q (decode t))`. A claim
`∃ p, Q p ∧ ConcreteTree (enc p) D` is refused, since `p` need not determine the tree.

## Untrusted submissions

`#check_claim` runs inside the claimant's build. For a submission you don't trust, replay it
with `leanchecker --fresh` (or nanoda, lean4lean), then call `check` with the claim from your own
environment.

## Limits

- The witness is public: anyone can restate an accepted claim.
- Only the committed value is extracted, not trees that `Q` merely asserts exist.

`ConcreteTest/Limits.lean` and `ConcreteTest/Shapes.lean` test these and the refused claims.

## Build

```
lake build Concrete ConcreteTest
```

CI also rejects `sorry`, `native_decide`, `bv_decide` and raised limits, checks the axioms of
every declaration, and replays all modules with `leanchecker`.
