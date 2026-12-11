import Concrete.Sha3
import Concrete.Bytes

/-!
# Trees of bytes and their digests

A `Tree` is a leaf holding a byte string, or a node holding an ordered list of sub-trees. Its
digest is a Merkle hash with SHA3-256:

* a leaf holding `bs` hashes `0x00 ‖ bs`;
* a node hashes `0x01 ‖ d₁ ‖ … ‖ dₖ`, where `dᵢ` are the 32-byte digests of its children.

A digest is the 32 output bytes of SHA3-256 read highest first, so its hexadecimal numeral is the
usual SHA3-256 notation.

`Tree.digest_located`: two trees with the same digest are equal, or two of the inputs hashed
along the way, one from each tree, are different and have the same SHA3-256 hash.
-/

namespace Concrete

/-- The 32 output bytes of the packed sponge, whose output has them lowest first, read highest
first. -/
def ofSponge (h : Nat) : Nat := beValue (leBytes 32 h)

theorem ofSponge_lt (h : Nat) : ofSponge h < 2 ^ 256 := by
  have := beValue_lt (leBytes 32 h)
  rwa [length_leBytes] at this

/-- SHA3-256 of a byte string. -/
def sha3 (bs : List Byte) : Nat := ofSponge (Sha3.hash bs.length (leValue bs))

theorem sha3_lt (bs : List Byte) : sha3 bs < 2 ^ 256 := ofSponge_lt _

/-- A digest as a hexadecimal numeral of 64 digits, for messages. -/
def hexDigest (d : Nat) : String :=
  let ds := Nat.toDigits 16 d
  "0x" ++ String.ofList (List.replicate (64 - ds.length) '0' ++ ds)

inductive Tree where
  /-- A byte string. -/
  | leaf (bytes : List Byte)
  /-- An ordered list of sub-trees. -/
  | node (children : List Tree)

/-! The first byte of the hash input of each kind of tree. -/
namespace Tag
def leaf : Byte := 0
def node : Byte := 1
end Tag

mutual
/-- The digest of a tree. A node's hash input is computed as a number: its tag byte, then the
32 bytes of each child's digest (`Tree.digest_eq` states the bytes). -/
def Tree.digest : Tree → Nat
  | .leaf bs => sha3 (Tag.leaf :: bs)
  | .node cs => ofSponge (Sha3.hash (1 + 32 * cs.length) (1 + 256 * Tree.packDigests cs))
/-- The bytes of the digests of a list of trees, as the sponge reads them: one number, lowest
byte first. -/
def Tree.packDigests : List Tree → Nat
  | [] => 0
  | c :: cs => leValue (beBytes 32 c.digest) + 2 ^ 256 * Tree.packDigests cs
end

/-- The digests of a list of trees, 32 bytes each, concatenated. -/
def Tree.digestBytes (cs : List Tree) : List Byte := (cs.map Tree.digest).flatMap (beBytes 32)

theorem Tree.digestBytes_cons (c : Tree) (cs : List Tree) :
    Tree.digestBytes (c :: cs) = beBytes 32 c.digest ++ Tree.digestBytes cs := rfl

/-- The hash input of a tree. -/
def Tree.input : Tree → List Byte
  | .leaf bs => Tag.leaf :: bs
  | .node cs => Tag.node :: Tree.digestBytes cs



theorem Tree.digest_lt (t : Tree) : t.digest < 2 ^ 256 := by
  cases t <;> rw [Tree.digest]
  · exact sha3_lt _
  · exact ofSponge_lt _

private theorem digestBytes_spec (cs : List Tree) :
    (Tree.digestBytes cs).length = 32 * cs.length ∧
      leValue (Tree.digestBytes cs) = Tree.packDigests cs := by
  induction cs with
  | nil => exact ⟨rfl, rfl⟩
  | cons c cs ih =>
    rw [Tree.digestBytes_cons, List.length_append, length_beBytes, leValue_append,
      length_beBytes, ih.1, ih.2, Tree.packDigests, List.length_cons]
    exact ⟨by omega, by rw [show (256 : Nat) ^ 32 = 2 ^ 256 by decide]⟩

theorem Tree.digest_eq (t : Tree) : t.digest = sha3 t.input := by
  cases t with
  | leaf bs => rfl
  | node cs =>
    obtain ⟨hl, hv⟩ := digestBytes_spec cs
    rw [Tree.digest, Tree.input, sha3, List.length_cons, hl]
    change _ = ofSponge (Sha3.hash _ (Tag.node.toNat + 256 * leValue (Tree.digestBytes cs)))
    rw [hv]
    congr 2
    omega

/-! ## Binding -/

mutual
/-- Every input hashed while computing the digest of a tree. -/
def Tree.inputs : Tree → List (List Byte)
  | .leaf bs => [Tag.leaf :: bs]
  | .node cs => (Tag.node :: Tree.digestBytes cs) :: Tree.inputsList cs
/-- Every input hashed while computing the digests of a list of trees. -/
def Tree.inputsList : List Tree → List (List Byte)
  | [] => []
  | c :: cs => c.inputs ++ Tree.inputsList cs
end

theorem Tree.input_mem (t : Tree) : t.input ∈ t.inputs := by
  cases t <;> simp [Tree.input, Tree.inputs]

/-- A SHA3-256 collision with one input from `A` and the other from `B`. -/
def CollidesIn (A B : List (List Byte)) : Prop :=
  ∃ x ∈ A, ∃ y ∈ B, x ≠ y ∧ sha3 x = sha3 y

theorem CollidesIn.mono {A B A' B' : List (List Byte)} (h : CollidesIn A B)
    (hA : ∀ x ∈ A, x ∈ A') (hB : ∀ x ∈ B, x ∈ B') : CollidesIn A' B' := by
  obtain ⟨x, hx, y, hy, hne, he⟩ := h
  exact ⟨x, hA x hx, y, hB y hy, hne, he⟩

private theorem beBytes_digest_inj {t t' : Tree}
    (h : beBytes 32 t.digest = beBytes 32 t'.digest) : t.digest = t'.digest := by
  have ht := beValue_beBytes (k := 32) (Tree.digest_lt t)
  have ht' := beValue_beBytes (k := 32) (Tree.digest_lt t')
  rw [← ht, ← ht', h]

private theorem tags_ne : Tag.leaf ≠ Tag.node := by decide

private theorem digestBytes_length (cs : List Tree) :
    (Tree.digestBytes cs).length = 32 * cs.length := (digestBytes_spec cs).1

mutual
/-- Two trees with the same digest are equal, or two of the inputs hashed along the way, one
from each tree, are different and have the same SHA3-256 hash. -/
theorem Tree.digest_located (t t' : Tree) (h : t.digest = t'.digest) :
    t = t' ∨ CollidesIn t.inputs t'.inputs := by
  by_cases hi : t.input = t'.input
  · cases t <;> cases t' <;> simp only [Tree.input, List.cons.injEq] at hi
    · exact Or.inl (congrArg Tree.leaf hi.2)
    · exact (tags_ne hi.1).elim
    · exact (tags_ne hi.1.symm).elim
    · rename_i cs cs'
      rcases Tree.digestBytes_located cs cs' hi.2 with he | hc
      · exact Or.inl (congrArg Tree.node he)
      · refine Or.inr (hc.mono ?_ ?_) <;>
          exact fun x hx => by simp [Tree.inputs, hx]
  · refine Or.inr ⟨t.input, t.input_mem, t'.input, t'.input_mem, hi, ?_⟩
    rw [← Tree.digest_eq, ← Tree.digest_eq, h]

/-- Two lists of trees with the same concatenated digests are equal, or two of the inputs
hashed along the way, one from each list, are different and have the same SHA3-256 hash. -/
theorem Tree.digestBytes_located (cs cs' : List Tree)
    (h : Tree.digestBytes cs = Tree.digestBytes cs') :
    cs = cs' ∨ CollidesIn (Tree.inputsList cs) (Tree.inputsList cs') := by
  match cs, cs' with
  | [], [] => exact Or.inl rfl
  | [], c :: cs =>
    have := congrArg List.length h
    rw [digestBytes_length, digestBytes_length] at this
    simp at this
  | c :: cs, [] =>
    have := congrArg List.length h
    rw [digestBytes_length, digestBytes_length] at this
    simp at this
  | c :: cs, c' :: cs' =>
    rw [Tree.digestBytes_cons, Tree.digestBytes_cons] at h
    obtain ⟨hd, hrest⟩ := List.append_inj h (by rw [length_beBytes, length_beBytes])
    rcases Tree.digest_located c c' (beBytes_digest_inj hd) with rfl | hc
    · rcases Tree.digestBytes_located cs cs' hrest with rfl | hc
      · exact Or.inl rfl
      · refine Or.inr (hc.mono ?_ ?_) <;>
          exact fun x hx => by simp [Tree.inputsList, hx]
    · refine Or.inr (hc.mono ?_ ?_) <;>
        exact fun x hx => by simp [Tree.inputsList, hx]
end

/-! ## Composition -/

/-- The 32 low bytes of each number, as the sponge reads them: one number, lowest byte first. -/
def packNats : List Nat → Nat
  | [] => 0
  | d :: ds => leValue (beBytes 32 d) + 2 ^ 256 * packNats ds

/-- The digest of a node whose children have the digests `ds` (`nodeDigest_eq`). A number of
`2 ^ 256` or more stands for its low 32 bytes, which a digest never is. -/
def nodeDigest (ds : List Nat) : Nat :=
  ofSponge (Sha3.hash (1 + 32 * ds.length) (1 + 256 * packNats ds))

theorem nodeDigest_eq (ds : List Nat) :
    nodeDigest ds = sha3 (Tag.node :: ds.flatMap (beBytes 32)) := by
  have spec : ∀ ds : List Nat, (ds.flatMap (beBytes 32)).length = 32 * ds.length ∧
      leValue (ds.flatMap (beBytes 32)) = packNats ds := by
    intro ds
    induction ds with
    | nil => exact ⟨rfl, rfl⟩
    | cons d ds ih =>
      rw [List.flatMap_cons, List.length_append, length_beBytes, leValue_append, length_beBytes,
        ih.1, ih.2, packNats, List.length_cons]
      exact ⟨by omega, by rw [show (256 : Nat) ^ 32 = 2 ^ 256 by decide]⟩
  obtain ⟨hl, hv⟩ := spec ds
  rw [nodeDigest, sha3, List.length_cons, hl]
  change _ = ofSponge (Sha3.hash _ (Tag.node.toNat + 256 * leValue (ds.flatMap (beBytes 32))))
  rw [hv]
  congr 2
  omega

theorem Tree.digest_node (cs : List Tree) :
    (Tree.node cs).digest = nodeDigest (cs.map Tree.digest) := by
  have h : Tree.packDigests cs = packNats (cs.map Tree.digest) := by
    induction cs with
    | nil => rfl
    | cons c cs ih => rw [Tree.packDigests, ih, List.map_cons, packNats]
  rw [Tree.digest, nodeDigest, h, List.length_map]

end Concrete
