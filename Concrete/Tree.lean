import Concrete.Sha3
import Concrete.Bytes

/-!
# Trees of bytes and their digests

A `Tree` is a leaf holding a byte string, or a node holding an ordered list of sub-trees. Its
digest is a Merkle hash with SHA3-256 of framed messages, `len ‖ tag ‖ payload`, where `len` is
the payload's length in 8 bytes, highest first:

* a leaf holding `bs` hashes `len ‖ 0x00 ‖ bs`;
* a node hashes `len ‖ 0x01 ‖ d₁ ‖ … ‖ dₖ`, where `dᵢ` are the 32-byte digests of its children.

The length comes first so that no message is a prefix of a longer one. A payload must have fewer
than `2 ^ 64` bytes; a tree containing a longer one has no digest. A digest is the 32 output
bytes of SHA3-256 read highest first, so its hexadecimal numeral is the usual SHA3-256 notation.

`Tree.digest?_located`: two trees with the same digest are equal, or two of the messages hashed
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

/-! The tag byte of each kind of tree. -/
namespace Tag
def leaf : Byte := 0
def node : Byte := 1
end Tag

/-- The message hashed for a payload: its length in 8 bytes, highest first, the tag, the
payload. -/
def frame (tag : Byte) (payload : List Byte) : List Byte :=
  beBytes 8 payload.length ++ tag :: payload

/-- SHA3-256 of the framed payload, or `none` if the payload has `2 ^ 64` bytes or more. -/
def hashFrame? (tag : Byte) (payload : List Byte) : Option Nat :=
  if payload.length < 2 ^ 64 then some (sha3 (frame tag payload)) else none

/-- The digest of a node whose children have the digests `ds`. -/
def nodeDigest? (ds : List Nat) : Option Nat := hashFrame? Tag.node (ds.flatMap (beBytes 32))

mutual
/-- The digest of a tree, or `none` if it contains a payload of `2 ^ 64` bytes or more. -/
def Tree.digest? : Tree → Option Nat
  | .leaf bs => hashFrame? Tag.leaf bs
  | .node cs => (Tree.digests? cs).bind nodeDigest?
/-- The digests of a list of trees, or `none` if one has none. -/
def Tree.digests? : List Tree → Option (List Nat)
  | [] => some []
  | c :: cs => (c.digest?).bind fun d => (Tree.digests? cs).map (d :: ·)
end

theorem Tree.digest?_node (cs : List Tree) :
    (Tree.node cs).digest? = (Tree.digests? cs).bind nodeDigest? := by
  rw [Tree.digest?]

theorem Tree.digests?_nil : Tree.digests? [] = some [] := by rw [Tree.digests?]

theorem Tree.digests?_cons {c : Tree} {cs : List Tree} {d : Nat} {ds : List Nat}
    (h : c.digest? = some d) (hs : Tree.digests? cs = some ds) :
    Tree.digests? (c :: cs) = some (d :: ds) := by
  rw [Tree.digests?, h, hs]; rfl

/-- A node has digest `D` when its children have the digests `ds` and `nodeDigest? ds = D`. -/
theorem Tree.digest?_of_children {cs : List Tree} {ds : List Nat} {D : Nat}
    (h : Tree.digests? cs = some ds) (hd : nodeDigest? ds = some D) :
    (Tree.node cs).digest? = some D := by
  rw [Tree.digest?_node, h]; exact hd

/-! ## Binding -/

theorem hashFrame?_eq {tag : Byte} {p : List Byte} {D : Nat} (h : hashFrame? tag p = some D) :
    sha3 (frame tag p) = D := by
  unfold hashFrame? at h
  split at h
  · exact Option.some.inj h
  · exact absurd h (by simp)

theorem hashFrame?_lt {tag : Byte} {p : List Byte} {D : Nat} (h : hashFrame? tag p = some D) :
    D < 2 ^ 256 := hashFrame?_eq h ▸ sha3_lt _

theorem Tree.digest?_lt {t : Tree} {D : Nat} (h : t.digest? = some D) : D < 2 ^ 256 := by
  cases t with
  | leaf bs => exact hashFrame?_lt h
  | node cs =>
    rw [Tree.digest?_node] at h
    obtain ⟨ds, -, hd⟩ := Option.bind_eq_some_iff.mp h
    exact hashFrame?_lt hd

theorem Tree.digests?_lt {cs : List Tree} {ds : List Nat} (h : Tree.digests? cs = some ds) :
    ∀ d ∈ ds, d < 2 ^ 256 := by
  induction cs generalizing ds with
  | nil => rw [Tree.digests?_nil] at h; cases h; simp
  | cons c cs ih =>
    rw [Tree.digests?] at h
    obtain ⟨d, hd, hs⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ds', hs', rfl⟩ := Option.map_eq_some_iff.mp hs
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Tree.digest?_lt hd
    · exact ih hs' x hx

theorem frame_inj {a b : Byte} {p q : List Byte} (h : frame a p = frame b q) : a = b ∧ p = q := by
  obtain ⟨-, h⟩ := List.append_inj h (by rw [length_beBytes, length_beBytes])
  exact List.cons.inj h

theorem flatMap_beBytes_inj {ds ds' : List Nat} (h : ∀ d ∈ ds, d < 2 ^ 256)
    (h' : ∀ d ∈ ds', d < 2 ^ 256) (he : ds.flatMap (beBytes 32) = ds'.flatMap (beBytes 32)) :
    ds = ds' := by
  induction ds generalizing ds' with
  | nil =>
    cases ds' with
    | nil => rfl
    | cons d ds' =>
      have := congrArg List.length he
      simp [length_beBytes] at this
      omega
  | cons d ds ih =>
    cases ds' with
    | nil =>
      have := congrArg List.length he
      simp [length_beBytes] at this
    | cons d' ds' =>
      rw [List.flatMap_cons, List.flatMap_cons] at he
      obtain ⟨hd, hs⟩ := List.append_inj he (by rw [length_beBytes, length_beBytes])
      have hdd : d = d' := by
        rw [← beValue_beBytes (k := 32) (h d (by simp)),
          ← beValue_beBytes (k := 32) (h' d' (by simp)), hd]
      rw [hdd, ih (fun x hx => h x (by simp [hx])) (fun x hx => h' x (by simp [hx])) hs]

mutual
/-- Every message hashed while computing the digest of a tree. -/
def Tree.inputs : Tree → List (List Byte)
  | .leaf bs => [frame Tag.leaf bs]
  | .node cs =>
    (Tree.digests? cs).toList.map (fun ds => frame Tag.node (ds.flatMap (beBytes 32))) ++
      Tree.inputsList cs
/-- Every message hashed while computing the digests of a list of trees. -/
def Tree.inputsList : List Tree → List (List Byte)
  | [] => []
  | c :: cs => c.inputs ++ Tree.inputsList cs
end

/-- A SHA3-256 collision with one input from `A` and the other from `B`. -/
def CollidesIn (A B : List (List Byte)) : Prop :=
  ∃ x ∈ A, ∃ y ∈ B, x ≠ y ∧ sha3 x = sha3 y

theorem CollidesIn.mono {A B A' B' : List (List Byte)} (h : CollidesIn A B)
    (hA : ∀ x ∈ A, x ∈ A') (hB : ∀ x ∈ B, x ∈ B') : CollidesIn A' B' := by
  obtain ⟨x, hx, y, hy, hne, he⟩ := h
  exact ⟨x, hA x hx, y, hB y hy, hne, he⟩

/-- The tag and payload of a tree with a digest, its message among its inputs. -/
private theorem Tree.message {t : Tree} {D : Nat} (h : t.digest? = some D) :
    ∃ tag p, sha3 (frame tag p) = D ∧ frame tag p ∈ t.inputs ∧
      (∀ bs, t = .leaf bs → tag = Tag.leaf ∧ p = bs) ∧
      (∀ cs, t = .node cs → tag = Tag.node ∧
        ∃ ds, Tree.digests? cs = some ds ∧ p = ds.flatMap (beBytes 32)) := by
  cases t with
  | leaf bs =>
    exact ⟨_, _, hashFrame?_eq h, by simp [Tree.inputs], fun _ e => ⟨rfl, Tree.leaf.inj e⟩,
      fun _ e => Tree.noConfusion e⟩
  | node cs =>
    rw [Tree.digest?_node] at h
    obtain ⟨ds, hs, hd⟩ := Option.bind_eq_some_iff.mp h
    refine ⟨_, _, hashFrame?_eq hd, by simp [Tree.inputs, hs], fun _ e => Tree.noConfusion e, ?_⟩
    intro _ e
    cases Tree.node.inj e
    exact ⟨rfl, ds, hs, rfl⟩

private theorem tags_ne : Tag.leaf ≠ Tag.node := by decide

mutual
/-- Two trees with the same digest are equal, or two of the messages hashed along the way, one
from each tree, are different and have the same SHA3-256 hash. -/
theorem Tree.digest?_located (t t' : Tree) {D : Nat} (h : t.digest? = some D)
    (h' : t'.digest? = some D) : t = t' ∨ CollidesIn t.inputs t'.inputs := by
  obtain ⟨g, p, he, hm, hl, hn⟩ := Tree.message h
  obtain ⟨g', p', he', hm', hl', hn'⟩ := Tree.message h'
  by_cases hf : frame g p = frame g' p'
  · obtain ⟨hg, hp⟩ := frame_inj hf
    match t, t' with
    | .leaf bs, .leaf bs' =>
      obtain ⟨-, rfl⟩ := hl bs rfl
      obtain ⟨-, rfl⟩ := hl' bs' rfl
      exact Or.inl (congrArg Tree.leaf hp)
    | .leaf bs, .node cs' =>
      exact absurd ((hl bs rfl).1.symm.trans (hg.trans (hn' cs' rfl).1)) tags_ne
    | .node cs, .leaf bs' =>
      exact absurd ((hl' bs' rfl).1.symm.trans (hg.symm.trans (hn cs rfl).1)) tags_ne
    | .node cs, .node cs' =>
      obtain ⟨-, ds, hs, rfl⟩ := hn cs rfl
      obtain ⟨-, ds', hs', rfl⟩ := hn' cs' rfl
      have hds := flatMap_beBytes_inj (Tree.digests?_lt hs) (Tree.digests?_lt hs') hp
      subst hds
      rcases Tree.digests?_located cs cs' hs hs' with rfl | hc
      · exact Or.inl rfl
      · refine Or.inr (hc.mono ?_ ?_) <;> exact fun x hx => by simp [Tree.inputs, hx]
  · exact Or.inr ⟨_, hm, _, hm', hf, he.trans he'.symm⟩

/-- Two lists of trees with the same digests are equal, or two of the messages hashed along the
way, one from each list, are different and have the same SHA3-256 hash. -/
theorem Tree.digests?_located (cs cs' : List Tree) {ds : List Nat}
    (h : Tree.digests? cs = some ds) (h' : Tree.digests? cs' = some ds) :
    cs = cs' ∨ CollidesIn (Tree.inputsList cs) (Tree.inputsList cs') := by
  match cs, cs' with
  | [], [] => exact Or.inl rfl
  | [], c' :: cs' =>
    rw [Tree.digests?_nil] at h
    cases h
    rw [Tree.digests?] at h'
    obtain ⟨d, -, hs⟩ := Option.bind_eq_some_iff.mp h'
    obtain ⟨_, -, hc⟩ := Option.map_eq_some_iff.mp hs
    cases hc
  | c :: cs, [] =>
    rw [Tree.digests?_nil] at h'
    cases h'
    rw [Tree.digests?] at h
    obtain ⟨d, -, hs⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, -, hc⟩ := Option.map_eq_some_iff.mp hs
    cases hc
  | c :: cs, c' :: cs' =>
    rw [Tree.digests?] at h h'
    obtain ⟨d, hd, hs⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨es, hes, rfl⟩ := Option.map_eq_some_iff.mp hs
    obtain ⟨d', hd', hs'⟩ := Option.bind_eq_some_iff.mp h'
    obtain ⟨es', hes', he⟩ := Option.map_eq_some_iff.mp hs'
    obtain ⟨rfl, rfl⟩ := List.cons.inj he
    rcases Tree.digest?_located c c' hd hd' with rfl | hc
    · rcases Tree.digests?_located cs cs' hes hes' with rfl | hc
      · exact Or.inl rfl
      · refine Or.inr (hc.mono ?_ ?_) <;> exact fun x hx => by simp [Tree.inputsList, hx]
    · refine Or.inr (hc.mono ?_ ?_) <;> exact fun x hx => by simp [Tree.inputsList, hx]
end

end Concrete
