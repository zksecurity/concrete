import ConcreteTest.Basic

/-! Witnesses written in the proof, and read back by the check. -/

namespace ConcreteTest.Witness

open Concrete

/-- Every tree. -/
def AnyTree (D : Nat) : Prop := ∃ t, True ∧ ConcreteTree t D

/-- `3 ^ n`-ish leaves, `n + 1` distinct nodes besides the byte leaves: both outer children are
the same object. -/
def doubleShared : Nat → Tree
  | 0 => .leaf [7]
  | n + 1 => let t := doubleShared n; .node [t, .leaf [n.toUInt8.toBitVec], t]

/-- A tree with about `2 ^ 129` leaves, written as a term of 256 distinct objects. -/
theorem big : AnyTree
    0xe61945e0bfd5ec8f108cb5bc7f93558fadceafa4edf5b580d4ab90bdf621c6e3 :=
  ⟨witness% doubleShared 128, trivial, by concrete_tree⟩

/-- info: accepted: `ConcreteTest.Witness.big` commits to 0xe61945e0bfd5ec8f108cb5bc7f93558fadceafa4edf5b580d4ab90bdf621c6e3; witness of 256 distinct nodes, 680564733841876926926749214863536422911 leaves -/
#guard_msgs in
#check_claim big : AnyTree

/-- Equal subtrees are one node of the witness. (Lean already shares the two leaves in the
stored proof, so this does not test merging distinct objects.) -/
theorem pair : AnyTree
    0xf178d38c6104446519b6ba44a5dc2ad769c47227d3d51de1e97b6d770b58e393 :=
  ⟨witness% .node [.leaf [1], .leaf [1]], trivial, by concrete_tree⟩

/-- info: accepted: `ConcreteTest.Witness.pair` commits to 0xf178d38c6104446519b6ba44a5dc2ad769c47227d3d51de1e97b6d770b58e393; witness of 2 distinct nodes, 2 leaves -/
#guard_msgs in
#check_claim pair : AnyTree

/-- Lean shares equal subterms of a stored proof, so the two byte lists share their tail `[3]`
even though `witness%` built them separately. -/
theorem sharedSuffix : AnyTree
    0x2338e3a0024db952e75450b6be59a344d92d1617a6c93c1b5af73ec38c16d36b :=
  ⟨witness% .node [.leaf [1, 3], .leaf [2, 3]], trivial, by concrete_tree⟩

/-- info: accepted: `ConcreteTest.Witness.sharedSuffix` commits to 0x2338e3a0024db952e75450b6be59a344d92d1617a6c93c1b5af73ec38c16d36b; witness of 3 distinct nodes, 2 leaves -/
#guard_msgs in
#check_claim sharedSuffix : AnyTree

/-- The same digest proved by the kernel evaluating the digest. -/
example : ConcreteTree (.node [.leaf [1], .leaf [1]])
    0xf178d38c6104446519b6ba44a5dc2ad769c47227d3d51de1e97b6d770b58e393 := by
  decide +kernel

/-- `t` annotated with metadata, which carries no meaning. -/
elab "tagged% " t:term : term => do
  return .mdata (Lean.KVMap.empty.insert `tag (.ofNat 1)) (← Lean.Elab.Term.elabTerm t none)

/-- Metadata around the witness is skipped. -/
theorem taggedPair : AnyTree
    0xf178d38c6104446519b6ba44a5dc2ad769c47227d3d51de1e97b6d770b58e393 :=
  ⟨tagged% (witness% .node [.leaf [1], .leaf [1]]), trivial, by concrete_tree⟩

/-- info: accepted: `ConcreteTest.Witness.taggedPair` commits to 0xf178d38c6104446519b6ba44a5dc2ad769c47227d3d51de1e97b6d770b58e393; witness of 2 distinct nodes, 2 leaves -/
#guard_msgs in
#check_claim taggedPair : AnyTree

/-! Named witnesses are read from their definitions, so the returned tree is self-contained. -/

theorem named : AnyTree
    0x46ea3822c605a69bbcd66180ee22de9cf68734202da112cc5fe92130a53c1ec7 :=
  ⟨whole, trivial, by concrete_tree⟩

/-- info: accepted: `ConcreteTest.Witness.named` commits to 0x46ea3822c605a69bbcd66180ee22de9cf68734202da112cc5fe92130a53c1ec7; witness of 5 distinct nodes, 5 leaves -/
#guard_msgs in
#check_claim named : AnyTree

run_meta do
  let some (.thmInfo info) := (← Lean.getEnv).find? ``named | throwError "missing"
  let .ok g := Check.extract (← Lean.getEnv) info.value | throwError "not read"
  -- `leaf [1, 2, 3]`, `leaf [4]`, `part`, `leaf [5]`, `whole`
  unless g.nodes.size == 5 && g.leaves == 5 do throwError "wrong tree"

/-- A `Tree` definition that is not written out is refused. -/
def computed : Tree := doubleShared 3

theorem fromComputed : AnyTree
    0xb73810ca2aed7a5694634b389bbfefd5e9c3b332193a198f2573cb3605666904 :=
  ⟨computed, trivial, by decide +kernel⟩

/-- error: `ConcreteTest.Witness.fromComputed`: not a witness term -/
#guard_msgs in
#check_claim fromComputed : AnyTree

/-! Rejected: the witness is not written out. -/

theorem unwritten : AnyTree
    0xf178d38c6104446519b6ba44a5dc2ad769c47227d3d51de1e97b6d770b58e393 :=
  ⟨.node [.leaf [1], .leaf [1]], trivial, by decide +kernel⟩

/-- error: `ConcreteTest.Witness.unwritten`: a byte is not `BitVec.ofNat 8 n` -/
#guard_msgs in
#check_claim unwritten : AnyTree

theorem fromOther : AnyTree
    0xf178d38c6104446519b6ba44a5dc2ad769c47227d3d51de1e97b6d770b58e393 := by
  obtain ⟨t, -, h⟩ := pair
  exact ⟨t, trivial, h⟩

/-- error: `ConcreteTest.Witness.fromOther`: the proof is not `Exists.intro` with the witness written out -/
#guard_msgs in
#check_claim fromOther : AnyTree

/-! A wrong digest is refused by the tactic. -/

/-- error: the digest of the witness is 0xf178d38c6104446519b6ba44a5dc2ad769c47227d3d51de1e97b6d770b58e393 -/
#guard_msgs in
example : ConcreteTree (witness% .node [.leaf [1], .leaf [1]]) 5 := by concrete_tree

end ConcreteTest.Witness
