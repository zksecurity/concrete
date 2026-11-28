import ConcreteTest.Basic

/-! Witnesses written in the proof, and read back by the check. -/

namespace ConcreteTest.Witness

open Concrete

/-- Every tree. -/
def AnyTree : Nat → Prop := ClaimTree fun _ => True

/-- `3 ^ n`-ish leaves, `n + 1` distinct nodes besides the byte leaves: both outer children are
the same object. -/
def doubleShared : Nat → Tree
  | 0 => .leaf [7]
  | n + 1 => let t := doubleShared n; .node [t, .leaf [n.toUInt8.toBitVec], t]

/-- A tree with about `2 ^ 129` leaves, written as a term of 256 distinct objects. -/
theorem big : AnyTree
    38761508609201623320806132315735202648203529189523888448782676997211822338711 :=
  ⟨witness% doubleShared 128, trivial, by concrete_tree⟩

/-- info: accepted: `ConcreteTest.Witness.big` commits to 38761508609201623320806132315735202648203529189523888448782676997211822338711 (SHA3-256 97b211306f58ddfc07af9c657528acf8e270578ee4454caea393866e853cb255); witness of 256 distinct nodes, 680564733841876926926749214863536422911 leaves, digest 38761508609201623320806132315735202648203529189523888448782676997211822338711 -/
#guard_msgs in
#check_claim big : AnyTree

/-- Equal subtrees that are different objects are merged. -/
theorem pair : AnyTree
    73194352349212565943320758969668268169960885513330737107680950073938759667596 :=
  ⟨witness% .node [.leaf [1], .leaf [1]], trivial, by concrete_tree⟩

/-- info: accepted: `ConcreteTest.Witness.pair` commits to 73194352349212565943320758969668268169960885513330737107680950073938759667596 (SHA3-256 8c4fa02d3bcf2907f8282bf4b090cd63ee9c606d96320bd1a1f6f54a0b89d2a1); witness of 2 distinct nodes, 2 leaves, digest 73194352349212565943320758969668268169960885513330737107680950073938759667596 -/
#guard_msgs in
#check_claim pair : AnyTree

/-- Lean shares equal subterms of a stored proof, so the two byte lists share their tail `[3]`
even though `witness%` built them separately. -/
theorem sharedSuffix : AnyTree
    85948924031531406685760263748289539121901040554181083890897847780523965093481 :=
  ⟨witness% .node [.leaf [1, 3], .leaf [2, 3]], trivial, by concrete_tree⟩

/-- info: accepted: `ConcreteTest.Witness.sharedSuffix` commits to 85948924031531406685760263748289539121901040554181083890897847780523965093481 (SHA3-256 6916134bb4cd2c161b852a5bf8d3c88a629ee7a603752ef8aaa191a0f85d05be); witness of 3 distinct nodes, 2 leaves, digest 85948924031531406685760263748289539121901040554181083890897847780523965093481 -/
#guard_msgs in
#check_claim sharedSuffix : AnyTree

/-- The same digest proved by the kernel evaluating the digest. -/
example : ConcreteTree (.node [.leaf [1], .leaf [1]])
    73194352349212565943320758969668268169960885513330737107680950073938759667596 := by
  decide +kernel

/-- `t` annotated with metadata, which carries no meaning. -/
elab "tagged% " t:term : term => do
  return .mdata (Lean.KVMap.empty.insert `tag (.ofNat 1)) (← Lean.Elab.Term.elabTerm t none)

theorem taggedPair : AnyTree
    73194352349212565943320758969668268169960885513330737107680950073938759667596 :=
  ⟨tagged% (witness% .node [.leaf [1], tagged% (witness% .leaf [1])]), trivial, by concrete_tree⟩

/-- info: accepted: `ConcreteTest.Witness.taggedPair` commits to 73194352349212565943320758969668268169960885513330737107680950073938759667596 (SHA3-256 8c4fa02d3bcf2907f8282bf4b090cd63ee9c606d96320bd1a1f6f54a0b89d2a1); witness of 2 distinct nodes, 2 leaves, digest 73194352349212565943320758969668268169960885513330737107680950073938759667596 -/
#guard_msgs in
#check_claim taggedPair : AnyTree

/-! Rejected: the witness is not written out. -/

def doubleTree : Nat → Tree
  | 0 => .leaf []
  | n + 1 => .node [doubleTree n, doubleTree n]

theorem unwritten : AnyTree
    73194352349212565943320758969668268169960885513330737107680950073938759667596 :=
  ⟨.node [.leaf [1], .leaf [1]], trivial, by decide +kernel⟩

/-- error: `ConcreteTest.Witness.unwritten`: a byte is not `BitVec.ofNat 8 n` -/
#guard_msgs in
#check_claim unwritten : AnyTree

theorem fromOther : AnyTree
    73194352349212565943320758969668268169960885513330737107680950073938759667596 := by
  obtain ⟨t, -, h⟩ := pair
  exact ⟨t, trivial, h⟩

/-- error: `ConcreteTest.Witness.fromOther`: the proof is not `Exists.intro` with the witness written out -/
#guard_msgs in
#check_claim fromOther : AnyTree

/-! A wrong digest is refused by the tactic. -/

/-- error: the digest of the witness is 73194352349212565943320758969668268169960885513330737107680950073938759667596 -/
#guard_msgs in
example : ConcreteTree (witness% .node [.leaf [1], .leaf [1]]) 5 := by concrete_tree

end ConcreteTest.Witness
