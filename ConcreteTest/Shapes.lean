import ConcreteTest.Limits
import ConcreteTest.Witness

/-! Claims whose witness is not the committed value are refused, so that extraction always
returns the committed tree or number. From an adversarial design review. -/

namespace ConcreteTest.Shapes

open Lean Concrete Concrete.Witness

/-- The witness is a source erased by the encoding: two witnesses, one digest. -/
def Erased (D : Nat) : Prop := ∃ x : Nat, x < 2 ∧ ConcreteTree (num (x * 0 + 1000003)) D

theorem erased : Erased
    0x6bfffb31ef813dd63c7e116f2cf987e5cd3955d9f7845d32b62050f221f12dc2 :=
  ⟨0, by decide, ConcreteTest.factor_digest⟩

/-- error: the claim is not `∃ t, Q t ∧ ConcreteTree t D`:
  ∃ x,
    x < 2 ∧
      ConcreteTree (num (x * 0 + 1000003)) 48849754484521227280643940396817176801944237178889311435921431833814081023426 -/
#guard_msgs in
#check_claim erased : Erased

/-- The witness is a part of the committed tree. -/
def Wrapped (D : Nat) : Prop := ∃ x : Tree, True ∧ ConcreteTree (.node [x, x]) D

theorem wrapped : Wrapped
    0xf178d38c6104446519b6ba44a5dc2ad769c47227d3d51de1e97b6d770b58e393 :=
  ⟨witness% .leaf [1], trivial, by decide +kernel⟩

/-- error: the claim is not `∃ t, Q t ∧ ConcreteTree t D`:
  ∃ x,
    True ∧
      ConcreteTree (Tree.node [x, x]) 109220878209429359630381991538241674153874940149340793359290187813409959502739 -/
#guard_msgs in
#check_claim wrapped : Wrapped

/-- A decoy smart-unfolding equation is ignored: the shape check unfolds the claim's own value. -/
def Decoy (D : Nat) : Prop := ∃ x : Tree, True ∧ ConcreteTree (.node [x]) D

def Decoy._sunfold (D : Nat) : Prop := ∃ x : Tree, True ∧ ConcreteTree x D

run_meta do
  let e ← Concrete.Check.unfoldClaim (mkApp (mkConst ``Decoy) (mkNatLit 5))
  unless e.find? (·.isConstOf ``Tree.node) |>.isSome do throwError "unfolded the decoy"

/-- The existential is below a conjunction: a stated claim without `ConcreteTree`. -/
def Buried (D : Nat) : Prop := True ∧ ConcreteTest.Limits.LeastClaim D

theorem buried : Buried
    0x6bfffb31ef813dd63c7e116f2cf987e5cd3955d9f7845d32b62050f221f12dc2 :=
  ⟨trivial, ConcreteTest.Limits.least⟩

/-- error: the claim is not `Q ∧ ConcreteTree t D`:
  True ∧ Limits.LeastClaim 48849754484521227280643940396817176801944237178889311435921431833814081023426 -/
#guard_msgs in
#check_claim buried : Buried

/-- The existential is behind an irreducible definition. -/
@[irreducible] def Hidden (D : Nat) : Prop := ConcreteTest.FactorClaim D

theorem hidden : Hidden
    0x6bfffb31ef813dd63c7e116f2cf987e5cd3955d9f7845d32b62050f221f12dc2 := by
  unfold Hidden; exact ConcreteTest.factor

/-- error: `ConcreteTest.Shapes.hidden`: the proof is not `Exists.intro` with the witness written out -/
#guard_msgs in
#check_claim hidden : Hidden

/-- The witness is a value of another type. -/
inductive Program where
  | stop

def Program.encode : Program → Tree
  | .stop => num 1000003

def Typed (D : Nat) : Prop := ∃ p : Program, True ∧ ConcreteTree p.encode D

theorem typed : Typed
    0x6bfffb31ef813dd63c7e116f2cf987e5cd3955d9f7845d32b62050f221f12dc2 :=
  ⟨.stop, trivial, ConcreteTest.factor_digest⟩

/-- error: the claim is not `∃ t, Q t ∧ ConcreteTree t D`:
  ∃ p, True ∧ ConcreteTree p.encode 48849754484521227280643940396817176801944237178889311435921431833814081023426 -/
#guard_msgs in
#check_claim typed : Typed

/-- The same program, claimed through its tree: the property decodes the tree. -/
def Program.decode : Tree → Option Program
  | .leaf bs => if bs = beBytes 4 1000003 then some .stop else none
  | .node _ => none

def ProgramClaim (D : Nat) : Prop := ∃ t, (Program.decode t).isSome ∧ ConcreteTree t D

theorem program : ProgramClaim
    0x6bfffb31ef813dd63c7e116f2cf987e5cd3955d9f7845d32b62050f221f12dc2 :=
  ⟨witness% Program.encode .stop, by decide +kernel, by concrete_tree⟩

/-- info: accepted: `ConcreteTest.Shapes.program` commits to 0x6bfffb31ef813dd63c7e116f2cf987e5cd3955d9f7845d32b62050f221f12dc2; witness of 1 distinct nodes, 1 leaves -/
#guard_msgs in
#check_claim program : ProgramClaim

/-! Lists may share their tails: the lists of lengths `1, …, n` sharing their tails are `n`
cells and `n * (n + 1) / 2` children, read in time polynomial in the term. -/

def suffixes (n : Nat) : Expr := Id.run do
  let leaf := mkApp (mkConst ``Tree.leaf) (listExpr byteTy [])
  let cons := mkApp (mkConst ``List.cons [.zero]) treeTy
  let mut tail := listExpr treeTy []
  let mut siblings := #[]
  for _ in [:n] do
    tail := mkApp2 cons leaf tail
    siblings := siblings.push (mkApp (mkConst ``Tree.node) tail)
  return mkApp (mkConst ``Tree.node) (listExpr treeTy siblings.toList)

run_meta do
  let .ok g := readDag (← getEnv) (suffixes 2) | throwError "not read"
  unless g.nodes.size == 4 && g.leaves == 3 &&
      some g.digest == (Tree.node [.node [.leaf []], .node [.leaf [], .leaf []]]).digest? do
    throwError "wrong tree"

/-! Refusals do not print the submitted term: written out, a term of a few shared objects can be
exponentially long. -/

/-- `Nat.add e e`, `n` times over: `n + 1` objects, `2 ^ n` additions written out. -/
def doubling : Nat → Expr
  | 0 => mkConst ``Nat.zero
  | n + 1 => let e := doubling n; mkApp2 (mkConst ``Nat.add) e e

run_meta do
  let .error e := readDag (← getEnv) (doubling 64) | throwError "read"
  unless e == "not a witness term" do throwError "wrong error"

/-- Claims nothing. -/
def Anything : Nat → Prop := fun _ => True

run_meta do
  let e := doubling 64
  let theorem_ (name : Name) (type value : Expr) : MetaM Unit :=
    addDecl <| .thmDecl { name, levelParams := [], type, value }
  theorem_ `ConcreteTest.Shapes.hugeType (mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) e e)
    (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) e)
  theorem_ `ConcreteTest.Shapes.hugeDigest (mkApp (mkConst ``Anything) e) (mkConst ``True.intro)

/-- error: `ConcreteTest.Shapes.hugeType` does not prove the expected claim: (too large to print) -/
#guard_msgs in
#check_claim hugeType : Anything

/-- error: the digest in `ConcreteTest.Shapes.hugeDigest` is not a numeral: (too large to print) -/
#guard_msgs in
#check_claim hugeDigest : Anything

/-- `max l l`, `n` times over: `n + 1` objects, `2 ^ n` maxima written out. The kernel itself
takes time exponential in `n` here, so the test uses `n = 20`, at which the kernel takes a fraction
of a second and printing the level took a minute. -/
def doublingLevel : Nat → Level
  | 0 => .zero
  | n + 1 => let l := doublingLevel n; .max l l

/-- Holds of anything. -/
inductive Holds (n : Nat) : Prop
  | intro

run_meta do
  let e := doubling 64
  let l := doublingLevel 20
  let nat := mkConst ``Nat
  let theorem_ (name : Name) (type value : Expr) : MetaM Unit :=
    addDecl <| .thmDecl { name, levelParams := [], type, value }
  let claim (name : Name) (body : Expr) : MetaM Unit :=
    let type := mkForall `d .default nat (mkSort 0)
    let value := mkLambda `d .default nat body
    addDecl <| .defnDecl { name, levelParams := [], type, value, hints := .regular 0, safety := .safe }
  let unit := mkConst ``PUnit [l]
  theorem_ `ConcreteTest.Shapes.hugeLevel (mkApp3 (mkConst ``Eq [.succ l]) (mkSort l) unit unit)
    (mkApp2 (mkConst ``Eq.refl [.succ l]) (mkSort l) unit)
  let holds := mkApp (mkConst ``Holds) e
  let some_ := mkLambda `n .default nat holds
  claim `ConcreteTest.Shapes.HugeClaim holds
  claim `ConcreteTest.Shapes.HugeExists (mkApp2 (mkConst ``Exists [1]) nat some_)
  claim `ConcreteTest.Shapes.HugeAnd (mkApp2 (mkConst ``And) holds holds)
  theorem_ `ConcreteTest.Shapes.hugeClaim (mkApp (mkConst `ConcreteTest.Shapes.HugeClaim) (mkNatLit 0))
    (mkApp (mkConst ``Holds.intro) e)
  theorem_ `ConcreteTest.Shapes.hugeExists (mkApp (mkConst `ConcreteTest.Shapes.HugeExists) (mkNatLit 0))
    (mkApp4 (mkConst ``Exists.intro [1]) nat some_ (mkNatLit 0) (mkApp (mkConst ``Holds.intro) e))
  theorem_ `ConcreteTest.Shapes.hugeAnd (mkApp (mkConst `ConcreteTest.Shapes.HugeAnd) (mkNatLit 0))
    (mkApp4 (mkConst ``And.intro) holds holds (mkApp (mkConst ``Holds.intro) e)
      (mkApp (mkConst ``Holds.intro) e))

/-- error: `ConcreteTest.Shapes.hugeLevel` does not prove the expected claim: (too large to print) -/
#guard_msgs in
#check_claim hugeLevel : Anything

/-- error: unsupported claim: (too large to print) -/
#guard_msgs in
#check_claim hugeClaim : HugeClaim

/-- error: the claim is not `∃ t, Q t ∧ ConcreteTree t D`: (too large to print) -/
#guard_msgs in
#check_claim hugeExists : HugeExists

/-- error: the claim is not `Q ∧ ConcreteTree t D`: (too large to print) -/
#guard_msgs in
#check_claim hugeAnd : HugeAnd

end ConcreteTest.Shapes
