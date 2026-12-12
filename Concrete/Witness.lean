import Lean
import Concrete.Basic

/-!
# Witnesses written as terms

A claim `∃ t, Q t ∧ ConcreteTree t D` is accepted only when its proof is `Exists.intro _ _ W _`
with `W` written out: a *witness term*, built only from

* `Concrete.Tree.leaf`, `Concrete.Tree.node`,
* `List.nil.{0}` and `List.cons.{0}` at the types `Concrete.Tree` and `Concrete.Byte`,
* bytes `BitVec.ofNat 8 n` with `8` and `n < 256` raw literals,
* *named witnesses*: constants `n : Tree` without universe parameters whose definition is itself
  a witness term, read from that definition.

Identical subterms may be the same object, so a tree with exponentially many leaves can be a small
term. `readDag` reads a witness term as a `Dag` in time polynomial in its number of objects.
`witness%` builds a witness term from a tree computed by compiled code. `concrete_tree` proves
digests, hashing each distinct object once. `concrete_witness n` caches the digest of a named
witness as the theorem `n.digest`, which `concrete_tree` then uses instead of hashing `n` again;
whether `n` reads back as a witness is checked by `Concrete.Check`, not here.
-/

namespace Concrete.Witness

open Lean Meta Elab Tactic

/-! ## Pointers -/

private unsafe def addrImpl {α : Type} (a : α) : USize := ptrAddrUnsafe a

/-- The address of an object. Only used as a memo key while the object is alive. -/
@[implemented_by addrImpl]
opaque addr {α : Type} (a : α) : USize

/-! ## Witness terms -/

def treeTy : Expr := mkConst ``Concrete.Tree
def byteTy : Expr := mkConst ``Concrete.Byte

def byteExpr (b : Byte) : Expr :=
  mkApp2 (mkConst ``BitVec.ofNat) (mkRawNatLit 8) (mkRawNatLit b.toNat)

def listExpr (ty : Expr) (xs : List Expr) : Expr :=
  xs.foldr (fun x l => mkApp3 (mkConst ``List.cons [.zero]) ty x l)
    (mkApp (mkConst ``List.nil [.zero]) ty)

def byte? (e : Expr) : Option Byte :=
  match e.consumeMData with
  | .app (.app (.const ``BitVec.ofNat []) (.lit (.natVal 8))) (.lit (.natVal n)) =>
    if n < 256 then some (BitVec.ofNat 8 n) else none
  | _ => none

/-- The elements of a list term at type `ty`. Lists may share tails, as Lean shares equal
subterms of a stored proof; a shared tail is read again for each list containing it, which costs
at most the number of tree objects times the number of cells. -/
partial def readList (ty : Expr) (e : Expr) : Except String (List Expr) :=
  match e.consumeMData with
  | .app (.const ``List.nil [.zero]) t =>
    if t == ty then pure [] else throw "a list has the wrong type"
  | .app (.app (.app (.const ``List.cons [.zero]) t) x) xs =>
    if t == ty then (x :: ·) <$> readList ty xs else throw "a list has the wrong type"
  | _ => throw "not a list"

/-- Whether `e`, written out without sharing, has at most `n` nodes, counting universe levels.
Stops after `n` steps. -/
def fitsIn (n : Nat) (e : Expr) : Bool :=
  (go e n).isSome
where
  go (e : Expr) : Nat → Option Nat
    | 0 => none
    | fuel + 1 =>
      match e with
      | .app f a => go f fuel >>= go a
      | .lam _ t b _ | .forallE _ t b _ => go t fuel >>= go b
      | .letE _ t v b _ => go t fuel >>= go v >>= go b
      | .mdata _ b | .proj _ _ b => go b fuel
      | .sort u => level u fuel
      | .const _ us => us.foldlM (fun fuel u => level u fuel) fuel
      | _ => some fuel
  level (u : Level) : Nat → Option Nat
    | 0 => none
    | fuel + 1 =>
      match u with
      | .succ u => level u fuel
      | .max u v | .imax u v => level u fuel >>= level v
      | _ => some fuel

/-- A submitted term for an error message. Written out, a term of a few shared objects can be
exponentially long, so only small terms are printed. -/
def shown (e : Expr) : MessageData :=
  if fitsIn 1000 e then indentExpr e else m!" (too large to print)"

/-- A digest as a hexadecimal numeral of 64 digits, for messages. -/
def hexDigest (d : Nat) : String :=
  let ds := Nat.toDigits 16 d
  "0x" ++ String.ofList (List.replicate (64 - ds.length) '0' ++ ds)

/-! ## Directed acyclic graphs -/

/-- A node of a `Dag`; children are indices of earlier nodes. -/
inductive Node where
  | leaf (bytes : List Byte)
  | node (children : Array Nat)
  deriving Inhabited, BEq, Hashable

/-- A tree with each distinct subtree stored once. -/
structure Dag where
  nodes : Array Node := #[]
  digests : Array Nat := #[]
  root : Nat := 0
  deriving Inhabited

def Dag.digest (g : Dag) : Nat := g.digests[g.root]!

/-- The number of leaves of the expanded tree. -/
def Dag.leaves (g : Dag) : Nat := Id.run do
  let mut n : Array Nat := #[]
  for x in g.nodes do
    n := n.push <| match x with
      | .leaf _ => 1
      | .node cs => cs.foldl (fun s i => s + n[i]!) 0
  return n[g.root]!

private structure ReadState where
  byAddr : Std.HashMap USize Nat := {}
  byName : NameMap Nat := {}
  byNode : Std.HashMap Node Nat := {}
  dag : Dag := {}

private partial def readTree (env : Environment) (e : Expr) :
    StateT ReadState (Except String) Nat := do
  if let some i := (← get).byAddr[addr e]? then return i
  let i ← match e.consumeMData with
    | .const n [] =>
      if let some i := (← get).byName.find? n then pure i else
      let some (.defnInfo info) := env.find? n | throw s!"`{n}` is not a named witness"
      unless info.type == treeTy && info.levelParams.isEmpty do
        throw s!"`{n}` is not a named witness"
      let i ← readTree env info.value
      modify fun s => { s with byName := s.byName.insert n i }
      pure i
    | .app (.const ``Concrete.Tree.leaf []) bs =>
      let some bytes := (← readList byteTy bs).mapM byte? | throw "a byte is not `BitVec.ofNat 8 n`"
      let some d := hashFrame? Tag.leaf bytes | throw "a leaf has 2 ^ 64 bytes or more"
      insert (.leaf bytes) d
    | .app (.const ``Concrete.Tree.node []) cs =>
      let is ← (← readList treeTy cs).mapM (readTree env)
      let s ← get
      let some d := nodeDigest? (is.map (s.dag.digests[·]!)) | throw "a node has 2 ^ 59 children or more"
      insert (.node is.toArray) d
    | _ => throw "not a witness term"
  modify fun s => { s with byAddr := s.byAddr.insert (addr e) i }
  return i
where
  insert (x : Node) (d : Nat) : StateT ReadState (Except String) Nat := do
    let s ← get
    if let some i := s.byNode[x]? then return i
    let i := s.dag.nodes.size
    set { s with byNode := s.byNode.insert x i,
                 dag := { nodes := s.dag.nodes.push x, digests := s.dag.digests.push d } }
    return i

/-- Read a witness term as a `Dag`, merging equal subtrees, reading named witnesses from their
definitions, and computing every digest. -/
def readDag (env : Environment) (e : Expr) : Except String Dag :=
  (fun (i, s) => { s.dag with root := i }) <$> (readTree env e).run {}

/-! ## Building witness terms -/

private structure BuildState where
  byAddr : Std.HashMap USize Nat := {}
  byNode : Std.HashMap Node Nat := {}
  terms : Array Expr := #[]

private partial def build (t : Tree) : StateM BuildState Nat := do
  if let some i := (← get).byAddr[addr t]? then return i
  let x ← match t with
    | .leaf bs => pure (Node.leaf bs)
    | .node cs => do pure (Node.node (← cs.mapM build).toArray)
  let s ← get
  let i ← match s.byNode[x]? with
    | some i => pure i
    | none =>
      let e := match x with
        | .leaf bs => mkApp (mkConst ``Concrete.Tree.leaf) (listExpr byteTy (bs.map byteExpr))
        | .node cs =>
          mkApp (mkConst ``Concrete.Tree.node) (listExpr treeTy (cs.toList.map (s.terms[·]!)))
      set { s with byNode := s.byNode.insert x s.terms.size, terms := s.terms.push e }
      pure s.terms.size
  modify fun s => { s with byAddr := s.byAddr.insert (addr t) i }
  return i

/-- A witness term for `t`, with one object per distinct subtree. Subtrees are visited once
per object of `t`, so `t` should share its repeated subtrees. -/
def toWitness (t : Tree) : Expr :=
  let (i, s) := (build t).run {}
  s.terms[i]!

private unsafe def evalTreeImpl (e : Expr) : MetaM Tree := evalExpr Tree treeTy e

@[implemented_by evalTreeImpl]
private opaque evalTree (e : Expr) : MetaM Tree

/-- `witness% t` evaluates the tree `t` with compiled code and elaborates to its witness term. -/
elab "witness% " t:term : term => do
  let e ← Term.elabTermEnsuringType t treeTy
  Term.synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  if e.hasFVar || e.hasMVar then throwError "`witness%` needs a closed tree"
  return toWitness (← evalTree e)

/-! ## Proving digests -/

/-- The theorem `n.digest? = some D` proved when `n` is registered. -/
def digestThm (n : Name) : Name := n ++ `digest

/-- The digest of the named witness `n`, read from the type of `n.digest`. -/
def namedDigest? (env : Environment) (n : Name) : Option Nat := do
  let .thmInfo info ← env.find? (digestThm n) | none
  guard info.levelParams.isEmpty
  let_expr Eq _ lhs rhs := info.type | none
  let_expr Tree.digest? t := lhs | none
  guard (t == mkConst n)
  let_expr Option.some _ dE := rhs | none
  let d ← dE.nat?
  guard (dE == mkNatLit d)
  return d

/-- `e.digest? = some d`, proved with one hash evaluation per distinct object of `e`. -/
private partial def prove (e : Expr) :
    StateT (Std.HashMap USize (Nat × Expr)) MetaM (Nat × Expr) := do
  if let some r := (← get)[addr e]? then return r
  let r ← match e.consumeMData with
    | .const n [] => do
      let some d := namedDigest? (← getEnv) n | throwError "`{n}` is not a registered witness"
      pure (d, mkConst (digestThm n))
    | .app (.const ``Concrete.Tree.leaf []) bs => do
      let .ok xs := readList byteTy bs | throwError "a leaf is not a list of bytes"
      let some bytes := xs.mapM byte? | throwError "a byte is not `BitVec.ofNat 8 n`"
      let some d := hashFrame? Tag.leaf bytes | throwError "a leaf has 2 ^ 64 bytes or more"
      pure (d, ← mkDecideProof (← mkEq (mkApp (mkConst ``Tree.digest?) e)
        (← mkAppOptM ``Option.some #[mkConst ``Nat, mkNatLit d])))
    | .app (.const ``Concrete.Tree.node []) cs => do
      let (ds, dsE, h) ← proveList cs
      let some d := nodeDigest? ds | throwError "a node has 2 ^ 59 children or more"
      let hd ← mkDecideProof (← mkEq (mkApp (mkConst ``nodeDigest?) dsE)
        (← mkAppOptM ``Option.some #[mkConst ``Nat, mkNatLit d]))
      pure (d, mkAppN (mkConst ``Tree.digest?_of_children) #[cs, dsE, mkNatLit d, h, hd])
    | _ => throwError "not a witness term:{shown e}"
  modify (·.insert (addr e) r)
  return r
where
  /-- Digests of a list of trees, the list of their numerals, and `Tree.digests? l = some …`. -/
  proveList (l : Expr) :
      StateT (Std.HashMap USize (Nat × Expr)) MetaM (List Nat × Expr × Expr) := do
    let natTy := mkConst ``Nat
    match l.consumeMData with
    | .app (.const ``List.nil [.zero]) _ =>
      return ([], mkApp (mkConst ``List.nil [.zero]) natTy, mkConst ``Tree.digests?_nil)
    | .app (.app (.app (.const ``List.cons [.zero]) _) x) xs =>
      let (d, h) ← prove x
      let (ds, dsE, hs) ← proveList xs
      let dsE' := mkApp3 (mkConst ``List.cons [.zero]) natTy (mkNatLit d) dsE
      return (d :: ds, dsE', mkAppN (mkConst ``Tree.digests?_cons) #[x, xs, mkNatLit d, dsE, h, hs])
    | _ => throwError "the children are not a list of trees"

/-- Prove `ConcreteTree W D` or `W.digest? = some D` for a witness term `W`, with one hash
evaluation per distinct object of `W`. -/
elab "concrete_tree" : tactic => liftMetaFinishingTactic fun g => do
  let ty ← whnfR (← instantiateMVars (← g.getType))
  match_expr ty with
  | ConcreteTree w D =>
    let (d, p) ← (prove w).run' {}
    unless ← isDefEq D (mkNatLit d) do throwError "the digest of the witness is {hexDigest d}"
    let hn ← mkDecideProof (mkApp (mkConst ``Typical) (mkNatLit d))
    g.assign (← mkAppM ``And.intro #[p, hn])
  | Eq _ lhs D =>
    let_expr Tree.digest? w := lhs | throwError "the goal is not `ConcreteTree W D`"
    let (d, p) ← (prove w).run' {}
    unless ← isDefEq D (← mkAppOptM ``Option.some #[mkConst ``Nat, mkNatLit d]) do
      throwError "the digest of the witness is {hexDigest d}"
    g.assign p
  | _ => throwError "the goal is not `ConcreteTree W D` or `W.digest? = some D`"

/-! ## Registering named witnesses -/

/-- Cache the digest of the definition `n : Tree`, whose value must be a witness term, as the
theorem `n.digest : n.digest? = some D`. Named witnesses in the value are not hashed again. -/
def register (n : Name) : MetaM Nat := do
  let .defnInfo info ← getConstInfo n | throwError "`{n}` is not a definition"
  unless info.type == treeTy && info.levelParams.isEmpty do throwError "`{n}` is not a `Tree`"
  let (d, p) ← try (prove info.value).run' {} catch e =>
    throwError "`{n}` is not a witness term: {e.toMessageData}"
  let ty ← mkEq (mkApp (mkConst ``Tree.digest?) (mkConst n))
    (← mkAppOptM ``Option.some #[mkConst ``Nat, mkNatLit d])
  -- Checked now, not in the background, so that a failure stops the registration.
  withOptions (Elab.async.set · false) <| addDecl <| .thmDecl {
    name := digestThm n, levelParams := [], type := ty, value := p }
  return d

/-- `concrete_witness n` caches the digest of the named witness `n` (`register`). -/
elab "concrete_witness " id:ident : command => Command.liftTermElabM do
  let n ← realizeGlobalConstNoOverloadWithInfo id
  let d ← register n
  logInfo m!"`{n}` is a named witness with digest {hexDigest d}"

end Concrete.Witness
