import Lean
import Concrete.Basic
import Concrete.Witness

/-!
# Checking a claim

The checks made outside the kernel. A claim is `claim D`, with `claim : Nat → Prop` the
verifier's, and comes in two shapes:

* **stated**: `Q ∧ ConcreteTree t D`, the tree `t` named in the claim. `checkStated decl claim`
  accepts a theorem `decl : claim D` when `D` is a numeral and the proof uses only `propext`,
  `Classical.choice` and `Quot.sound`. It returns `D` and the term `t`. The kernel has checked
  `Q t` and `t.digest? = some D`; the proof need not write `t` out. Under Concrete's assumption
  the build evaluated SHA3 on a tree with digest `D`, but not necessarily on `t`: a term such as
  `Classical.choose` names, without computing it, a tree with that digest, which may be another
  preimage of `D` (they exist; nobody can exhibit one). To get the tree, use the existential
  shape.
* **existential**: `∃ t : Tree, Q t ∧ ConcreteTree t D`, for a claim that names only the digest.
  `check decl claim` accepts it under the same conditions when, in addition, the proof is
  `Exists.intro _ _ W _` with `W` written out (`Concrete.Witness`) and `W` read back has digest
  `D`. It returns `D` and `W` as a self-contained `Dag`, so the verifier gets the tree.

`#check_claim` runs the one the claim's shape calls for. For example, with

    def ProgramClaim (D : Nat) : Prop := ∃ t, IsGoodProgram t ∧ ConcreteTree t D

a theorem `ProgramClaim 0xa7ff…434a` is accepted for the claim `ProgramClaim`. A program is
claimed through its tree: `Q` decodes the tree and states the property of the result. With

    def MyProgramClaim (D : Nat) : Prop := IsGood myProgram ∧ ConcreteTree myProgram.encode D

the program is named in the claim instead. The verifier must fix `claim` and everything it
depends on, including the encoding.

The check is only as good as the environment it runs in. In the claimant's own file it is no
evidence: that file can add declarations without kernel checking (`debug.skipKernelTC`) or
redefine `#check_claim`. For an untrusted submission, replay it through the kernel
(`leanchecker --fresh`, or a comparator), then run the check on the replayed declaration in an
environment the verifier controls, where the submission's declarations are local:
`collectAxioms` trusts stored summaries for imported ones.
-/

namespace Concrete.Check

open Lean Elab Command Meta

/-- `some n` when `e` is the numeral `n`: a raw literal, or `OfNat.ofNat Nat n instOfNatNat`
exactly. -/
def numeral? (e : Expr) : Option Nat :=
  let e := e.consumeMData
  match e.rawNatLit? with
  | some n => some n
  | none =>
    match e.nat? with
    | some n => if e == mkNatLit n then some n else none
    | none => none

/-- The axioms a claim may use. -/
def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Unfold definitions, at any transparency, until the head is `Exists` or `And`. Smart unfolding
is off, so that each constant unfolds to its own value. -/
partial def unfoldClaim (e : Expr) : MetaM Expr :=
  withOptions (·.setBool `smartUnfolding false) (go e)
where
  go (e : Expr) : MetaM Expr := do
    let e ← whnfCore e
    if e.isAppOf ``Exists || e.isAppOf ``And then return e
    match ← withTransparency .all (unfoldDefinition? e) with
    | some e => go e
    | none => throwError "unsupported claim:{Witness.shown e}"

/-- Check that the unfolded claim `e` with digest `d` is `∃ t : Tree, Q t ∧ ConcreteTree t d`.
Its witness is then exactly the committed tree. -/
def checkShape (e d : Expr) : MetaM Unit := do
  let fail {α} : MetaM α :=
    throwError "the claim is not `∃ t, Q t ∧ ConcreteTree t D`:{Witness.shown e}"
  let .app (.app (.const ``Exists [.succ .zero]) α) (.lam _ _ body _) := e | fail
  let .app (.app (.const ``And []) _) c := body | fail
  unless α == Witness.treeTy && c.isAppOfArity ``ConcreteTree 2 &&
      c.appFn!.appArg! == .bvar 0 && c.appArg! == d do fail

/-- Check that the unfolded claim `e` with digest `d` is `Q ∧ ConcreteTree t d`, and return
`t`. -/
def checkStatedShape (e d : Expr) : MetaM Expr := do
  let fail {α} : MetaM α :=
    throwError "the claim is not `Q ∧ ConcreteTree t D`:{Witness.shown e}"
  let .app (.app (.const ``And []) _) c := e | fail
  unless c.isAppOfArity ``ConcreteTree 2 && c.appArg! == d do fail
  return c.appFn!.appArg!

/-- The witness of a proof `Exists.intro Tree p W h`, read as a `Dag`. -/
def extract (env : Environment) (value : Expr) : Except String Witness.Dag :=
  match value.consumeMData with
  | .app (.app (.app (.app (.const ``Exists.intro [.succ .zero]) α) _) w) _ =>
    if α == Witness.treeTy then Witness.readDag env w
    else .error "the witness is not a tree"
  | _ => .error "the proof is not `Exists.intro` with the witness written out"

/-- Read the witness of the theorem `thm`, named `decl`, and check that it has digest `d`. -/
def checkWitness (decl : Name) (thm : TheoremVal) (d : Nat) : MetaM Witness.Dag := do
  let g ← match extract (← getEnv) thm.value with
    | .ok g => pure g
    | .error msg => throwError "`{decl}`: {msg}"
  -- The kernel has checked this; recomputing it guards the reading of the witness.
  unless g.digest == d do
    throwError "`{decl}`: the witness read has digest {Witness.hexDigest g.digest}, not {Witness.hexDigest d}"
  return g

/-- Check that the theorem `decl` proves `claim D`, with `claim` the verifier's and `D` a
numeral, using only the standard axioms. Returns the theorem, `D` and its expression. Nothing of
the submitted term is unfolded before these checks, only the verifier's `claim` after them. -/
def checkCommon (decl : Name) (claim : Expr) : MetaM (TheoremVal × Nat × Expr) := do
  let some info := (← getEnv).find? decl
    | throwError "`{decl}` not found"
  let .thmInfo thm := info
    | throwError "`{decl}` is not a theorem"
  for ax in ← collectAxioms decl do
    unless allowedAxioms.contains ax do
      throwError "`{decl}` depends on the axiom `{ax}`"
  let .app f dE := info.type
    | throwError "`{decl}` does not prove the expected claim:{Witness.shown info.type}"
  unless f == claim do
    throwError "`{decl}` does not prove the expected claim:{Witness.shown info.type}"
  let some d := numeral? dE
    | throwError "the digest in `{decl}` is not a numeral:{Witness.shown dE}"
  return (thm, d, dE)

/-- Check a stated claim: `decl` proves `claim D` with `D` a numeral, using only the standard
axioms, and the claim is `Q ∧ ConcreteTree t D`. Returns `D` and `t`. `claim` must be closed. -/
def checkStated (decl : Name) (claim : Expr) : MetaM (Nat × Expr) := do
  let (thm, d, dE) ← checkCommon decl claim
  return (d, ← checkStatedShape (← unfoldClaim thm.type) dE)

/-- Check an existential claim: `decl` proves `claim D` with `D` a numeral, using only the
standard axioms, the claim is `∃ t : Tree, Q t ∧ ConcreteTree t D`, and the proof writes its
witness out. Returns `D` and the witness. `claim` must be closed. -/
def check (decl : Name) (claim : Expr) : MetaM (Nat × Witness.Dag) := do
  let (thm, d, dE) ← checkCommon decl claim
  checkShape (← unfoldClaim thm.type) dE
  return (d, ← checkWitness decl thm d)

/-- `#check_claim thm : claim`, with `claim` elaborated here, runs `checkCommon`, then the check
of a stated or an existential claim, as the unfolded claim's head (`And` or `Exists`) calls
for. -/
elab "#check_claim " id:ident " : " claim:term : command => do
  let decl ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  let claim ← liftTermElabM do
    let e ← Term.elabTerm claim (some (.forallE `D (.const ``Nat []) (.sort .zero) .default))
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars e
    if e.hasMVar || e.hasFVar then throwError "the claim must be closed"
    return e
  liftTermElabM do
    let (thm, d, dE) ← checkCommon decl claim
    let e ← unfoldClaim thm.type
    if e.isAppOf ``And then
      let t ← checkStatedShape e dE
      logInfo m!"accepted: `{decl}` commits to {Witness.hexDigest d}; the tree is{Witness.shown t}"
    else
      checkShape e dE
      let g ← checkWitness decl thm d
      logInfo m!"accepted: `{decl}` commits to {Witness.hexDigest d}; witness of {g.nodes.size} \
        distinct nodes, {g.leaves} leaves"

end Concrete.Check
