import Lean
import Concrete.Basic
import Concrete.Witness

/-!
# Checking a claim

The checks made outside the kernel. `check decl claim` accepts a theorem `decl : claim D` when

* `claim : Nat → Prop` is the verifier's, and `D` is a numeral;
* the proof uses only `propext`, `Classical.choice` and `Quot.sound`;
* `claim D` unfolds to `∃ t : Tree, Q t ∧ ConcreteTree t D`, so the gate is in the claim and the
  witness is the committed tree;
* the proof is `Exists.intro _ _ W _` with `W` written out (`Concrete.Witness`), and `W` read
  back has digest `D`.

It returns `D` and `W` as a self-contained `Dag`. For example, with

    def ProgramClaim (D : Nat) : Prop := ∃ t, IsGoodProgram t ∧ ConcreteTree t D

a theorem `ProgramClaim 0xa7ff…434a` is accepted for the claim `ProgramClaim`. A program is
claimed through its tree: `Q` decodes the tree and states the property of the result. The
verifier must fix `claim` and everything it depends on, including the decoding.

The check is only as good as the environment it runs in. In the claimant's own file it is no
evidence: that file can add declarations without kernel checking (`debug.skipKernelTC`) or
redefine `#check_claim`. For an untrusted submission, replay it through the kernel
(`leanchecker --fresh`, or a comparator), then run `check` on the replayed declaration in an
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

/-- Unfold definitions, at any transparency, until the head is `Exists`. Smart unfolding is off,
so that each constant unfolds to its own value. -/
partial def unfoldClaim (e : Expr) : MetaM Expr :=
  withOptions (·.setBool `smartUnfolding false) (go e)
where
  go (e : Expr) : MetaM Expr := do
    let e ← whnfCore e
    if e.isAppOf ``Exists then return e
    match ← withTransparency .all (unfoldDefinition? e) with
    | some e => go e
    | none => throwError "unsupported claim:{Witness.shown e}"

/-- Check that the claim `ty` with digest `d` is `∃ t : Tree, Q t ∧ ConcreteTree t d`. Its
witness is then exactly the committed tree. -/
def checkShape (ty d : Expr) : MetaM Unit := do
  let e ← unfoldClaim ty
  let fail {α} : MetaM α :=
    throwError "the claim is not `∃ t, Q t ∧ ConcreteTree t D`:{Witness.shown e}"
  let .app (.app (.const ``Exists [.succ .zero]) α) (.lam _ _ body _) := e | fail
  let .app (.app (.const ``And []) _) c := body | fail
  unless α == Witness.treeTy && c.isAppOfArity ``ConcreteTree 2 &&
      c.appFn!.appArg! == .bvar 0 && c.appArg! == d do fail

/-- The witness of a proof `Exists.intro Tree p W h`, read as a `Dag`. -/
def extract (env : Environment) (value : Expr) : Except String Witness.Dag :=
  match value.consumeMData with
  | .app (.app (.app (.app (.const ``Exists.intro [.succ .zero]) α) _) w) _ =>
    if α == Witness.treeTy then Witness.readDag env w
    else .error "the witness is not a tree"
  | _ => .error "the proof is not `Exists.intro` with the witness written out"

/-- Check that the theorem `decl` proves `claim D` with `D` a numeral, using only the standard
axioms, that the claim is `∃ t : Tree, Q t ∧ ConcreteTree t D`, and that the proof writes its
witness out. Returns `D` and the witness. `claim` must be closed. -/
def check (decl : Name) (claim : Expr) : MetaM (Nat × Witness.Dag) := do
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
  checkShape info.type dE
  let g ← match extract (← getEnv) thm.value with
    | .ok g => pure g
    | .error msg => throwError "`{decl}`: {msg}"
  -- The kernel has checked this; recomputing it guards the reading of the witness.
  unless g.digest == d do
    throwError "`{decl}`: the witness read has digest {Witness.hexDigest g.digest}, not {Witness.hexDigest d}"
  return (d, g)

/-- `#check_claim thm : claim` runs `check` with `claim` elaborated here. -/
elab "#check_claim " id:ident " : " claim:term : command => do
  let decl ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  let claim ← liftTermElabM do
    let e ← Term.elabTerm claim (some (.forallE `D (.const ``Nat []) (.sort .zero) .default))
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars e
    if e.hasMVar || e.hasFVar then throwError "the claim must be closed"
    return e
  let (d, g) ← liftTermElabM <| check decl claim
  logInfo m!"accepted: `{decl}` commits to {Witness.hexDigest d}; witness of {g.nodes.size} distinct \
    nodes, {g.leaves} leaves"

end Concrete.Check
