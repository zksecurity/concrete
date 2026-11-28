import Lean
import Concrete.Basic
import Concrete.Hex
import Concrete.Witness

/-!
# The numeral check

The one check made outside the kernel. A claim is accepted when it is a theorem whose type is
`claim D`, where `claim : Nat → Prop` is a constant fixed by the verifier and `D` is a numeral
below `2 ^ 256`, and its proof uses only the standard axioms. For example, with

    def FactorClaim : Nat → Prop := ClaimNat HasFactor

a theorem `FactorClaim 2588…7409` is accepted for the claim `FactorClaim`.

The digest is read from the theorem's type. The axioms are collected from its proof and the
proofs it depends on.

When the claim unfolds to `∃ x, …`, the proof must be `Exists.intro _ _ W _` with `W` written
out (`Concrete.Witness`): a numeral, or a witness term for a tree. `check` reads it back, so
an accepted claim comes with its witness, as a `Dag` for a tree.

The verifier must fix all of `claim` and everything it depends on, including how values become
trees: with an encoding that cannot be inverted efficiently, one could commit to an encoded
value without knowing the value. 
`#check_claim` runs in the claimant's own Lean process, so it only reports on files whose
imports are trusted: an imported module can run code, and Lean can add declarations without
kernel checking. For untrusted submissions, first replay them through the kernel with standard
tooling (`leanchecker --fresh`, or a comparator), then run `check` on the replayed declaration
in an environment the verifier controls. `collectAxioms` uses stored summaries for imported
declarations, so the axioms must be collected where the submission's declarations are local,
not imported from its files.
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

/-- The witness written in a claim's proof. -/
inductive Extracted where
  /-- The claim is not existential. -/
  | none
  | nat (n : Nat)
  | tree (g : Witness.Dag)

/-- The witness of a proof of an existential: `Exists.intro α p W h` with `W` a numeral or a
witness term. -/
def extract (value : Expr) : Except String Extracted :=
  match value with
  | .app (.app (.app (.app (.const ``Exists.intro [.succ .zero]) α) _) w) _ =>
    if α == mkConst ``Nat then
      match numeral? w with
      | some n => .ok (.nat n)
      | none => .error "the witness is not a numeral"
    else if α == Witness.treeTy then .tree <$> Witness.readDag w
    else .error "the witness is neither a number nor a tree"
  | _ => .error "the proof is not `Exists.intro` with the witness written out"

/-- Check that the theorem `decl` proves `claim D` with `D` a numeral below `2 ^ 256`, using
only the standard axioms, and with its witness written out when `claim D` is existential.
Return `D` and the witness. `claim` must be closed. -/
def check (decl : Name) (claim : Expr) : MetaM (Nat × Extracted) := do
  let some info := (← getEnv).find? decl
    | throwError "`{decl}` not found"
  let .thmInfo thm := info
    | throwError "`{decl}` is not a theorem"
  for ax in ← collectAxioms decl do
    unless allowedAxioms.contains ax do
      throwError "`{decl}` depends on the axiom `{ax}`"
  let d ← match info.type with
    | .app f d =>
      unless f == claim do
        throwError "`{decl}` does not prove the expected claim:{indentExpr info.type}"
      match numeral? d with
      | some n =>
        unless n < 2 ^ 256 do throwError "the digest {n} is not below 2 ^ 256"
        pure n
      | none => throwError "the digest in `{decl}` is not a numeral:{indentExpr d}"
    | _ => throwError "`{decl}` does not prove the expected claim:{indentExpr info.type}"
  unless (← whnf info.type).isAppOf ``Exists do return (d, .none)
  match extract thm.value with
  | .ok w => return (d, w)
  | .error msg => throwError "`{decl}`: {msg}"

/-- `#check_claim thm : claim` runs `check` with `claim` elaborated here. -/
elab "#check_claim " id:ident " : " claim:term : command => do
  let decl ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  let claim ← liftTermElabM do
    let e ← Term.elabTerm claim (some (.forallE `D (.const ``Nat []) (.sort .zero) .default))
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars e
    if e.hasMVar || e.hasFVar then throwError "the claim must be closed"
    return e
  let (d, w) ← liftTermElabM <| check decl claim
  let w := match w with
    | .none => m!""
    | .nat n => m!"; witness {n}"
    | .tree g => m!"; witness of {g.nodes.size} distinct nodes, {g.leaves} leaves, digest {g.digest}"
  logInfo m!"accepted: `{decl}` commits to {d} (SHA3-256 {toHex d}){w}"

end Concrete.Check
