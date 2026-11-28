import Lean
import Concrete.Basic
import Concrete.Hex

/-!
# The numeral check

The one check made outside the kernel. A claim is accepted when it is a theorem whose type is
`claim D`, where `claim : Nat → Prop` is a constant fixed by the verifier and `D` is a numeral
below `2 ^ 256`, and its proof uses only the standard axioms. For example, with

    def FactorClaim : Nat → Prop := ClaimNat HasFactor

a theorem `FactorClaim 2588…7409` is accepted for the claim `FactorClaim`.

The digest is read from the theorem's type. The axioms are collected from its proof and the
proofs it depends on.

The verifier must fix all of `claim` and everything it depends on, including how values become
trees: with an encoding that cannot be inverted efficiently, one could commit to an encoded
value without knowing the value. The property in the claim must not refer to digests or
hashing (see `ClaimNat`).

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

/-- Check that the theorem `decl` proves `claim D` with `D` a numeral below `2 ^ 256`, using
only the standard axioms, and return `D`. `claim` must be closed. -/
def check (decl : Name) (claim : Expr) : CoreM Nat := do
  let some info := (← getEnv).find? decl
    | throwError "`{decl}` not found"
  unless info matches .thmInfo _ do
    throwError "`{decl}` is not a theorem"
  for ax in ← collectAxioms decl do
    unless allowedAxioms.contains ax do
      throwError "`{decl}` depends on the axiom `{ax}`"
  match info.type.consumeMData with
  | .app f d =>
    unless f.consumeMData == claim do
      throwError "`{decl}` does not prove the expected claim:{indentExpr info.type}"
    match numeral? d with
    | some n =>
      unless n < 2 ^ 256 do throwError "the digest {n} is not below 2 ^ 256"
      return n
    | none => throwError "the digest in `{decl}` is not a numeral:{indentExpr d}"
  | _ => throwError "`{decl}` does not prove the expected claim:{indentExpr info.type}"

/-- `#check_claim thm : claim` runs `check` with `claim` elaborated here. -/
elab "#check_claim " id:ident " : " claim:term : command => do
  let decl ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  let claim ← liftTermElabM do
    let e ← Term.elabTerm claim (some (.forallE `D (.const ``Nat []) (.sort .zero) .default))
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars e
    if e.hasMVar || e.hasFVar then throwError "the claim must be closed"
    return e
  let d ← liftCoreM <| check decl claim
  logInfo m!"accepted: `{decl}` commits to {d} (SHA3-256 {toHex d})"

end Concrete.Check
