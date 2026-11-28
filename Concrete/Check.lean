import Lean
import Concrete.Basic

/-!
# The literal check

The one check made outside the kernel. A claim is accepted when it is a theorem whose type is
`claim D`, where `claim : Nat → Prop` is fixed by the verifier and `D` is a numeral below
`2 ^ 256`. The kernel checks everything else. For example, with

    def FactorClaim (D : Nat) : Prop := ∃ m, HasFactor m ∧ ConcreteNat m D

a theorem `FactorClaim 0x3938…` is accepted for the claim `FactorClaim`.

The verifier must fix all of `claim`, including how values become trees: with an encoding
that cannot be inverted efficiently, one could commit to an encoded value without knowing the
value.

The check reads only the theorem's type, never its proof.

Against untrusted files, run `check` in a trusted tool after replaying the declarations
through the kernel: importing an untrusted module can run code. `#check_claim` is for files
whose imports are trusted.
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
  logInfo m!"accepted: `{decl}` commits to 0x{String.ofList (Nat.toDigits 16 d)}"

end Concrete.Check
