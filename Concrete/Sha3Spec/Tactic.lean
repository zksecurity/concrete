import Mathlib.Tactic.IntervalCases

/-!
# Closing bit-level goals

Goals here are equations of `Bool` expressions built from `Nat.testBit s e` and `decide P`, where
the positions `e` and the propositions `P` are linear arithmetic in a few variables.

* `split_decides` case-splits on every remaining `decide P` and simplifies it away.
* `unify_bits` rewrites positions that `omega` proves equal into one form, then abstracts every
  `Nat.testBit` atom into a Boolean variable and decides the resulting identity.
-/

namespace Concrete.Sha3Spec.Tactic

open Lean Meta Elab Tactic

/-- Subterms of the form `Nat.testBit _ _`. -/
partial def collectBits (e : Expr) (acc : Array Expr) : Array Expr :=
  let isBit := e.isAppOfArity ``Nat.testBit 2 || (e.getAppFn.isFVar && e.getAppNumArgs == 1)
  let acc := if isBit && !acc.contains e then acc.push e else acc
  match e with
  | .app f a => collectBits a (collectBits f acc)
  | .mdata _ b => collectBits b acc
  | _ => acc

/-- Leaves of a Boolean expression built with `&&`, `||`, `^^`, `!`. -/
partial def collectLeaves (e : Expr) (acc : Array Expr) : Array Expr :=
  let e := e.consumeMData
  let conn := [``and, ``or, ``not, ``Bool.xor, ``Bool.and, ``Bool.or, ``Bool.not, ``bne]
  if conn.any (e.isAppOf ·) then
    e.getAppArgs.foldl (fun acc a => collectLeaves a acc) acc
  else if e.isConstOf ``Bool.true || e.isConstOf ``Bool.false || acc.contains e then acc
  else acc.push e

/-- Propositions `P` of subterms `decide P`. -/
partial def collectDecides (e : Expr) (acc : Array Expr) : Array Expr :=
  let acc := if e.isAppOfArity ``Decidable.decide 2 && (collectBits e.appFn!.appArg! #[]).isEmpty then
      let p := e.appFn!.appArg!
      if acc.contains p then acc else acc.push p
    else acc
  match e with
  | .app f a => collectDecides a (collectDecides f acc)
  | .mdata _ b => collectDecides b acc
  | _ => acc

/-- Case-split on the first `decide P` left in the goal, repeatedly. -/
partial def splitDecides : TacticM Unit := do
  let goals ← getGoals
  let mut out := #[]
  for g in goals do
    if ← g.isAssigned then continue
    setGoals [g]
    let t ← instantiateMVars (← g.getType)
    let ps := collectDecides t #[]
    if h : ps.size > 0 then
      let p := ps[0]
      let ps ← Term.exprToSyntax p
      let h := mkIdent (← mkFreshUserName `hsplit)
      evalTactic (← `(tactic| by_cases $h:ident : $ps))
      let [gpos, gneg] ← getGoals | throwError "split_decides: by_cases"
      setGoals [gpos]
      evalTactic (← `(tactic| simp only [decide_eq_true $h:ident, Bool.true_and, Bool.and_true,
        Bool.false_and, Bool.and_false, Bool.or_false, Bool.false_or, Bool.or_true, Bool.true_or,
        Bool.xor_false, Bool.false_xor, Bool.not_true, Bool.not_false]))
      let r1 ← getGoals
      setGoals [gneg]
      evalTactic (← `(tactic| simp only [decide_eq_false $h:ident, Bool.true_and, Bool.and_true,
        Bool.false_and, Bool.and_false, Bool.or_false, Bool.false_or, Bool.or_true, Bool.true_or,
        Bool.xor_false, Bool.false_xor, Bool.not_true, Bool.not_false]))
      setGoals (r1 ++ (← getGoals))
      evalTactic (← `(tactic| all_goals try (exfalso; omega)))
      splitDecides
      out := out ++ (← getGoals)
    else
      out := out.push g
  setGoals out.toList

elab "split_decides" : tactic => splitDecides

/-- Identify positions equal by `omega`, then decide the Boolean identity. -/
elab "unify_bits" : tactic => do
  let g ← getMainGoal
  g.withContext do
    let t ← instantiateMVars (← g.getType)
    let bits := collectBits t #[]
    let poss := bits.map (·.appArg!)
    -- rewrite later positions into earlier ones when omega proves them equal
    let mut done : Array Nat := #[]
    for i in [0:poss.size] do
      for j in [i+1:poss.size] do
        if done.contains j then continue
        let a := poss[i]!
        let b := poss[j]!
        if a == b then continue
        let mv ← mkFreshExprMVar (← mkEq b a)
        let ok ← try
            let rest ← Tactic.run mv.mvarId! (evalTactic (← `(tactic| omega)))
            pure rest.isEmpty
          catch _ => pure false
        if ok then
          let pf ← Term.exprToSyntax (← instantiateMVars mv)
          try evalTactic (← `(tactic| rw [$pf:term])) catch _ => pure ()
        if ok then done := done.push j
  if (← getGoals).isEmpty then return
  let g ← getMainGoal
  g.withContext do
    let t ← instantiateMVars (← g.getType)
    let some (_, lhs, rhs) := t.eq? | throwError "unify_bits: not an equation"
    let bits := collectLeaves rhs (collectLeaves lhs #[])
    let args := bits.map fun e => ({ expr := e } : GeneralizeArg)
    let (fvars, g') ← g.generalize args
    let (_, g'') ← g'.revert fvars
    setGoals [g'']
    evalTactic (← `(tactic| decide))

end Concrete.Sha3Spec.Tactic
