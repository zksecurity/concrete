import ConcreteTest.Limits

/-!
# Stated claims

A stated claim `Q ∧ ConcreteTree t D` writes the tree `t` in the claim, so the proof need not
write it out. `#check_claim` accepts it with `D` a numeral, the verifier's claim and the standard
axioms, and refuses one whose `ConcreteTree` is not about the claim's digest.
-/

namespace ConcreteTest.Stated

open Lean Concrete

/-- The leaf of `1000003` holds a proper factor, with digest `D`. -/
def FactorStated (D : Nat) : Prop := HasFactor 1000003 ∧ ConcreteTree (num 1000003) D

theorem factor : FactorStated
    0x6bfffb31ef813dd63c7e116f2cf987e5cd3955d9f7845d32b62050f221f12dc2 :=
  ⟨by unfold HasFactor; decide, factor_digest⟩

/-- info: accepted: `ConcreteTest.Stated.factor` commits to 0x6bfffb31ef813dd63c7e116f2cf987e5cd3955d9f7845d32b62050f221f12dc2; the tree is
  num 1000003 -/
#guard_msgs in
#check_claim factor : FactorStated

/-- error: `ConcreteTest.Stated.factor` does not prove the expected claim:
  FactorStated 48849754484521227280643940396817176801944237178889311435921431833814081023426 -/
#guard_msgs in
#check_claim factor : FactorClaim

/-- A digest that is not a numeral is refused. -/
theorem symbolic : FactorStated
    (0x6bfffb31ef813dd63c7e116f2cf987e5cd3955d9f7845d32b62050f221f12dc2 + 0) :=
  factor

/-- error: the digest in `ConcreteTest.Stated.symbolic` is not a numeral:
  48849754484521227280643940396817176801944237178889311435921431833814081023426 + 0 -/
#guard_msgs in
#check_claim symbolic : FactorStated

/-- The digest in `ConcreteTree` is fixed, not the claim's: `Fixed D` holds for every `D`. -/
def Fixed (_D : Nat) : Prop :=
  True ∧ ConcreteTree (num 1000003)
    0x6bfffb31ef813dd63c7e116f2cf987e5cd3955d9f7845d32b62050f221f12dc2

theorem fixed : Fixed 5 := ⟨trivial, factor_digest⟩

/-- error: the claim is not `Q ∧ ConcreteTree t D`:
  True ∧ ConcreteTree (num 1000003) 48849754484521227280643940396817176801944237178889311435921431833814081023426 -/
#guard_msgs in
#check_claim fixed : Fixed

/-- The digest in `ConcreteTree` is another term than the claim's numeral. -/
def Shifted (D : Nat) : Prop := True ∧ ConcreteTree (num 1000003) (D + 0)

theorem shifted : Shifted
    0x6bfffb31ef813dd63c7e116f2cf987e5cd3955d9f7845d32b62050f221f12dc2 :=
  ⟨trivial, factor_digest⟩

/-- error: the claim is not `Q ∧ ConcreteTree t D`:
  True ∧ ConcreteTree (num 1000003) (48849754484521227280643940396817176801944237178889311435921431833814081023426 + 0) -/
#guard_msgs in
#check_claim shifted : Shifted

-- An existential claim is checked as one, so its witness must be written out.
/-- error: `ConcreteTest.Limits.least`: the proof is not `Exists.intro` with the witness written out -/
#guard_msgs in
#check_claim Limits.least : Limits.LeastClaim

-- A proof that uses another axiom is refused. The axiom is added and removed here, so the
-- library's axiom audit does not see it.
run_meta do
  let env ← getEnv
  let ty := mkApp (mkConst ``FactorStated)
    (mkNatLit 0x6bfffb31ef813dd63c7e116f2cf987e5cd3955d9f7845d32b62050f221f12dc2)
  let cheat := `ConcreteTest.Stated.cheat
  addDecl <| .axiomDecl { name := cheat, levelParams := [], type := ty, isUnsafe := false }
  addDecl <| .thmDecl
    { name := `ConcreteTest.Stated.cheated, levelParams := [], type := ty, value := mkConst cheat }
  let msg ← try
      discard <| Concrete.Check.checkStated `ConcreteTest.Stated.cheated (mkConst ``FactorStated)
      pure "accepted"
    catch e => e.toMessageData.toString
  setEnv env
  unless msg == "`ConcreteTest.Stated.cheated` depends on the axiom `ConcreteTest.Stated.cheat`" do
    throwError "unexpected: {msg}"

/-! ## A tree named by `Classical.choose`

The least number whose leaf has the factor's digest, chosen classically: nobody computes it. The
existential claim with this witness is refused (`Limits.least`); the stated claim naming it is
accepted. That is sound: with `D` a numeral, `ConcreteTree t D` includes `Typical D`, which is
proved only by computing SHA3 of a tree equal to `t`, here `num 1000003`, unless SHA3 has a
collision. So the tree was computed whatever term names it, and barring collisions `t` is that
tree. What the verifier learns is `D`; reading `t` back needs it written out, as an existential
claim does. -/

/-- The least number whose leaf has the factor's digest. -/
noncomputable def leastFactor : Nat :=
  Classical.choose (Limits.exists_least (P := fun y => ConcreteTree (num y)
    0x6bfffb31ef813dd63c7e116f2cf987e5cd3955d9f7845d32b62050f221f12dc2) ⟨1000003, factor_digest⟩)

def LeastStated (D : Nat) : Prop := True ∧ ConcreteTree (num leastFactor) D

theorem least : LeastStated
    0x6bfffb31ef813dd63c7e116f2cf987e5cd3955d9f7845d32b62050f221f12dc2 :=
  ⟨trivial, (Classical.choose_spec (Limits.exists_least (P := fun y => ConcreteTree (num y)
    0x6bfffb31ef813dd63c7e116f2cf987e5cd3955d9f7845d32b62050f221f12dc2)
    ⟨1000003, factor_digest⟩)).1⟩

/-- info: accepted: `ConcreteTest.Stated.least` commits to 0x6bfffb31ef813dd63c7e116f2cf987e5cd3955d9f7845d32b62050f221f12dc2; the tree is
  num leastFactor -/
#guard_msgs in
#check_claim least : LeastStated

end ConcreteTest.Stated
