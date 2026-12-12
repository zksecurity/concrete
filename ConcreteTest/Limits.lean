import ConcreteTest.Basic

/-!
# What the check accepts and refuses

An existential claim is accepted only with its witness written in the proof. Each case below
records what that does and does not give.
-/

namespace ConcreteTest.Limits

open Concrete

/-! ## A property that refers to hashing

The least number with digest `D` exists as soon as one number with digest `D` is known. The
claim below is proved from `1000003`, but its witness is the least number with that digest,
which nobody knows. The kernel accepts it; the check refuses it, as the witness is not written. -/

theorem exists_least {P : Nat → Prop} (h : ∃ n, P n) : ∃ m, P m ∧ ∀ y, P y → m ≤ y := by
  obtain ⟨n, hn⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hlt : ∃ y, y < n ∧ P y
    · obtain ⟨y, hy, hpy⟩ := hlt
      exact ih y hy hpy
    · exact ⟨n, hn, fun y hy => Nat.le_of_not_lt fun h => hlt ⟨y, h, hy⟩⟩

def LeastClaim (D : Nat) : Prop :=
  ∃ t, (∃ m, t = num m ∧ ∀ y, ConcreteTree (num y) D → m ≤ y) ∧ ConcreteTree t D

theorem least : LeastClaim
    0x6bfffb31ef813dd63c7e116f2cf987e5cd3955d9f7845d32b62050f221f12dc2 :=
  have ⟨m, h, hl⟩ := exists_least ⟨1000003, factor_digest⟩
  ⟨num m, ⟨m, rfl, hl⟩, h⟩

/-- error: `ConcreteTest.Limits.least`: the proof is not `Exists.intro` with the witness written out -/
#guard_msgs in
#check_claim least : LeastClaim

/-! ## Reusing a claim

A new claim about the factor, proved from `factor` without naming the factor, is refused. Proved
with the factor written, it is accepted: the witness of an accepted claim is public, so anyone
can restate it, and the digest is not evidence of who first computed it. -/

def NontrivialClaim (D : Nat) : Prop :=
  ∃ t, (∃ m, t = num m ∧ m < 2 ^ 32 ∧ 1 < m) ∧ ConcreteTree t D

theorem reuse : NontrivialClaim
    0x6bfffb31ef813dd63c7e116f2cf987e5cd3955d9f7845d32b62050f221f12dc2 := by
  obtain ⟨t, ⟨m, rfl, hm⟩, hd⟩ := factor
  exact ⟨num m, ⟨m, rfl, hm.1, hm.2.1⟩, hd⟩

/-- error: `ConcreteTest.Limits.reuse`: the proof is not `Exists.intro` with the witness written out -/
#guard_msgs in
#check_claim reuse : NontrivialClaim

theorem restated : NontrivialClaim
    0x6bfffb31ef813dd63c7e116f2cf987e5cd3955d9f7845d32b62050f221f12dc2 :=
  ⟨witness% num 1000003, ⟨1000003, rfl, by decide, by decide⟩, factor_digest⟩

/-- info: accepted: `ConcreteTest.Limits.restated` commits to 0x6bfffb31ef813dd63c7e116f2cf987e5cd3955d9f7845d32b62050f221f12dc2; witness of 1 distinct nodes, 1 leaves -/
#guard_msgs in
#check_claim restated : NontrivialClaim

end ConcreteTest.Limits
