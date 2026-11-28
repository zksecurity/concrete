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
claim below is proved from `2 ^ 300 + 12345`, but its witness is the least number with that
digest, which nobody knows. The kernel accepts it; the check refuses it, as the witness is not
written. -/

theorem exists_least {P : Nat → Prop} (h : ∃ n, P n) : ∃ m, P m ∧ ∀ y, P y → m ≤ y := by
  obtain ⟨n, hn⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hlt : ∃ y, y < n ∧ P y
    · obtain ⟨y, hy, hpy⟩ := hlt
      exact ih y hy hpy
    · exact ⟨n, hn, fun y hy => Nat.le_of_not_lt fun h => hlt ⟨y, h, hy⟩⟩

def LeastClaim (D : Nat) : Prop := ∃ m, (∀ y, ConcreteNat y D → m ≤ y) ∧ ConcreteNat m D

theorem least : LeastClaim
    67429889897984932229907236798772346361021034223543145448016477608145668069808 :=
  have ⟨m, h, hl⟩ := exists_least ⟨2 ^ 300 + 12345, by decide +kernel⟩
  ⟨m, hl, h⟩

/-- error: `ConcreteTest.Limits.least`: the proof is not `Exists.intro` with the witness written out -/
#guard_msgs in
#check_claim least : LeastClaim

/-! ## Reusing a claim

A new claim about the factor, proved from `factor` without naming the factor, is refused. Proved
with the factor written, it is accepted: the witness of an accepted claim is public, so anyone
can restate it, and the digest is not evidence of who first computed it. -/

def NontrivialClaim : Nat → Prop := ClaimNat (fun n => 1 < n)

theorem reuse : NontrivialClaim
    25882247542220463630622755675140761843051357254717402168318829457893460797409 := by
  obtain ⟨n, hn, hd⟩ := factor
  exact ⟨n, hn.1, hd⟩

/-- error: `ConcreteTest.Limits.reuse`: the proof is not `Exists.intro` with the witness written out -/
#guard_msgs in
#check_claim reuse : NontrivialClaim

theorem restated : NontrivialClaim
    25882247542220463630622755675140761843051357254717402168318829457893460797409 :=
  ⟨1000003, by decide, factor_digest⟩

/-- info: accepted: `ConcreteTest.Limits.restated` commits to 25882247542220463630622755675140761843051357254717402168318829457893460797409 (SHA3-256 e1e717595d97e2731d988d8292df215908c807e93de84c050df1adc53dd53839); witness 1000003 -/
#guard_msgs in
#check_claim restated : NontrivialClaim

/-! ## Shared subtrees

A claim that names its tree is not existential, so no witness is read: the tree is in the
claim. This one has `2 ^ 40` leaves and its digest takes 41 hash evaluations, since both children
of every node are the same tree. -/

def doubleTree : Nat → Tree
  | 0 => .leaf []
  | n + 1 => .node [doubleTree n, doubleTree n]

def root : Nat → Nat
  | 0 => (Tree.leaf []).digest
  | n + 1 => let d := root n; nodeDigest [d, d]

theorem root_spec (n : Nat) : ConcreteTree (doubleTree n) (root n) := by
  induction n with
  | zero => rfl
  | succ n ih => exact ConcreteTree.node (.cons ih (.cons ih .nil)) rfl

def SharedClaim (D : Nat) : Prop := ConcreteTree (doubleTree 40) D

theorem shared : SharedClaim
    42582268973898160267595871300891716990546286417394019966530574457494927894273 := by
  have h : root 40 =
      42582268973898160267595871300891716990546286417394019966530574457494927894273 := by
    decide +kernel
  exact h ▸ root_spec 40

/-- info: accepted: `ConcreteTest.Limits.shared` commits to 42582268973898160267595871300891716990546286417394019966530574457494927894273 (SHA3-256 01e7842be100510727ad4649acfa27e1db29c71006c57bac56c9d0e1cbb5245e) -/
#guard_msgs in
#check_claim shared : SharedClaim

end ConcreteTest.Limits
