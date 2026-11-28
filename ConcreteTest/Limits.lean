import ConcreteTest.Basic

/-!
# What an accepted claim does not show

Each theorem here passes the check. They record the limits of the guarantee: every distinct
hash input of the witness was evaluated in some build, for a claim whose property does not
refer to hashing.
-/

namespace ConcreteTest.Limits

open Concrete

/-! ## A property that refers to hashing

The least number with digest `D` exists as soon as one number with digest `D` is known. The
claim below is proved from `2 ^ 300 + 12345`, but its witness is the least number with that
digest, which almost certainly differs and which nobody knows: finding it would give a SHA3-256
collision. Claims of the form `ClaimNat P` with `P` free of hashing avoid this. -/

theorem exists_least {P : Nat → Prop} (h : ∃ n, P n) : ∃ m, P m ∧ ∀ y, P y → m ≤ y := by
  obtain ⟨n, hn⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hlt : ∃ y, y < n ∧ P y
    · obtain ⟨y, hy, hpy⟩ := hlt
      exact ih y hy hpy
    · exact ⟨n, hn, fun y hy => Nat.le_of_not_lt fun h => hlt ⟨y, h, hy⟩⟩

def LeastClaim (D : Nat) : Prop := ∃ m, ConcreteNat m D ∧ ∀ y, ConcreteNat y D → m ≤ y

theorem least : LeastClaim
    67429889897984932229907236798772346361021034223543145448016477608145668069808 :=
  exists_least ⟨2 ^ 300 + 12345, by decide +kernel⟩

/-- info: accepted: `ConcreteTest.Limits.least` commits to 67429889897984932229907236798772346361021034223543145448016477608145668069808 (SHA3-256 b0d9a00f8e6cc967a727bfc57599afd92888b17085c6dd3687b1707f17f71395) -/
#guard_msgs in
#check_claim least : LeastClaim

/-! ## Reusing a claim

A new claim about the factor, proved from `factor` without hashing anything. The factor was
evaluated, but in the proof of `factor`. -/

def NontrivialClaim : Nat → Prop := ClaimNat (fun n => 1 < n)

theorem reuse : NontrivialClaim
    25882247542220463630622755675140761843051357254717402168318829457893460797409 := by
  obtain ⟨n, hn, hd⟩ := factor
  exact ⟨n, hn.1, hd⟩

/-- info: accepted: `ConcreteTest.Limits.reuse` commits to 25882247542220463630622755675140761843051357254717402168318829457893460797409 (SHA3-256 e1e717595d97e2731d988d8292df215908c807e93de84c050df1adc53dd53839) -/
#guard_msgs in
#check_claim reuse : NontrivialClaim

/-! ## Shared subtrees

A tree with `2 ^ 40` leaves whose digest takes 41 hash evaluations, since both children of
every node are the same tree. Every distinct hash input was evaluated; the expanded tree was
not. -/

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
