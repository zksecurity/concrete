import Concrete.Sha3Spec.RhoPi

/-! # ρ and π, lane by lane -/

set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

namespace Concrete.Sha3Spec

open Wychelean Wychelean.Permutations.Keccak

theorem rhoPi_20 (s z : Nat) (hz : z < 64) :
    (rhoPiS s).testBit (25 * z + 2) = s.testBit (25 * ((z + 21) % 64) + 12) := by
  rhopi_lane s

theorem rhoPi_21 (s z : Nat) (hz : z < 64) :
    (rhoPiS s).testBit (25 * z + 7) = s.testBit (25 * ((z + 61) % 64) + 10) := by
  rhopi_lane s

theorem rhoPi_22 (s z : Nat) (hz : z < 64) :
    (rhoPiS s).testBit (25 * z + 12) = s.testBit (25 * ((z + 39) % 64) + 13) := by
  rhopi_lane s

theorem rhoPi_23 (s z : Nat) (hz : z < 64) :
    (rhoPiS s).testBit (25 * z + 17) = s.testBit (25 * ((z + 54) % 64) + 11) := by
  rhopi_lane s

theorem rhoPi_24 (s z : Nat) (hz : z < 64) :
    (rhoPiS s).testBit (25 * z + 22) = s.testBit (25 * ((z + 25) % 64) + 14) := by
  rhopi_lane s

theorem rhoPi_30 (s z : Nat) (hz : z < 64) :
    (rhoPiS s).testBit (25 * z + 3) = s.testBit (25 * ((z + 43) % 64) + 18) := by
  rhopi_lane s

theorem rhoPi_31 (s z : Nat) (hz : z < 64) :
    (rhoPiS s).testBit (25 * z + 8) = s.testBit (25 * ((z + 19) % 64) + 16) := by
  rhopi_lane s

theorem rhoPi_32 (s z : Nat) (hz : z < 64) :
    (rhoPiS s).testBit (25 * z + 13) = s.testBit (25 * ((z + 56) % 64) + 19) := by
  rhopi_lane s

theorem rhoPi_33 (s z : Nat) (hz : z < 64) :
    (rhoPiS s).testBit (25 * z + 18) = s.testBit (25 * ((z + 49) % 64) + 17) := by
  rhopi_lane s

theorem rhoPi_34 (s z : Nat) (hz : z < 64) :
    (rhoPiS s).testBit (25 * z + 23) = s.testBit (25 * ((z + 23) % 64) + 15) := by
  rhopi_lane s

end Concrete.Sha3Spec
