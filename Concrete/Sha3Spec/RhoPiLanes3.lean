import Concrete.Sha3Spec.RhoPiLanes1
import Concrete.Sha3Spec.RhoPiLanes2

/-! # ρ and π, lane by lane -/

set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

namespace Concrete.Sha3Spec

open Wychelean Wychelean.Permutations.Keccak

theorem rhoPi_40 (s z : Nat) (hz : z < 64) :
    (rhoPiS s).testBit (25 * z + 4) = s.testBit (25 * ((z + 50) % 64) + 24) := by
  rhopi_lane s

theorem rhoPi_41 (s z : Nat) (hz : z < 64) :
    (rhoPiS s).testBit (25 * z + 9) = s.testBit (25 * ((z + 3) % 64) + 22) := by
  rhopi_lane s

theorem rhoPi_42 (s z : Nat) (hz : z < 64) :
    (rhoPiS s).testBit (25 * z + 14) = s.testBit (25 * ((z + 46) % 64) + 20) := by
  rhopi_lane s

theorem rhoPi_43 (s z : Nat) (hz : z < 64) :
    (rhoPiS s).testBit (25 * z + 19) = s.testBit (25 * ((z + 8) % 64) + 23) := by
  rhopi_lane s

theorem rhoPi_44 (s z : Nat) (hz : z < 64) :
    (rhoPiS s).testBit (25 * z + 24) = s.testBit (25 * ((z + 62) % 64) + 21) := by
  rhopi_lane s

theorem unpack_rhoPi (s : Nat) : unpack (rhoPiS s) = π (ρ (unpack s)) := by
  apply Vector.ext; intro x hx; apply Vector.ext; intro y hy
  apply BitVec.eq_of_getLsbD_eq; intro z hz
  change z < 64 at hz
  rw [getLsbD_unpack _ _ _ _ hx hy, rhopi_get _ _ _ hx hy, getLsbD_rotateLeft64, getLsbD_unpack]
  interval_cases x <;> interval_cases y <;> bits_simp <;>
    simp only [off00, off01, off02, off03, off04, off10, off11, off12, off13, off14, off20, off21,
      off22, off23, off24, off30, off31, off32, off33, off34, off40, off41, off42, off43, off44] <;>
    bits_simp <;>
    simp only [rhoPi_00, rhoPi_01, rhoPi_02, rhoPi_03, rhoPi_04, rhoPi_10, rhoPi_11, rhoPi_12,
      rhoPi_13, rhoPi_14, rhoPi_20, rhoPi_21, rhoPi_22, rhoPi_23, rhoPi_24, rhoPi_30, rhoPi_31,
      rhoPi_32, rhoPi_33, rhoPi_34, rhoPi_40, rhoPi_41, rhoPi_42, rhoPi_43, rhoPi_44, hz] <;>
    unify_bits

end Concrete.Sha3Spec
