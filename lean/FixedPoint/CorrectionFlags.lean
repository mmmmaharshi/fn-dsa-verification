/-
  FixedPoint/CorrectionFlags.lean

  First limb-independent step of the compiled `fpr_inv` correction loop:
  the two comparison flags `up` and `dn` and the C signed byte update
  `b = up - dn` agree with the exact `fprInvCorrection` branch function.
-/

import FixedPoint.InvCorrection

namespace FixedPoint

/-- Compiled `up` flag: borrow of `(2Q + x) - 2^129`. -/
def corrUpFlag (x d : Int) : Int :=
  if 2 * (x * d) + x < pow2 129 then 1 else 0

/-- Compiled `dn` flag: borrow of `2^129 - (2Q - x)`. -/
def corrDnFlag (x d : Int) : Int :=
  if pow2 129 < 2 * (x * d) - x then 1 else 0

/-- Compiled update `d <- d + (up - dn)` (as an integer on the raw word). -/
def corrCompiledUpdate (x d : Int) : Int :=
  d + corrUpFlag x d - corrDnFlag x d

theorem corrCompiledUpdate_eq_fprInvCorrection {x d : Int} (hx : 0 < x) :
    corrCompiledUpdate x d = fprInvCorrection x d := by
  dsimp [corrCompiledUpdate, corrUpFlag, corrDnFlag, fprInvCorrection]
  by_cases hlt : 2 * (x * d) + x < pow2 129
  · have hnot : ¬ pow2 129 < 2 * (x * d) - x := by omega
    rw [if_pos hlt, if_neg hnot, if_pos hlt]
    omega
  · rw [if_neg hlt]
    by_cases hgt : pow2 129 < 2 * (x * d) - x
    · rw [if_pos hgt]
      have hup0 : ¬ (2 * (x * d) + x < pow2 129) := hlt
      rw [if_neg hup0, if_pos hgt]
      omega
    · rw [if_neg hgt]
      have hup0 : ¬ (2 * (x * d) + x < pow2 129) := hlt
      have hdn0 : ¬ (pow2 129 < 2 * (x * d) - x) := hgt
      rw [if_neg hup0, if_neg hdn0]
      omega

end FixedPoint
