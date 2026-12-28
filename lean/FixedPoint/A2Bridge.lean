/-
  FixedPoint/A2Bridge.lean

  A2 compiled sqrt final-stage bridge: the C `fpr_sqrt` tail computes
  `u192_mul96(prod, sx, y)` then `u192_shr_rn96_ct(d, prod, sh)`.
  This file connects that exact multiply+shift pair to the mathematical
  rounded product for both rounding configurations.
-/

import FixedPoint.MulShift
import FixedPoint.Contracts
import FixedPoint.SqrtCore

namespace FixedPoint

/-- Mathematical model of the final `fpr_sqrt` multiply-and-shift stage
    (ties-to-even). -/
def fprSqrtPostModel (sx y : Nat) (sh : Nat) : Int :=
  roundShiftEven sh ((sx * y : Nat) : Int)

/-- Ties-up model of the same final stage. -/
def fprSqrtPostModelTiesUp (sx y : Nat) (sh : Nat) : Int :=
  ((roundShiftUp sh (sx * y) : Nat) : Int)

theorem fprSqrt_post_u192_eq (sx0 sx1 sx2 y0 y1 y2 sh : Nat)
    (hsx0 : sx0 < limbBase) (hsx1 : sx1 < limbBase) (hsx2 : sx2 < limbBase)
    (hy0 : y0 < limbBase) (hy1 : y1 < limbBase) (hy2 : y2 < limbBase)
    (hsh63 : 63 ≤ sh) (hsh110 : sh ≤ 110) :
    u192ShrRn96Ct
      (row0Of sx0 y0 y1 y2).q0
      (row1Of sx0 sx1 y0 y1 y2).q0
      (row2Of sx0 sx1 sx2 y0 y1 y2).q0
      (row2Of sx0 sx1 sx2 y0 y1 y2).q1
      (row2Of sx0 sx1 sx2 y0 y1 y2).q2
      (row2Of sx0 sx1 sx2 y0 y1 y2).carry sh =
      splitLow96 (Int.toNat (fprSqrtPostModel
        (sx0 + sx1 * limbBase + sx2 * limbBase ^ 2)
        (y0 + y1 * limbBase + y2 * limbBase ^ 2) sh)) := by
  dsimp [fprSqrtPostModel]
  exact u192MulShrRn96Ct_eq sx0 sx1 sx2 y0 y1 y2 sh
    hsx0 hsx1 hsx2 hy0 hy1 hy2 hsh63 hsh110

theorem fprSqrt_post_u192_tiesUp_eq (sx0 sx1 sx2 y0 y1 y2 sh : Nat)
    (hsx0 : sx0 < limbBase) (hsx1 : sx1 < limbBase) (hsx2 : sx2 < limbBase)
    (hy0 : y0 < limbBase) (hy1 : y1 < limbBase) (hy2 : y2 < limbBase)
    (hsh63 : 63 ≤ sh) (hsh110 : sh ≤ 110) :
    u192ShrRn96CtTiesUp
      (row0Of sx0 y0 y1 y2).q0
      (row1Of sx0 sx1 y0 y1 y2).q0
      (row2Of sx0 sx1 sx2 y0 y1 y2).q0
      (row2Of sx0 sx1 sx2 y0 y1 y2).q1
      (row2Of sx0 sx1 sx2 y0 y1 y2).q2
      (row2Of sx0 sx1 sx2 y0 y1 y2).carry sh =
      splitLow96 (Int.toNat (fprSqrtPostModelTiesUp
        (sx0 + sx1 * limbBase + sx2 * limbBase ^ 2)
        (y0 + y1 * limbBase + y2 * limbBase ^ 2) sh)) := by
  dsimp [fprSqrtPostModelTiesUp]
  exact u192MulShrRn96CtTiesUp_eq sx0 sx1 sx2 y0 y1 y2 sh
    hsx0 hsx1 hsx2 hy0 hy1 hy2 hsh63 hsh110

end FixedPoint
