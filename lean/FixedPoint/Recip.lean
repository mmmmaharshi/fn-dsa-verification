/-
  FixedPoint/Recip.lean

  Operation contract for one fixed-point Newton reciprocal step:
      y' = y * (2 - x * y)
  evaluated in raw Q*.64 integers with one rounding per multiply.  This is
  the width-independence model used by the reciprocal kernels; the
  certifying analyzer records the corresponding range envelopes.
-/

import FixedPoint.Basic
import FixedPoint.Ops

namespace FixedPoint

/-- Raw Q*.64 constant 2. -/
def twoRaw : Int := 2 * pow2 64

/-- One Newton reciprocal step in raw Q*.64 integers. -/
def newtonRecipStep (x y : Int) : Int :=
  mulQ 64 y (twoRaw - mulQ 64 x y)

/-- If the inner product, residual and output are representable in two
    signed widths, the wrapped Newton-reciprocal step returns the same
    integer in both widths. -/
theorem newtonRecipStep_width_independent {w1 w2 : Nat} {x y : Int}
    (h1 : 1 ≤ w1) (h2 : 1 ≤ w2)
    (_hmid1 : Representable w1 (twoRaw - mulQ 64 x y))
    (_hmid2 : Representable w2 (twoRaw - mulQ 64 x y))
    (hout1 : Representable w1 (mulQ 64 y (twoRaw - mulQ 64 x y)))
    (hout2 : Representable w2 (mulQ 64 y (twoRaw - mulQ 64 x y))) :
    toSigned w1 (newtonRecipStep x y) =
      toSigned w2 (newtonRecipStep x y) := by
  exact toSigned_width_independent h1 h2 hout1 hout2

end FixedPoint
