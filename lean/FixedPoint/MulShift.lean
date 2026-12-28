/-
  FixedPoint/MulShift.lean

  Composition of the exact 96x96 -> 192-bit limb multiply model
  `mul96Model` with the exact `u192_shr_rn96_ct` model, for both
  rounding configurations.
-/

import FixedPoint.ShrRn96Exact

namespace FixedPoint

/-- Exact multiply-then-shift path for the ties-to-even configuration. -/
theorem u192MulShrRn96Ct_eq (a0 a1 a2 b0 b1 b2 n : Nat)
    (ha0 : a0 < limbBase) (ha1 : a1 < limbBase) (ha2 : a2 < limbBase)
    (hb0 : b0 < limbBase) (hb1 : b1 < limbBase) (hb2 : b2 < limbBase)
    (hn63 : 63 ≤ n) (hn110 : n ≤ 110) :
    u192ShrRn96Ct
      (row0Of a0 b0 b1 b2).q0
      (row1Of a0 a1 b0 b1 b2).q0
      (row2Of a0 a1 a2 b0 b1 b2).q0
      (row2Of a0 a1 a2 b0 b1 b2).q1
      (row2Of a0 a1 a2 b0 b1 b2).q2
      (row2Of a0 a1 a2 b0 b1 b2).carry n =
      splitLow96 (Int.toNat (roundShiftEven n
        (((a0 + a1 * limbBase + a2 * limbBase ^ 2) *
          (b0 + b1 * limbBase + b2 * limbBase ^ 2) : Nat) : Int))) := by
  have hb := mul96Model_bounds a0 a1 a2 b0 b1 b2 ha0 ha1 ha2 hb0 hb1 hb2
  have hshift := u192ShrRn96Ct_roundShiftEven
    (row0Of a0 b0 b1 b2).q0
    (row1Of a0 a1 b0 b1 b2).q0
    (row2Of a0 a1 a2 b0 b1 b2).q0
    (row2Of a0 a1 a2 b0 b1 b2).q1
    (row2Of a0 a1 a2 b0 b1 b2).q2
    (row2Of a0 a1 a2 b0 b1 b2).carry n
    hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1 hb.2.2.2.2.1 hb.2.2.2.2.2 hn63 hn110
  rw [hshift]
  have hval : limbVal
      [(row0Of a0 b0 b1 b2).q0, (row1Of a0 a1 b0 b1 b2).q0,
        (row2Of a0 a1 a2 b0 b1 b2).q0, (row2Of a0 a1 a2 b0 b1 b2).q1,
        (row2Of a0 a1 a2 b0 b1 b2).q2,
        (row2Of a0 a1 a2 b0 b1 b2).carry] =
      (a0 + a1 * limbBase + a2 * limbBase ^ 2) *
        (b0 + b1 * limbBase + b2 * limbBase ^ 2) := by
    simpa [mul96Model] using mul96_value_explicit a0 a1 a2 b0 b1 b2
  rw [hval]

/-- Exact multiply-then-shift path for the ties-up configuration. -/
theorem u192MulShrRn96CtTiesUp_eq (a0 a1 a2 b0 b1 b2 n : Nat)
    (ha0 : a0 < limbBase) (ha1 : a1 < limbBase) (ha2 : a2 < limbBase)
    (hb0 : b0 < limbBase) (hb1 : b1 < limbBase) (hb2 : b2 < limbBase)
    (hn63 : 63 ≤ n) (hn110 : n ≤ 110) :
    u192ShrRn96CtTiesUp
      (row0Of a0 b0 b1 b2).q0
      (row1Of a0 a1 b0 b1 b2).q0
      (row2Of a0 a1 a2 b0 b1 b2).q0
      (row2Of a0 a1 a2 b0 b1 b2).q1
      (row2Of a0 a1 a2 b0 b1 b2).q2
      (row2Of a0 a1 a2 b0 b1 b2).carry n =
      splitLow96 (roundShiftUp n
        ((a0 + a1 * limbBase + a2 * limbBase ^ 2) *
          (b0 + b1 * limbBase + b2 * limbBase ^ 2))) := by
  have hb := mul96Model_bounds a0 a1 a2 b0 b1 b2 ha0 ha1 ha2 hb0 hb1 hb2
  have hshift := u192ShrRn96CtTiesUp_roundShiftUp
    (row0Of a0 b0 b1 b2).q0
    (row1Of a0 a1 b0 b1 b2).q0
    (row2Of a0 a1 a2 b0 b1 b2).q0
    (row2Of a0 a1 a2 b0 b1 b2).q1
    (row2Of a0 a1 a2 b0 b1 b2).q2
    (row2Of a0 a1 a2 b0 b1 b2).carry n
    hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1 hb.2.2.2.2.1 hb.2.2.2.2.2 hn63 hn110
  rw [hshift]
  have hval : limbVal
      [(row0Of a0 b0 b1 b2).q0, (row1Of a0 a1 b0 b1 b2).q0,
        (row2Of a0 a1 a2 b0 b1 b2).q0, (row2Of a0 a1 a2 b0 b1 b2).q1,
        (row2Of a0 a1 a2 b0 b1 b2).q2,
        (row2Of a0 a1 a2 b0 b1 b2).carry] =
      (a0 + a1 * limbBase + a2 * limbBase ^ 2) *
        (b0 + b1 * limbBase + b2 * limbBase ^ 2) := by
    simpa [mul96Model] using mul96_value_explicit a0 a1 a2 b0 b1 b2
  rw [hval]

end FixedPoint
