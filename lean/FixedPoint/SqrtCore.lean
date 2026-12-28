/-
  FixedPoint/SqrtCore.lean

  Algebraic core identity for the reciprocal-square-root Newton kernel
  used by the compiled sqrt path:
      y' = y * (3 - m*y^2) / 2.
  In integer-scaled form, with `t = m*y^2` and `num = y*(3-t)`:
      4 - m*num^2 = (1 - t)^2 * (4 - t).
  This is the A2 analogue of the A1 Newton residual-square identity.
-/

import FixedPoint.Basic
import FixedPoint.Ops

namespace FixedPoint

theorem rsqrt_polynomial_identity (t : Int) :
    4 - t * (3 - t) * (3 - t) = (1 - t) * (1 - t) * (4 - t) := by
  have h3 : t * (t * 3) = 3 * (t * t) := by
    rw [Int.mul_comm t 3, Int.mul_left_comm t 3 t]
  have h4 : t * (t * 4) = 4 * (t * t) := by
    rw [Int.mul_comm t 4, Int.mul_left_comm t 4 t]
  have hrel : 2 * (t * (t * 3)) = t * (t * 4) + 2 * (t * t) := by
    rw [h3, h4]; omega
  simp [Int.mul_sub, Int.sub_mul, Int.add_mul,
    Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] at ⊢
  omega

/-- Integer-scaled reciprocal-square-root Newton residual identity. -/
theorem rsqrtNewton_residual_identity (m y : Int) :
    4 - m * (y * (3 - m * y * y)) * (y * (3 - m * y * y)) =
      (1 - m * y * y) * (1 - m * y * y) * (4 - m * y * y) := by
  have hsq : m * (y * (3 - m * y * y)) * (y * (3 - m * y * y)) =
      (m * y * y) * (3 - m * y * y) * (3 - m * y * y) := by
    simp [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  rw [hsq]
  exact rsqrt_polynomial_identity (m * y * y)

/-- On the range `0 <= m*y^2 <= 4`, one reciprocal-square-root Newton step
    contracts the residual: the scaled residual `4 - m*num^2` is
    non-negative and at most `4*(1 - m*y^2)^2`. -/
theorem rsqrtNewton_residual_contract {m y : Int}
    (hlo : 0 ≤ m * y * y) (hhi : m * y * y ≤ 4) :
    0 ≤ 4 - m * (y * (3 - m * y * y)) * (y * (3 - m * y * y)) ∧
      4 - m * (y * (3 - m * y * y)) * (y * (3 - m * y * y)) ≤
        4 * ((1 - m * y * y) * (1 - m * y * y)) := by
  have hid := rsqrtNewton_residual_identity m y
  let t := m * y * y
  let e := 1 - t
  have hfactor0 : 0 ≤ 4 - t := by dsimp [t]; omega
  have hfactor4 : 4 - t ≤ 4 := by dsimp [t]; omega
  have hesq0 : 0 ≤ e * e := by
    by_cases h : 0 ≤ e
    · exact Int.mul_nonneg h h
    · have hn : 0 ≤ -e := by omega
      have := Int.mul_nonneg hn hn
      rwa [Int.neg_mul_neg] at this
  have hprod0 : 0 ≤ e * e * (4 - t) :=
    Int.mul_nonneg hesq0 hfactor0
  have hprod_le : e * e * (4 - t) ≤ e * e * 4 :=
    Int.mul_le_mul_of_nonneg_left hfactor4 hesq0
  have hcomm : e * e * 4 = 4 * (e * e) := Int.mul_comm (e * e) 4
  have heq_e : 1 - t = 1 - m * y * y := rfl
  have h4t : 4 - t = 4 - m * y * y := rfl
  change 0 ≤ 4 - m * (y * (3 - t)) * (y * (3 - t)) ∧
    4 - m * (y * (3 - t)) * (y * (3 - t)) ≤ 4 * (e * e)
  have hid' : 4 - m * (y * (3 - t)) * (y * (3 - t)) =
      e * e * (4 - t) := by
    simpa [t, e] using hid
  constructor
  · rw [hid']; exact hprod0
  · rw [hid', ← hcomm]; exact hprod_le

/-- If the normalized residual is at most 1, the Newton step keeps the
    scaled residual in `[0, 4]`. -/
theorem rsqrtNewton_one_step_contract {m y : Int}
    (hlo : 0 ≤ m * y * y) (hhi : m * y * y ≤ 2) :
    0 ≤ 4 - m * (y * (3 - m * y * y)) * (y * (3 - m * y * y)) ∧
      4 - m * (y * (3 - m * y * y)) * (y * (3 - m * y * y)) ≤ 4 := by
  have hc := rsqrtNewton_residual_contract hlo (by omega : m * y * y ≤ 4)
  have hhi' := hc.2
  let t := m * y * y
  let e := 1 - t
  have he_lo : -1 ≤ e := by dsimp [e, t]; omega
  have he_hi : e ≤ 1 := by dsimp [e, t]; omega
  have hesq_le : e * e ≤ 1 := by
    by_cases h : 0 ≤ e
    · have h1 := Int.mul_le_mul he_hi he_hi h (by decide : (0:Int) ≤ 1)
      simpa using h1
    · have hneg0 : 0 ≤ -e := by omega
      have hneg1 : -e ≤ 1 := by omega
      have h1 := Int.mul_le_mul hneg1 hneg1 hneg0 (by decide : (0:Int) ≤ 1)
      have heq : (-e) * (-e) = e * e := Int.neg_mul_neg e e
      rwa [heq] at h1
  have hprod : e * e * (4 - t) ≤ 4 := by
    have hf : 4 - t ≤ 4 := by dsimp [t]; omega
    have h1 : e * e * (4 - t) ≤ e * e * 4 :=
      Int.mul_le_mul_of_nonneg_left hf (by
        by_cases h : 0 ≤ e
        · exact Int.mul_nonneg h h
        · have hn : 0 ≤ -e := by omega
          have := Int.mul_nonneg hn hn
          rwa [Int.neg_mul_neg] at this)
    have h2 : e * e * 4 ≤ 4 := by
      have h := Int.mul_le_mul_of_nonneg_left hesq_le (by decide : (0:Int) ≤ 4)
      have hcomm : e * e * 4 = 4 * (e * e) := Int.mul_comm (e * e) 4
      rw [hcomm]
      simpa using h
    omega
  have hid := rsqrtNewton_residual_identity m y
  have hid' : 4 - m * (y * (3 - t)) * (y * (3 - t)) = e * e * (4 - t) := by
    simpa [t, e] using hid
  constructor
  · have := hc.1
    simpa [t] using this
  · calc
      4 - m * (y * (3 - m * y * y)) * (y * (3 - m * y * y)) =
          e * e * (4 - t) := by simpa [t, e] using hid
      _ ≤ 4 := hprod

end FixedPoint
