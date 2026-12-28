/-
  FixedPoint/InvCorrection.lean

  Lean model of the final correction step in Falcon-FxP-M4 `fpr_inv`
  (fpr/fxp32.64/ops_c.c).  The integer branch logic is expressed directly
  with exact integer inequalities (no limb implementation).
-/

import FixedPoint.Basic

namespace FixedPoint

/-- Final correction of an approximate raw reciprocal d for x > 0.
    The two comparisons are:
      2*x*d + x < 2^129   -> increment d
      2*x*d - x > 2^129   -> decrement d
    otherwise leave d unchanged. -/
def fprInvCorrection (x d : Int) : Int :=
  if 2 * (x * d) + x < pow2 129 then d + 1
  else if pow2 129 < 2 * (x * d) - x then d - 1
  else d

/-- If the raw reciprocal kernel lands within one raw Q64 ULP of the exact
    quotient (represented by the A1 inequality), the correction step
    preserves that 1-ULP contract. -/
theorem fprInvCorrection_preserves_contract {x d : Int} (hx : 0 < x)
    (hk : (d - 1) * x ≤ pow2 128 ∧ pow2 128 ≤ (d + 1) * x) :
    (fprInvCorrection x d - 1) * x ≤ pow2 128 ∧
      pow2 128 ≤ (fprInvCorrection x d + 1) * x := by
  have hdminus : (d - 1) * x = d * x - x := by
    rw [Int.sub_mul, Int.one_mul]
  have hdplus : (d + 1) * x = d * x + x := by
    rw [Int.add_mul, Int.one_mul]
  have hdm2 : (d - 2) * x = d * x - 2 * x := by
    have hsub : d - 2 = (d - 1) - 1 := by omega
    rw [hsub, Int.sub_mul, Int.one_mul, hdminus]
    omega
  have hdp2 : (d + 2) * x = d * x + 2 * x := by
    have hadd : d + 2 = (d + 1) + 1 := by omega
    rw [hadd, Int.add_mul, Int.one_mul, hdplus]
    omega
  have hklo : d * x - x ≤ pow2 128 := by
    have h := hk.1
    rw [hdminus] at h
    exact h
  have hkhi : pow2 128 ≤ d * x + x := by
    have h := hk.2
    rw [hdplus] at h
    exact h
  have hp129 : pow2 129 = 2 * pow2 128 := by
    have h := pow2_succ_eq 129 (by decide : 1 ≤ 129)
    simpa using h
  dsimp [fprInvCorrection]
  by_cases hlt : 2 * (x * d) + x < pow2 129
  · rw [if_pos hlt]
    have hlt_dx : 2 * (d * x) + x < 2 * pow2 128 := by
      rw [← hp129]
      simpa [Int.mul_comm] using hlt
    have hdx_le : d * x ≤ pow2 128 := by omega
    constructor
    · have h1 : d + 1 - 1 = d := by omega
      rw [h1]
      exact hdx_le
    · have h2 : d + 1 + 1 = d + 2 := by omega
      rw [h2, hdp2]
      omega
  · rw [if_neg hlt]
    by_cases hgt : pow2 129 < 2 * (x * d) - x
    · rw [if_pos hgt]
      have hgt_dx : 2 * pow2 128 < 2 * (d * x) - x := by
        rw [← hp129]
        simpa [Int.mul_comm] using hgt
      have hdx_ge : pow2 128 ≤ d * x := by omega
      constructor
      · have h1 : d - 1 - 1 = d - 2 := by omega
        rw [h1, hdm2]
        omega
      · have h2 : d - 1 + 1 = d := by omega
        rw [h2]
        exact hdx_ge
    · rw [if_neg hgt]
      exact hk

end FixedPoint
