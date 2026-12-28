/-
  FixedPoint/ValidatorDjjReduced.lean

  Sharper Djj bound under the Gram-Schmidt norm bound and a reduced
  second basis vector.  Let b1 = (g,-f) and b2 = (F,-G), with inner product
  inner = <b2,b1> and ||b1||^2 = b1sq.  If
    ||b1||^2 <= 16823,  ||b2^*||^2 <= 16823  (from the 1.17*sqrt(q) check)
  and b2 is reduced modulo b1, i.e. 2*|inner| <= ||b1||^2,
  then ||b2||^2 <= 21029.  The NTRU determinant identity then bounds the
  raw Djj diagonal by n*21029*2^64 < 2^95 for n = 512 and n = 1024.
-/

import FixedPoint.ValidatorRootBound

namespace FixedPoint

theorem reduced_b2_norm_bound {b1sq b2sq b2starsq inner : Int}
    (hb1 : 0 < b1sq)
    (hinner : 2 * inner ≤ b1sq ∧ -b1sq ≤ 2 * inner)
    (hstar : b2starsq ≤ 16823)
    (hB1 : b1sq ≤ 16823)
    (hdecomp : b1sq * b2sq = b1sq * b2starsq + inner * inner) :
    b2sq ≤ 21029 := by
  have hb1_nonneg : 0 ≤ b1sq := by omega
  have h4inner : 4 * (inner * inner) ≤ b1sq * b1sq := by
    by_cases h0 : 0 ≤ inner
    · have h2 : 0 ≤ 2 * inner := by omega
      have hsq := Int.mul_le_mul hinner.1 hinner.1 h2 hb1_nonneg
      have hEq : (2 * inner) * (2 * inner) = 4 * (inner * inner) := by grind
      rwa [hEq] at hsq
    · have hneg : 0 ≤ -(2 * inner) := by omega
      have hk : -(2 * inner) ≤ b1sq := by omega
      have hsq := Int.mul_le_mul hk hk hneg hb1_nonneg
      have hEq : (-(2 * inner)) * (-(2 * inner)) = 4 * (inner * inner) := by grind
      rwa [hEq] at hsq
  have h4decomp : 4 * (b1sq * b2sq) =
      4 * (b1sq * b2starsq) + 4 * (inner * inner) := by grind
  have hle1 : 4 * (b1sq * b2sq) ≤
      4 * (b1sq * b2starsq) + b1sq * b1sq := by omega
  have hle2 : 4 * (b1sq * b2starsq) ≤ 4 * (b1sq * 16823) := by
    have hm := Int.mul_le_mul_of_nonneg_left hstar (by omega : (0 : Int) ≤ 4 * b1sq)
    grind
  have hle3 : b1sq * b1sq ≤ b1sq * 16823 :=
    Int.mul_le_mul_of_nonneg_left hB1 hb1_nonneg
  have hle4 : 4 * (b1sq * b2sq) ≤ b1sq * 84115 := by
    have h1 : 4 * (b1sq * b2starsq) + b1sq * b1sq ≤ b1sq * 84115 := by
      have hA : 4 * (b1sq * b2starsq) ≤ b1sq * (4 * 16823) := by
        have hEq : b1sq * (4 * 16823) = 4 * (b1sq * 16823) := by grind
        rwa [hEq]
      have hsum := Int.add_le_add hA hle3
      have hEq : b1sq * (4 * 16823) + b1sq * 16823 = b1sq * 84115 := by grind
      rwa [hEq] at hsum
    exact Int.le_trans hle1 h1
  have hle5 : 4 * b2sq ≤ 84115 := by
    have hEqL : 4 * (b1sq * b2sq) = b1sq * (4 * b2sq) := by grind
    rw [hEqL] at hle4
    exact Int.le_of_mul_le_mul_left hle4 hb1
  omega

theorem djj_bound_from_reduced_sFG {q S rt3 sFG n : Int}
    (hS : 0 < S) (_hq : 0 < q) (hrt3 : 0 ≤ rt3)
    (hdet : q ^ 2 * S ^ 4 ≤ rt3 * sFG)
    (hsFG : sFG ≤ n * 21029 * S ^ 2) :
    q ^ 2 * S ^ 3 ≤ (n * 21029 * S) * rt3 := by
  have hmul : rt3 * sFG ≤ rt3 * (n * 21029 * S ^ 2) :=
    Int.mul_le_mul_of_nonneg_left hsFG hrt3
  have hle : q ^ 2 * S ^ 4 ≤ rt3 * (n * 21029 * S ^ 2) :=
    Int.le_trans hdet hmul
  have hle' : (q ^ 2 * S ^ 3) * S ≤ ((n * 21029 * S) * rt3) * S := by grind
  exact Int.le_of_mul_le_mul_right hle' hS

theorem reduced_djj_bound_512 :
    (512 * 21029 : Int) * pow2 64 < pow2 95 := by decide

theorem reduced_djj_bound_1024 :
    (1024 * 21029 : Int) * pow2 64 < pow2 95 := by decide


def reduceQuot (inner b1sq : Int) : Int :=
  Int.fdiv (2 * inner + b1sq) (2 * b1sq)

def reduceInner (inner b1sq : Int) : Int :=
  inner - reduceQuot inner b1sq * b1sq

theorem reduceInner_projection_bound {inner b1sq : Int} (hb1 : 0 < b1sq) :
    2 * reduceInner inner b1sq ≤ b1sq ∧
      -b1sq ≤ 2 * reduceInner inner b1sq := by
  let D := 2 * b1sq
  let N := 2 * inner + b1sq
  let k := Int.fdiv N D
  let r := Int.fmod N D
  have hD : 0 < D := by dsimp [D]; omega
  have hdec : k * D + r = N := Int.fdiv_mul_add_fmod N D
  have hr0 : 0 ≤ r := Int.fmod_nonneg_of_pos N hD
  have hrlt : r < D := Int.fmod_lt_of_pos N hD
  have h2 : 2 * reduceInner inner b1sq = r - b1sq := by
    dsimp [reduceInner, reduceQuot, k, r, D, N]
    have hdec' : 2 * (Int.fdiv (2 * inner + b1sq) (2 * b1sq) * b1sq) +
        Int.fmod (2 * inner + b1sq) (2 * b1sq) = 2 * inner + b1sq := by
      grind
    omega
  constructor <;> omega

theorem reduced_b2_norm_bound_of_reduce {b1sq b2sq b2starsq inner : Int}
    (hb1 : 0 < b1sq)
    (hstar : b2starsq ≤ 16823)
    (hB1 : b1sq ≤ 16823)
    (hdecomp : b1sq * b2sq =
      b1sq * b2starsq + reduceInner inner b1sq * reduceInner inner b1sq) :
    b2sq ≤ 21029 :=
  reduced_b2_norm_bound hb1 (reduceInner_projection_bound hb1) hstar hB1 hdecomp


theorem reduceQuot_zero_projection_bound {inner b1sq : Int} (hb1 : 0 < b1sq)
    (hk : reduceQuot inner b1sq = 0) :
    2 * inner ≤ b1sq ∧ -b1sq ≤ 2 * inner := by
  let D := 2 * b1sq
  let N := 2 * inner + b1sq
  let k := Int.fdiv N D
  let r := Int.fmod N D
  have hD : 0 < D := by dsimp [D]; omega
  have hk' : k = 0 := by dsimp [reduceQuot, k, N, D] at hk ⊢; exact hk
  have hdec : k * D + r = N := Int.fdiv_mul_add_fmod N D
  have hr0 : 0 ≤ r := Int.fmod_nonneg_of_pos N hD
  have hrlt : r < D := Int.fmod_lt_of_pos N hD
  have hk'' : k = 0 := by
    dsimp [k]
    exact hk'
  have hN : N = r := by
    rw [hk''] at hdec
    omega
  have hN0 : 0 ≤ N := by omega
  have hNlt : N < D := by omega
  dsimp [N, D] at hN0 hNlt
  constructor <;> omega

theorem reduce_agreement_projection_bound {inner b1sq : Int} (hb1 : 0 < b1sq) :
    (2 * reduceInner inner b1sq ≤ b1sq ∧
      -b1sq ≤ 2 * reduceInner inner b1sq) ∧
    (reduceQuot inner b1sq = 0 →
      2 * inner ≤ b1sq ∧ -b1sq ≤ 2 * inner) := by
  constructor
  · exact reduceInner_projection_bound hb1
  · intro hk
    exact reduceQuot_zero_projection_bound hb1 hk


/-- Constant-polynomial NTRU solution f=-88, g=-87, F=119, G=-22:
    determinant 12289, ||b1||^2 = 15313, infinity norm <= 127, and
    ||b2^*||^2 <= 16823, but the projection inner product is -8558 and
    violates 2*|<b2,b1>| <= ||b1||^2.  Thus the other norm checks do not
    imply the reducedness hypothesis. -/
theorem nonreduced_norm_compatible_witness :
    12289 * 12289 ≤ 16823 * 15313 ∧
    15313 ≤ 16823 ∧
    ((119 : Int).natAbs ≤ 127) ∧
    ((-22 : Int).natAbs ≤ 127) ∧
    ((-88) * (-22) - (-87) * 119 = 12289) ∧
    ((-88) * 119 + (-87) * (-22) = -8558) ∧
    15313 < 2 * 8558 := by
  decide

end FixedPoint
