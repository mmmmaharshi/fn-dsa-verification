/-
  FixedPoint/ValidatorRootBound.lean

  Arithmetic bounds for the FFT-domain root value and the Djj diagonal
  under the ePrint 2026/954 validator checks:
  * component bounds |F_hat|,|G_hat| <= 127*n*2^64,
  * the NTRU determinant identity Re(f_hat G_hat - g_hat F_hat) = q*2^128.

  The determinant gives q^2 <= rt3 * sFG (real units), so the root value
  sqrt(sFG/rt3) <= sFG/q fits 32.64 for both Falcon degrees.  The same
  determinant only gives the Djj upper bound Djj <= sFG <= 4*(127n)^2,
  whose raw value exceeds 2^95 at both degrees; Djj needs the gamma lower
  check, so validator checks alone do not prove Djj safety.
-/

import FixedPoint.GammaBoundary
import FixedPoint.FFTBound

namespace FixedPoint

theorem sq_le_sq_le {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  by_cases hab : a ≤ b
  · exact hab
  · have hba1 : b + 1 ≤ a := by omega
    have hb1 : 0 ≤ b + 1 := by omega
    have hle1 : (b + 1) * (b + 1) ≤ a * a :=
      Int.mul_le_mul hba1 hba1 hb1 ha
    have hb2 : b * b < (b + 1) * (b + 1) := by
      have he : (b + 1) * (b + 1) = b * b + 2 * b + 1 := by grind
      omega
    have h1 : b ^ 2 = b * b := by grind
    have h2 : a ^ 2 = a * a := by grind
    omega

theorem cauchy_schwarz_4 (a b c d e f g h : Int) :
    (a * e + b * f + c * g + d * h) ^ 2 ≤
      (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) *
        (e ^ 2 + f ^ 2 + g ^ 2 + h ^ 2) := by
  have hid :
      (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) *
          (e ^ 2 + f ^ 2 + g ^ 2 + h ^ 2) -
        (a * e + b * f + c * g + d * h) ^ 2 =
      (a * f - b * e) ^ 2 + (a * g - c * e) ^ 2 +
        (a * h - d * e) ^ 2 + (b * g - c * f) ^ 2 +
        (b * h - d * f) ^ 2 + (c * h - d * g) ^ 2 := by
    grind
  have hnn : 0 ≤ (a * f - b * e) ^ 2 + (a * g - c * e) ^ 2 +
      (a * h - d * e) ^ 2 + (b * g - c * f) ^ 2 +
      (b * h - d * f) ^ 2 + (c * h - d * g) ^ 2 := by
    have h1 := Int.sq_nonneg (a * f - b * e)
    have h2 := Int.sq_nonneg (a * g - c * e)
    have h3 := Int.sq_nonneg (a * h - d * e)
    have h4 := Int.sq_nonneg (b * g - c * f)
    have h5 := Int.sq_nonneg (b * h - d * f)
    have h6 := Int.sq_nonneg (c * h - d * g)
    omega
  omega

theorem ntru_det_bound (fr fi gr gi Fr Fi Gr Gi : Int) :
    (fr * Gr + fi * Gi - gr * Fr - gi * Fi) ^ 2 ≤
      (fr ^ 2 + fi ^ 2 + gr ^ 2 + gi ^ 2) *
        (Fr ^ 2 + Fi ^ 2 + Gr ^ 2 + Gi ^ 2) := by
  have h := cauchy_schwarz_4 fr fi gr gi Gr Gi (-Fr) (-Fi)
  have hdot : fr * Gr + fi * Gi + gr * (-Fr) + gi * (-Fi) =
      fr * Gr + fi * Gi - gr * Fr - gi * Fi := by grind
  have hnorm : Gr ^ 2 + Gi ^ 2 + (-Fr) ^ 2 + (-Fi) ^ 2 =
      Fr ^ 2 + Fi ^ 2 + Gr ^ 2 + Gi ^ 2 := by grind
  rw [hdot, hnorm] at h
  exact h

theorem sq_le_sq_of_bounds {x B : Int} (hB : 0 ≤ B)
    (h : -B ≤ x ∧ x ≤ B) : x ^ 2 ≤ B ^ 2 := by
  by_cases hx : 0 ≤ x
  · have h1 : x * x ≤ B * B := Int.mul_le_mul h.2 h.2 hx hB
    have hx2 : x ^ 2 = x * x := by grind
    have hB2 : B ^ 2 = B * B := by grind
    omega
  · have hneg : -x ≤ B := by omega
    have hneg0 : 0 ≤ -x := by omega
    have h1 : (-x) * (-x) ≤ B * B := Int.mul_le_mul hneg hneg hneg0 hB
    have hx2 : x ^ 2 = (-x) * (-x) := by grind
    have hB2 : B ^ 2 = B * B := by grind
    omega

theorem sq_le_sq_of_natAbs_le {x : Int} {B : Nat} (h : x.natAbs ≤ B) :
    x ^ 2 ≤ ((B : Nat) : Int) ^ 2 := by
  have hB : (0 : Int) ≤ ((B : Nat) : Int) := Int.natCast_nonneg B
  have hbounds := bounds_of_natAbs_le h
  apply sq_le_sq_of_bounds (x := x) (B := ((B : Nat) : Int)) hB
  exact hbounds

theorem sFG_le_four_sq {Fr Fi Gr Gi : Int} {B : Nat}
    (hFr : Fr.natAbs ≤ B) (hFi : Fi.natAbs ≤ B)
    (hGr : Gr.natAbs ≤ B) (hGi : Gi.natAbs ≤ B) :
    Fr ^ 2 + Fi ^ 2 + Gr ^ 2 + Gi ^ 2 ≤
      4 * ((B : Nat) : Int) ^ 2 := by
  have h1 := sq_le_sq_of_natAbs_le hFr
  have h2 := sq_le_sq_of_natAbs_le hFi
  have h3 := sq_le_sq_of_natAbs_le hGr
  have h4 := sq_le_sq_of_natAbs_le hGi
  have hB2 := Int.sq_nonneg ((B : Nat) : Int)
  omega

theorem root_bound_from_det (S q rt3 sFG num r Smax : Int)
    (hS : 0 < S) (hq : 0 < q) (hrt3 : 0 < rt3)
    (hSmax : 0 ≤ Smax) (hr : 0 ≤ r)
    (hroot : r * rt3 = num * S)
    (hnum2 : num ^ 2 ≤ rt3 * sFG)
    (hdet : (q * S ^ 2) ^ 2 ≤ rt3 * sFG)
    (hsFG : sFG ≤ Smax) :
    r * q * S ≤ Smax := by
  have hS2nonneg : 0 ≤ S ^ 2 := Int.sq_nonneg S
  have hpow1 : (r * rt3) ^ 2 = r ^ 2 * rt3 ^ 2 := by rw [Int.mul_pow]
  have hpow2 : (num * S) ^ 2 = num ^ 2 * S ^ 2 := by rw [Int.mul_pow]
  have hmul : num ^ 2 * S ^ 2 ≤ (rt3 * sFG) * S ^ 2 :=
    Int.mul_le_mul_of_nonneg_right hnum2 hS2nonneg
  have hmain : r ^ 2 * rt3 ^ 2 ≤ rt3 * sFG * S ^ 2 := by
    rw [← hpow1, hroot, hpow2]
    exact hmul
  have hmain' : rt3 * (r ^ 2 * rt3) ≤ rt3 * (sFG * S ^ 2) := by grind
  have hcancel := Int.le_of_mul_le_mul_left hmain' hrt3
  have hsFG_S2 : sFG * S ^ 2 ≤ Smax * S ^ 2 :=
    Int.mul_le_mul_of_nonneg_right hsFG hS2nonneg
  have hstep2 : r ^ 2 * rt3 ≤ Smax * S ^ 2 := Int.le_trans hcancel hsFG_S2
  have hrt3_nonneg : 0 ≤ rt3 := by omega
  have hdet2 : (q * S ^ 2) ^ 2 ≤ rt3 * Smax := by
    have hm := Int.mul_le_mul_of_nonneg_left hsFG hrt3_nonneg
    exact Int.le_trans hdet hm
  have hr2_nonneg : 0 ≤ r ^ 2 := Int.sq_nonneg r
  have hmulr := Int.mul_le_mul_of_nonneg_left hdet2 hr2_nonneg
  have hEq1 : r ^ 2 * (rt3 * Smax) = (r ^ 2 * rt3) * Smax := by grind
  have hmulr2 : r ^ 2 * (q * S ^ 2) ^ 2 ≤ (r ^ 2 * rt3) * Smax := by
    rw [← hEq1]
    exact hmulr
  have hmulr3 : (r ^ 2 * rt3) * Smax ≤ (Smax * S ^ 2) * Smax :=
    Int.mul_le_mul_of_nonneg_right hstep2 hSmax
  have hcomb : r ^ 2 * (q * S ^ 2) ^ 2 ≤ (Smax * S ^ 2) * Smax :=
    Int.le_trans hmulr2 hmulr3
  have hleft : r ^ 2 * (q * S ^ 2) ^ 2 = (r * q * S) ^ 2 * S ^ 2 := by grind
  have hright : (Smax * S ^ 2) * Smax = Smax ^ 2 * S ^ 2 := by grind
  have hsq : (r * q * S) ^ 2 * S ^ 2 ≤ Smax ^ 2 * S ^ 2 := by
    rw [← hleft, ← hright]
    exact hcomb
  have hS2pos : 0 < S ^ 2 := by
    have h1 : S ^ 2 = S * S := by grind
    rw [h1]
    exact Int.mul_pos hS hS
  have hsq' : (r * q * S) ^ 2 ≤ Smax ^ 2 :=
    (Int.mul_le_mul_right hS2pos).1 hsq
  have hrqS : 0 ≤ r * q * S := by
    exact Int.mul_nonneg (Int.mul_nonneg hr (by omega)) (by omega)
  exact sq_le_sq_le hrqS hSmax hsq'

theorem root_smax_lt_512 :
    4 * (512 * 127 * pow2 64) ^ 2 <
      pow2 95 * 12289 * pow2 64 := by decide

theorem root_smax_lt_1024 :
    4 * (1024 * 127 * pow2 64) ^ 2 <
      pow2 95 * 12289 * pow2 64 := by decide

theorem validator_root_fits_512 {rt3 sFG num r : Int}
    (hrt3 : 0 < rt3) (hr : 0 ≤ r)
    (hroot : r * rt3 = num * pow2 64)
    (hnum2 : num ^ 2 ≤ rt3 * sFG)
    (hdet : (12289 * (pow2 64) ^ 2) ^ 2 ≤ rt3 * sFG)
    (hsFG : sFG ≤ 4 * (512 * 127 * pow2 64) ^ 2) :
    r < pow2 95 := by
  have hS : (0 : Int) < pow2 64 := pow2_pos 64
  have hq : (0 : Int) < 12289 := by decide
  have hSmax : 0 ≤ 4 * (512 * 127 * pow2 64) ^ 2 := by
    have := Int.sq_nonneg (512 * 127 * pow2 64)
    omega
  have hbound := root_bound_from_det (pow2 64) 12289 rt3 sFG num r
    (4 * (512 * 127 * pow2 64) ^ 2) hS hq hrt3 hSmax hr hroot hnum2 hdet hsFG
  have hlt := root_smax_lt_512
  have hpos : 0 < 12289 * pow2 64 := Int.mul_pos hq hS
  by_cases hr95 : r < pow2 95
  · exact hr95
  · have hge : pow2 95 ≤ r := by omega
    have hmul := Int.mul_le_mul_of_nonneg_right hge (Int.le_of_lt hpos)
    have hmul' : pow2 95 * 12289 * pow2 64 ≤ r * 12289 * pow2 64 := by
      have hEq : pow2 95 * (12289 * pow2 64) =
          pow2 95 * 12289 * pow2 64 := by grind
      have hEq2 : r * (12289 * pow2 64) = r * 12289 * pow2 64 := by grind
      rwa [hEq, hEq2] at hmul
    omega

theorem validator_root_fits_1024 {rt3 sFG num r : Int}
    (hrt3 : 0 < rt3) (hr : 0 ≤ r)
    (hroot : r * rt3 = num * pow2 64)
    (hnum2 : num ^ 2 ≤ rt3 * sFG)
    (hdet : (12289 * (pow2 64) ^ 2) ^ 2 ≤ rt3 * sFG)
    (hsFG : sFG ≤ 4 * (1024 * 127 * pow2 64) ^ 2) :
    r < pow2 95 := by
  have hS : (0 : Int) < pow2 64 := pow2_pos 64
  have hq : (0 : Int) < 12289 := by decide
  have hSmax : 0 ≤ 4 * (1024 * 127 * pow2 64) ^ 2 := by
    have := Int.sq_nonneg (1024 * 127 * pow2 64)
    omega
  have hbound := root_bound_from_det (pow2 64) 12289 rt3 sFG num r
    (4 * (1024 * 127 * pow2 64) ^ 2) hS hq hrt3 hSmax hr hroot hnum2 hdet hsFG
  have hlt := root_smax_lt_1024
  have hpos : 0 < 12289 * pow2 64 := Int.mul_pos hq hS
  by_cases hr95 : r < pow2 95
  · exact hr95
  · have hge : pow2 95 ≤ r := by omega
    have hmul := Int.mul_le_mul_of_nonneg_right hge (Int.le_of_lt hpos)
    have hmul' : pow2 95 * 12289 * pow2 64 ≤ r * 12289 * pow2 64 := by
      have hEq : pow2 95 * (12289 * pow2 64) =
          pow2 95 * 12289 * pow2 64 := by grind
      have hEq2 : r * (12289 * pow2 64) = r * 12289 * pow2 64 := by grind
      rwa [hEq, hEq2] at hmul
    omega

theorem validator_djj_bound_exceeds_512 :
    pow2 95 < (4 * (512 * 127) ^ 2 : Int) * pow2 64 := by decide

theorem validator_djj_bound_exceeds_1024 :
    pow2 95 < (4 * (1024 * 127) ^ 2 : Int) * pow2 64 := by decide


theorem djj_raw_le_of_gamma_lower (G q S rt3 : Int)
    (hq : 0 < q) (hS : 0 < S)
    (hlower : q * S ^ 2 ≤ G * rt3) :
    q ^ 2 * S ^ 3 ≤ (q * G * S) * rt3 := by
  have hqS : 0 < q * S := Int.mul_pos hq hS
  have hmul := Int.mul_le_mul_of_nonneg_left hlower (Int.le_of_lt hqS)
  have hleft : (q * S) * (q * S ^ 2) = q ^ 2 * S ^ 3 := by grind
  have hright : (q * S) * (G * rt3) = (q * G * S) * rt3 := by grind
  rwa [hleft, hright] at hmul

theorem djj_bound_with_gamma_512 :
    (12289 * 16 * pow2 64 : Int) < pow2 95 := by decide

theorem djj_bound_with_gamma_1024 :
    (12289 * 49 * pow2 64 : Int) < pow2 95 := by decide

theorem validator_djj_fits_with_gamma_512 {rt3 : Int}
    (hlower : 12289 * (pow2 64) ^ 2 ≤ 16 * rt3) :
    12289 ^ 2 * (pow2 64) ^ 3 ≤
        (12289 * 16 * pow2 64) * rt3 ∧
      (12289 * 16 * pow2 64 : Int) < pow2 95 := by
  constructor
  · exact djj_raw_le_of_gamma_lower 16 12289 (pow2 64) rt3
      (by decide) (pow2_pos 64) hlower
  · exact djj_bound_with_gamma_512

theorem validator_djj_fits_with_gamma_1024 {rt3 : Int}
    (hlower : 12289 * (pow2 64) ^ 2 ≤ 49 * rt3) :
    12289 ^ 2 * (pow2 64) ^ 3 ≤
        (12289 * 49 * pow2 64) * rt3 ∧
      (12289 * 49 * pow2 64 : Int) < pow2 95 := by
  constructor
  · exact djj_raw_le_of_gamma_lower 49 12289 (pow2 64) rt3
      (by decide) (pow2_pos 64) hlower
  · exact djj_bound_with_gamma_1024

end FixedPoint
