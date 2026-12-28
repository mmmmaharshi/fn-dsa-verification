/-
  FixedPoint/FprInvModel.lean

  Lean model of `u192_shr_rn96_ct` (low 96 bits of round-to-nearest-even
  right shift) and the `fpr_inv` correction stage.  Connects the final
  reciprocal residual bound to the A1 1-ULP contract.
-/

import FixedPoint.Stage64Prop
import FixedPoint.InvCorrection

namespace FixedPoint

/-- Round-to-nearest, ties to even, of `a / 2^n`. -/
def roundShiftEven (n : Nat) (a : Int) : Int :=
  let q := Int.fdiv a (pow2 n)
  let r := Int.fmod a (pow2 n)
  if 2 * r < pow2 n then q
  else if pow2 n < 2 * r then q + 1
  else if q % 2 = 0 then q else q + 1

theorem pow2_mul_pow2 (a b : Nat) : pow2 a * pow2 b = pow2 (a + b) := by
  dsimp [pow2]
  rw [← Int.pow_add]

theorem roundShiftEven_error (n : Nat) (hn : 1 ≤ n) (a : Int) :
    -(pow2 (n - 1)) ≤ a - roundShiftEven n a * pow2 n ∧
      a - roundShiftEven n a * pow2 n ≤ pow2 (n - 1) := by
  let D := pow2 n
  let h := pow2 (n - 1)
  change -h ≤ a - roundShiftEven n a * D ∧
    a - roundShiftEven n a * D ≤ h
  have hDpos : 0 < D := by dsimp [D]; exact pow2_pos n
  have hhpos : 0 < h := by dsimp [h]; exact pow2_pos (n - 1)
  have hD2 : D = 2 * h := by dsimp [D, h]; exact pow2_succ_eq n hn
  let q := Int.fdiv a D
  let r := Int.fmod a D
  have hdec := Int.fdiv_mul_add_fmod a D
  have hr0 : 0 ≤ r := Int.fmod_nonneg_of_pos a hDpos
  have hrD : r < D := Int.fmod_lt_of_pos a hDpos
  have hq_eq : q * D + r = a := by dsimp [q, r]; exact hdec
  have hround : roundShiftEven n a =
      (if 2 * r < D then q else if D < 2 * r then q + 1
        else if q % 2 = 0 then q else q + 1) := by
    dsimp [roundShiftEven, D, q, r]
  rw [hround, hD2]
  have hq2 : q * (2 * h) + r = a := by rw [← hD2]; exact hq_eq
  by_cases hlt : 2 * r < 2 * h
  · rw [if_pos hlt]
    constructor <;> omega
  · rw [if_neg hlt]
    by_cases hgt : 2 * h < 2 * r
    · rw [if_pos hgt]
      have hq1 : (q + 1) * (2 * h) = q * (2 * h) + 2 * h := by
        rw [Int.add_mul, Int.one_mul]
      constructor <;> omega
    · rw [if_neg hgt]
      have r_eq : r = h := by omega
      by_cases heven : q % 2 = 0
      · rw [if_pos heven]
        constructor <;> omega
      · rw [if_neg heven]
        have hq1 : (q + 1) * (2 * h) = q * (2 * h) + 2 * h := by
          rw [Int.add_mul, Int.one_mul]
        constructor <;> omega

/-- Lean model of the pre-correction `fpr_inv` output: shift the final
    96-bit reciprocal raw word `recipStageFinal d y` by `94 - k`,
    rounding to nearest even. -/
def fprInvPre (x : Int) (k : Nat) (d y : Int) : Int :=
  roundShiftEven (94 - k) (recipStageFinal d y)

/-- Full modeled `fpr_inv`: shift then correction. -/
def fprInvModel (x : Int) (k : Nat) (d y : Int) : Int :=
  fprInvCorrection x (fprInvPre x k d y)

theorem recipContract_of_error_bound {x d : Int}
    (h : -x ≤ x * d - pow2 128 ∧ x * d - pow2 128 ≤ x) :
    (d - 1) * x ≤ pow2 128 ∧ pow2 128 ≤ (d + 1) * x := by
  have hsub : (d - 1) * x = x * d - x := by
    rw [Int.sub_mul, Int.one_mul, Int.mul_comm]
  have hadd : (d + 1) * x = x * d + x := by
    rw [Int.add_mul, Int.one_mul, Int.mul_comm]
  constructor <;> omega

/-- The correction stage turns a pre-correction error within `1.5` raw
    ULP into the A1 1-ULP contract. -/
theorem recipContract_of_scaled_error {x d : Int}
    (h : -2 * x ≤ 2 * (x * d - pow2 128) ∧
      2 * (x * d - pow2 128) ≤ 2 * x) :
    (d - 1) * x ≤ pow2 128 ∧ pow2 128 ≤ (d + 1) * x := by
  apply recipContract_of_error_bound
  omega

theorem fprInvCorrection_contract_of_bound {x d : Int} (hx : 0 < x)
    (hpre : -(3 * x) ≤ 2 * (x * d - pow2 128) ∧
      2 * (x * d - pow2 128) ≤ 3 * x) :
    (fprInvCorrection x d - 1) * x ≤ pow2 128 ∧
      pow2 128 ≤ (fprInvCorrection x d + 1) * x := by
  let Q := x * d
  let S := 2 * Q - pow2 129
  have h129 : pow2 129 = 2 * pow2 128 := by decide
  have hS' : S = 2 * (x * d - pow2 128) := by
    dsimp [S, Q]; omega
  have hSlo : -3 * x ≤ S := by omega
  have hShi : S ≤ 3 * x := by omega
  have hxadd : x * (d + 1) = x * d + x := by rw [Int.mul_add, Int.mul_one]
  have hxsub : x * (d - 1) = x * d - x := by rw [Int.mul_sub, Int.mul_one]
  dsimp [fprInvCorrection]
  by_cases hlt : 2 * (x * d) + x < pow2 129
  · rw [if_pos hlt]
    have hSlt : S < -x := by dsimp [S, Q]; omega
    apply recipContract_of_scaled_error
    rw [hxadd]
    have hS'def : S = 2 * (x * d) - pow2 129 := by dsimp [S, Q]
    constructor <;> omega
  · rw [if_neg hlt]
    by_cases hgt : pow2 129 < 2 * (x * d) - x
    · rw [if_pos hgt]
      have hSgt : x < S := by dsimp [S, Q]; omega
      apply recipContract_of_scaled_error
      rw [hxsub]
      have hS'def : S = 2 * (x * d) - pow2 129 := by dsimp [S, Q]
      constructor <;> omega
    · rw [if_neg hgt]
      have hbound : -2 * x ≤ 2 * (x * d - pow2 128) ∧
          2 * (x * d - pow2 128) ≤ 2 * x := by
        dsimp [S, Q] at hSlo hShi hgt
        constructor <;> omega
      exact recipContract_of_scaled_error hbound


/-- Main A1 wrapper theorem: on the normalized domain of `fpr_inv`, the
    final 96-bit residual bound `<= 2^252` implies the modeled shift and
    correction output satisfies the 1-ULP reciprocal contract. -/
theorem fprInvModel_contract {x : Int} {k : Nat} {d96 y : Int}
    (hxlo : pow2 64 ≤ x)
    (hklo : 1 ≤ k) (hkhi : k ≤ 31)
    (hdrel : d96 = x * pow2 k)
    (hdlo : pow2 95 ≤ d96) (hdhi : d96 < pow2 96)
    (hy0 : 0 ≤ y) (hy64 : y ≤ pow2 64)
    (hE : -(225 * pow2 118 + 32 * pow2 107) ≤ d96 * y - pow2 158 ∧
      d96 * y - pow2 158 ≤ 225 * pow2 118 + 32 * pow2 107) :
    (fprInvModel x k d96 y - 1) * x ≤ pow2 128 ∧
      pow2 128 ≤ (fprInvModel x k d96 y + 1) * x := by
  let r := recipStageFinal d96 y
  let n := 94 - k
  let D := pow2 n
  let H := pow2 (n - 1)
  let d0 := fprInvPre x k d96 y
  let e := r - d0 * D
  have hxpos : 0 < x := by
    have hp : (0:Int) < pow2 64 := by decide
    omega
  have hn : 1 ≤ n := by dsimp [n]; omega
  have hDpos : 0 < D := by dsimp [D]; exact pow2_pos n
  have hD2 : D = 2 * H := by
    dsimp [D, H, n]
    exact pow2_succ_eq (94 - k) (by omega)
  have hround := roundShiftEven_error n hn r
  have hebound : -H ≤ e ∧ e ≤ H := by
    dsimp [e, d0, fprInvPre, D, H]
    exact hround
  have hR := recipStageFinal_residual_below_252 hdlo hdhi hy0 hy64 hE
  have hR' : -(pow2 252) ≤ pow2 158 * pow2 158 -
      d96 * (r * pow2 94) ∧ pow2 158 * pow2 158 -
      d96 * (r * pow2 94) ≤ pow2 252 := by
    dsimp [r]; exact hR
  have hpowkD : pow2 k * D = pow2 94 := by
    dsimp [D, n]
    rw [pow2_mul_pow2]
    congr 1
    omega
  have hpowkH : pow2 k * H = pow2 93 := by
    dsimp [H, n]
    rw [pow2_mul_pow2]
    congr 1
    omega
  have hD94 : d96 * (D * pow2 94) = x * pow2 188 := by
    calc
      d96 * (D * pow2 94) = (x * pow2 k) * (D * pow2 94) := by rw [hdrel]
      _ = x * (pow2 k * D) * pow2 94 := by
        simp [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
      _ = x * pow2 94 * pow2 94 := by rw [hpowkD]
      _ = x * (pow2 94 * pow2 94) := by rw [Int.mul_assoc]
      _ = x * pow2 188 := by
        rw [pow2_mul_pow2 94 94]
  have hH94 : d96 * (H * pow2 94) = x * pow2 187 := by
    calc
      d96 * (H * pow2 94) = (x * pow2 k) * (H * pow2 94) := by rw [hdrel]
      _ = x * (pow2 k * H) * pow2 94 := by
        simp [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
      _ = x * pow2 93 * pow2 94 := by rw [hpowkH]
      _ = x * (pow2 93 * pow2 94) := by rw [Int.mul_assoc]
      _ = x * pow2 187 := by
        rw [pow2_mul_pow2 93 94]
  let S := x * d0 * pow2 188 - pow2 316
  let T := d96 * e * pow2 94
  have hd96_pos : 0 ≤ d96 := by
    have hp : (0:Int) ≤ pow2 95 := by decide
    omega
  have hpow94 : (0:Int) ≤ pow2 94 := by decide
  have hT_lo : -(x * pow2 187) ≤ T := by
    have h1 : -H ≤ e := hebound.1
    have h2 : -(H * pow2 94) ≤ e * pow2 94 := by
      have hm := Int.mul_le_mul_of_nonneg_right h1 hpow94
      rwa [Int.neg_mul] at hm
    have h3 : d96 * (-(H * pow2 94)) ≤ d96 * (e * pow2 94) :=
      Int.mul_le_mul_of_nonneg_left h2 hd96_pos
    have h4 : d96 * (-(H * pow2 94)) = -(x * pow2 187) := by
      rw [Int.mul_neg, hH94]
    have h5 : T = d96 * (e * pow2 94) := by
      dsimp [T]; rw [Int.mul_assoc]
    rw [h5, ← h4]
    exact h3
  have hT_hi : T ≤ x * pow2 187 := by
    have h2 : e * pow2 94 ≤ H * pow2 94 :=
      Int.mul_le_mul_of_nonneg_right hebound.2 hpow94
    have h3 : d96 * (e * pow2 94) ≤ d96 * (H * pow2 94) :=
      Int.mul_le_mul_of_nonneg_left h2 hd96_pos
    rw [hH94] at h3
    have h5 : T = d96 * (e * pow2 94) := by
      dsimp [T]; rw [Int.mul_assoc]
    rw [h5]; exact h3
  have hS_rel : pow2 158 * pow2 158 - d96 * (r * pow2 94) = -S - T := by
    have hr_eq : r = d0 * D + e := by dsimp [e]; omega
    have h316 : pow2 158 * pow2 158 = pow2 316 := by
      rw [pow2_mul_pow2 158 158]
    dsimp [S, T]
    rw [hr_eq, Int.add_mul, h316]
    have hsplit : d96 * (d0 * D * pow2 94 + e * pow2 94) =
        d96 * (d0 * D * pow2 94) + d96 * (e * pow2 94) := by
      rw [Int.mul_add]
    rw [hsplit]
    have h1 : d96 * (d0 * D * pow2 94) = x * d0 * pow2 188 := by
      have hre : d0 * D * pow2 94 = d0 * (D * pow2 94) := by
        rw [Int.mul_assoc]
      rw [hre]
      have hcomm : d96 * (d0 * (D * pow2 94)) =
          d0 * (d96 * (D * pow2 94)) := by
        simp [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
      rw [hcomm, hD94, ← Int.mul_assoc, Int.mul_comm d0 x]
    have h2 : d96 * (e * pow2 94) = T := by
      dsimp [T]; rw [Int.mul_assoc]
    rw [h1, h2]
    omega
  have hS_lo : -(pow2 252 + x * pow2 187) ≤ S := by
    have hRl := hR'.1
    have hTl := hT_lo
    omega
  have hS_hi : S ≤ pow2 252 + x * pow2 187 := by
    have hRh := hR'.2
    have hTh := hT_hi
    omega
  have hS_eq : S = (x * d0 - pow2 128) * pow2 188 := by
    dsimp [S]
    have h316 : pow2 316 = pow2 128 * pow2 188 := by
      have := pow2_mul_pow2 128 188
      rw [this]
    rw [h316, Int.sub_mul, Int.mul_comm (pow2 128) (pow2 188)]
  have hx189 : pow2 253 ≤ 2 * (x * pow2 188) := by
    have hm := Int.mul_le_mul_of_nonneg_right hxlo (by decide : (0:Int) ≤ pow2 189)
    have heq1 : pow2 64 * pow2 189 = pow2 253 := by decide
    have heq2 : x * pow2 189 = 2 * (x * pow2 188) := by
      rw [show pow2 189 = 2 * pow2 188 by decide]
      rw [Int.mul_left_comm x 2 (pow2 188)]
    rwa [heq1, heq2] at hm
  have h2B_le : 2 * (pow2 252 + x * pow2 187) ≤ (3 * x) * pow2 188 := by
    have h2B : 2 * (pow2 252 + x * pow2 187) = pow2 253 + x * pow2 188 := by
      have h1 : 2 * (x * pow2 187) = x * pow2 188 := by
        rw [show pow2 188 = 2 * pow2 187 by decide]
        rw [Int.mul_left_comm x 2 (pow2 187)]
      -- distribute
      rw [Int.mul_add]
      have h2x : (2:Int) * pow2 252 = pow2 253 := by decide
      rw [h1, h2x]
    have h3x : (3 * x) * pow2 188 = 3 * (x * pow2 188) := by
      rw [Int.mul_assoc]
    rw [h2B, h3x]
    omega
  have h2S_eq : 2 * S = (2 * (x * d0 - pow2 128)) * pow2 188 := by
    rw [hS_eq, Int.mul_assoc]
  have hQ_lo : -(3 * x) ≤ 2 * (x * d0 - pow2 128) := by
    have h2Slo : -(2 * (pow2 252 + x * pow2 187)) ≤ 2 * S := by omega
    have hm : -(3 * x) * pow2 188 ≤ (2 * (x * d0 - pow2 128)) * pow2 188 := by
      have hneg : -(3 * x) * pow2 188 = -((3 * x) * pow2 188) := by
        rw [Int.neg_mul]
      rw [hneg, ← h2S_eq]
      omega
    exact Int.le_of_mul_le_mul_right hm (by decide : (0:Int) < pow2 188)
  have hQ_hi : 2 * (x * d0 - pow2 128) ≤ 3 * x := by
    have h2Shi : 2 * S ≤ 2 * (pow2 252 + x * pow2 187) := by omega
    have hm : (2 * (x * d0 - pow2 128)) * pow2 188 ≤ (3 * x) * pow2 188 := by
      rw [← h2S_eq]
      omega
    exact Int.le_of_mul_le_mul_right hm (by decide : (0:Int) < pow2 188)
  have hpre : -(3 * x) ≤ 2 * (x * d0 - pow2 128) ∧
      2 * (x * d0 - pow2 128) ≤ 3 * x := ⟨hQ_lo, hQ_hi⟩
  have hcorr := fprInvCorrection_contract_of_bound hxpos hpre
  dsimp [fprInvModel]
  change (fprInvCorrection x d0 - 1) * x ≤ pow2 128 ∧
    pow2 128 ≤ (fprInvCorrection x d0 + 1) * x
  exact hcorr

end FixedPoint
