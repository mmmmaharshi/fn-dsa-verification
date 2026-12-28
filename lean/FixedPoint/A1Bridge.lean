/-
  FixedPoint/A1Bridge.lean

  Bridge from the exact `u192_shr_rn96_ct` model to the A1 reciprocal
  pre-correction shift model in `FprInvModel`, including the bound on
  the final-stage raw word.
-/

import FixedPoint.MulShift

namespace FixedPoint

theorem recipStageFinal_bounds128 {d y : Int}
    (hdlo : pow2 95 ≤ d) (hdhi : d < pow2 96)
    (hy0 : 0 ≤ y) (hy64 : y ≤ pow2 64)
    (hE : -(225 * pow2 118 + 32 * pow2 107) ≤ d * y - pow2 158 ∧
      d * y - pow2 158 ≤ 225 * pow2 118 + 32 * pow2 107) :
    0 ≤ recipStageFinal d y ∧ recipStageFinal d y < pow2 128 := by
  let r := recipStageFinal d y
  have hdpos : 0 < d := by
    have hp : (0 : Int) < pow2 95 := by decide
    omega
  have hden : 0 < pow2 32 := by decide
  have hL : 225 * pow2 118 + 32 * pow2 107 < pow2 158 := by decide
  have hdy_ub : d * y < pow2 159 := by
    have h2 : pow2 159 = 2 * pow2 158 := by decide
    omega
  have hEn_nonneg : 0 ≤ recipEn d y := by
    dsimp [recipEn]
    apply Int.fdiv_nonneg
    · omega
    · omega
  have hyEn_nonneg : 0 ≤ y * recipEn d y := Int.mul_nonneg hy0 hEn_nonneg
  have hr0 : 0 ≤ r := by
    dsimp [r, recipStageFinal, recipFinalR]
    apply Int.fdiv_nonneg hyEn_nonneg
    · decide
  have hres := recipStageFinal_residual d y
  let T := pow2 158
  let rem := y * recipRem1 d y + recipRem2 d y * pow2 32
  have hrem := recipStageFinal_error_bounds64 (d := d) hy0 hy64
  have hrem0 : 0 ≤ rem := by dsimp [rem]; exact hrem.1
  have hRnonneg :
      0 ≤ (T - d * y) * (T - d * y) + d * rem := by
    have hsq : 0 ≤ (T - d * y) * (T - d * y) := by
      by_cases hs : 0 ≤ T - d * y
      · exact Int.mul_nonneg hs hs
      · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    have hdrem : 0 ≤ d * rem := Int.mul_nonneg (by omega) hrem0
    exact Int.add_nonneg hsq hdrem
  have hle : d * (r * pow2 94) ≤ T * T := by
    have hres' : T * T - d * (r * pow2 94) =
        (T - d * y) * (T - d * y) + d * rem := by
      simpa [T, rem, r] using hres
    omega
  have hTT : T * T = pow2 316 := by
    dsimp [T]
    rw [pow2_mul_pow2 158 158]
  have hmul := Int.mul_le_mul_of_nonneg_right hdlo
    (Int.mul_nonneg hr0 (by decide : (0 : Int) ≤ pow2 94))
  have hpow_mul : pow2 95 * (r * pow2 94) = r * pow2 189 := by
    calc
      pow2 95 * (r * pow2 94) = r * (pow2 95 * pow2 94) := by ac_rfl
      _ = r * pow2 (95 + 94) := by rw [pow2_mul_pow2]
      _ = r * pow2 189 := rfl
  have hbound : r * pow2 189 ≤ pow2 316 := by
    calc
      r * pow2 189 = pow2 95 * (r * pow2 94) := hpow_mul.symm
      _ ≤ d * (r * pow2 94) := hmul
      _ ≤ T * T := hle
      _ = pow2 316 := hTT
  have hrlt : r < pow2 128 := by
    by_cases hlt : r < pow2 128
    · exact hlt
    · exfalso
      have hge : pow2 128 ≤ r := by omega
      have hmul2 := Int.mul_le_mul_of_nonneg_right hge
        (by decide : (0 : Int) ≤ pow2 189)
      have hconst : pow2 128 * pow2 189 = pow2 317 := by
        rw [pow2_mul_pow2 128 189]
      have hgt : pow2 317 ≤ r * pow2 189 := by simpa [hconst] using hmul2
      have hp316 : pow2 317 = 2 * pow2 316 :=
        pow2_succ_eq 317 (by decide)
      have hp316pos : 0 < pow2 316 := pow2_pos 316
      omega
  exact ⟨hr0, hrlt⟩

theorem u192ShrRn96Ct_128bit_eq (r : Int) (hr0 : 0 ≤ r)
    (hr128 : r < pow2 128) (n : Nat) (hn63 : 63 ≤ n) (hn110 : n ≤ 110) :
    u192ShrRn96Ct
      (Int.toNat r % limbBase)
      ((Int.toNat r / limbBase) % limbBase)
      ((Int.toNat r / limbBase ^ 2) % limbBase)
      ((Int.toNat r / limbBase ^ 3) % limbBase)
      0 0 n =
      splitLow96 (Int.toNat (roundShiftEven n r)) := by
  let x := Int.toNat r
  let B := limbBase
  have hxcast : (x : Int) = r := Int.toNat_of_nonneg hr0
  let a0 := x % B
  let a1 := (x / B) % B
  let a2 := (x / B ^ 2) % B
  let a3 := (x / B ^ 3) % B
  have ha0 : a0 < limbBase := Nat.mod_lt _ limbBase_pos
  have ha1 : a1 < limbBase := Nat.mod_lt _ limbBase_pos
  have ha2 : a2 < limbBase := Nat.mod_lt _ limbBase_pos
  have ha3 : a3 < limbBase := Nat.mod_lt _ limbBase_pos
  have hshift := u192ShrRn96Ct_roundShiftEven a0 a1 a2 a3 0 0 n
    ha0 ha1 ha2 ha3 (by decide) (by decide) hn63 hn110
  change u192ShrRn96Ct a0 a1 a2 a3 0 0 n = _ at hshift
  rw [hshift]
  have hB4 : limbBase ^ 4 = 2 ^ 128 := by decide
  have hxlt : x < limbBase ^ 4 := by
    rw [hB4]
    exact (Int.toNat_lt hr0).mpr (by simpa [pow2] using hr128)
  have hval : limbVal [a0, a1, a2, a3, 0, 0] = x := by
    have hsplit := splitLow96_value x
    have hsplitlist : splitLow96 x = [a0, a1, a2] := rfl
    rw [hsplitlist] at hsplit
    have hhighlt : x / B ^ 3 < B := by
      rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide : 0 < B) : 0 < B ^ 3)]
      have hB4' : B ^ 4 = B * B ^ 3 := by
        rw [show (4 : Nat) = 1 + 3 by decide, Nat.pow_add, Nat.pow_one]
      rw [hB4'] at hxlt
      exact hxlt
    have ha3_eq : a3 = x / B ^ 3 := by
      dsimp [a3]
      exact Nat.mod_eq_of_lt hhighlt
    have hdec : x = x % B ^ 3 + B ^ 3 * (x / B ^ 3) := by
      have h := Nat.div_add_mod x (B ^ 3)
      calc
        x = B ^ 3 * (x / B ^ 3) + x % B ^ 3 := h.symm
        _ = x % B ^ 3 + B ^ 3 * (x / B ^ 3) := by rw [Nat.add_comm]
    have h6 : limbVal [a0, a1, a2, a3, 0, 0] =
        limbVal [a0, a1, a2] + a3 * B ^ 3 := by
      dsimp [B]
      simp only [limbVal, Nat.add_zero, Nat.mul_zero]
      have hinner : limbBase * (a2 + limbBase * a3) =
          limbBase * a2 + limbBase * (limbBase * a3) := Nat.mul_add _ _ _
      have hmid : a1 + limbBase * (a2 + limbBase * a3) =
          (a1 + limbBase * a2) + limbBase * (limbBase * a3) := by
        rw [hinner]; ac_rfl
      rw [hmid, Nat.mul_add]
      have hpow3 : limbBase ^ 3 = limbBase * (limbBase * limbBase) := by
        rw [show (3 : Nat) = 1 + 2 by decide, Nat.pow_add, Nat.pow_one,
          Nat.pow_two]
      have hc : limbBase * (limbBase * (limbBase * a3)) =
          a3 * limbBase ^ 3 := by
        rw [hpow3]; ac_rfl
      rw [hc]
      ac_rfl
    rw [h6, hsplit, ha3_eq, Nat.mul_comm (x / B ^ 3) (B ^ 3)]
    exact hdec.symm
  rw [hval]
  rw [hxcast]

theorem fprInvPre_u192_eq {x : Int} {k : Nat} {d96 y : Int}
    (hxlo : pow2 64 ≤ x)
    (hklo : 1 ≤ k) (hkhi : k ≤ 31)
    (hdrel : d96 = x * pow2 k)
    (hdlo : pow2 95 ≤ d96) (hdhi : d96 < pow2 96)
    (hy0 : 0 ≤ y) (hy64 : y ≤ pow2 64)
    (hE : -(225 * pow2 118 + 32 * pow2 107) ≤ d96 * y - pow2 158 ∧
      d96 * y - pow2 158 ≤ 225 * pow2 118 + 32 * pow2 107) :
    u192ShrRn96Ct
      (Int.toNat (recipStageFinal d96 y) % limbBase)
      ((Int.toNat (recipStageFinal d96 y) / limbBase) % limbBase)
      ((Int.toNat (recipStageFinal d96 y) / limbBase ^ 2) % limbBase)
      ((Int.toNat (recipStageFinal d96 y) / limbBase ^ 3) % limbBase)
      0 0 (94 - k) =
      splitLow96 (Int.toNat (fprInvPre x k d96 y)) := by
  have hr := recipStageFinal_bounds128 hdlo hdhi hy0 hy64 hE
  have hn63 : 63 ≤ 94 - k := by omega
  have hn110 : 94 - k ≤ 110 := by omega
  have h := u192ShrRn96Ct_128bit_eq (recipStageFinal d96 y) hr.1 hr.2
    (94 - k) hn63 hn110
  dsimp [fprInvPre]
  exact h

theorem fprInvModel_contract_via_u192 {x : Int} {k : Nat} {d96 y : Int}
    (hxlo : pow2 64 ≤ x)
    (hklo : 1 ≤ k) (hkhi : k ≤ 31)
    (hdrel : d96 = x * pow2 k)
    (hdlo : pow2 95 ≤ d96) (hdhi : d96 < pow2 96)
    (hy0 : 0 ≤ y) (hy64 : y ≤ pow2 64)
    (hE : -(225 * pow2 118 + 32 * pow2 107) ≤ d96 * y - pow2 158 ∧
      d96 * y - pow2 158 ≤ 225 * pow2 118 + 32 * pow2 107) :
    u192ShrRn96Ct
      (Int.toNat (recipStageFinal d96 y) % limbBase)
      ((Int.toNat (recipStageFinal d96 y) / limbBase) % limbBase)
      ((Int.toNat (recipStageFinal d96 y) / limbBase ^ 2) % limbBase)
      ((Int.toNat (recipStageFinal d96 y) / limbBase ^ 3) % limbBase)
      0 0 (94 - k) =
        splitLow96 (Int.toNat (fprInvPre x k d96 y)) ∧
    (fprInvModel x k d96 y - 1) * x ≤ pow2 128 ∧
      pow2 128 ≤ (fprInvModel x k d96 y + 1) * x := by
  constructor
  · exact fprInvPre_u192_eq hxlo hklo hkhi hdrel hdlo hdhi hy0 hy64 hE
  · exact fprInvModel_contract hxlo hklo hkhi hdrel hdlo hdhi hy0 hy64 hE

end FixedPoint
