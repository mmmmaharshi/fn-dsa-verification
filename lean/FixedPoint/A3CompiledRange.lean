/-
  FixedPoint/A3CompiledRange.lean

  Range bound for the compiled A3 fused multiply-reciprocal model:
  on the actual input domain x in [2^64, 2^95) and signed 96-bit a, the
  rounded output is representable as a signed 96-bit integer.
-/

import FixedPoint.A3CompiledFinal
import FixedPoint.A1Bridge

namespace FixedPoint

theorem recipStageFinal_le_127 {d y : Int}
    (hdlo : pow2 95 ≤ d) (hdhi : d < pow2 96)
    (hy0 : 0 ≤ y) (hy64 : y ≤ pow2 64) :
    recipStageFinal d y ≤ pow2 127 := by
  let R := recipStageFinal d y
  let T := pow2 158
  have hdpos : 0 < d := by
    have hp : (0 : Int) < pow2 95 := pow2_pos 95
    omega
  have hres := recipStageFinal_residual d y
  have herr := recipStageFinal_error_bounds64 (d := d) hy0 hy64
  have hsquare : 0 ≤ (T - d * y) * (T - d * y) := by
    by_cases h : 0 ≤ T - d * y
    · exact Int.mul_nonneg h h
    · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  have hdrem : 0 ≤ d * (y * recipRem1 d y + recipRem2 d y * pow2 32) :=
    Int.mul_nonneg (by omega) herr.1
  have hnonneg : 0 ≤ T * T - d * (R * pow2 94) := by
    rw [hres]
    exact Int.add_nonneg hsquare hdrem
  have hle : d * (R * pow2 94) ≤ T * T := by omega
  have hTT : T * T = pow2 316 := by
    dsimp [T]
    rw [pow2_mul_pow2 158 158]
  by_cases hleR : R ≤ pow2 127
  · exact hleR
  · exfalso
    have hRgt : pow2 127 < R := by omega
    have hRpos : 0 < R := by
      have hp : (0 : Int) < pow2 127 := pow2_pos 127
      omega
    have hRpow_nonneg : 0 ≤ R * pow2 94 :=
      Int.mul_nonneg (by omega) (Int.le_of_lt (pow2_pos 94))
    have hmul := Int.mul_le_mul_of_nonneg_right hdlo hRpow_nonneg
    have hpow : pow2 95 * (R * pow2 94) = R * pow2 189 := by
      calc
        pow2 95 * (R * pow2 94) = R * (pow2 95 * pow2 94) := by ac_rfl
        _ = R * pow2 189 := by rw [pow2_mul_pow2 95 94]
    have hbound : R * pow2 189 ≤ pow2 316 := by
      calc
        R * pow2 189 = pow2 95 * (R * pow2 94) := hpow.symm
        _ ≤ d * (R * pow2 94) := hmul
        _ ≤ T * T := hle
        _ = pow2 316 := hTT
    have hRge : pow2 127 + 1 ≤ R := by omega
    have hmul2 := Int.mul_le_mul_of_nonneg_right hRge
      (Int.le_of_lt (pow2_pos 189))
    have hconst : (pow2 127 + 1) * pow2 189 = pow2 316 + pow2 189 := by
      rw [Int.add_mul, Int.one_mul, pow2_mul_pow2 127 189]
    have hgt316 : pow2 316 < R * pow2 189 := by
      have hpos : (0 : Int) < pow2 189 := pow2_pos 189
      omega
    omega

theorem fxpMulRecipCompiled_P_bounds {a x : Int}
    (hxlo : pow2 64 ≤ x) (hxhi : x < pow2 95)
    (halo : -pow2 95 ≤ a) (hahi : a < pow2 95) :
    let X := x.toNat
    let sx0 := X % limbBase
    let sx1 := (X / limbBase) % limbBase
    let sx2 := (X / limbBase ^ 2) % limbBase
    let p := fxpBitlen96C sx0 sx1 sx2
    let k := 96 - p
    let d := tripleOfList (fxpShl96Lt96C sx0 sx1 sx2 k)
    let d0 := d.1
    let d1 := d.2.1
    let d2 := d.2.2
    let d32 := (d2 : Int)
    let d64 := d32 * pow2 32 + (d1 : Int)
    let d96 := d64 * pow2 32 + (d0 : Int)
    let R := fxpRecipFastR d32 d64 d96
    1 ≤ k ∧ k ≤ 31 ∧
      (-pow2 253) ≤ a * R * pow2 k ∧
        a * R * pow2 k ≤ pow2 253 - pow2 158 ∧
        0 ≤ R ∧ R < pow2 128 := by
  have hx0 : 0 ≤ x := by
    have hp : (0 : Int) < pow2 64 := pow2_pos 64
    omega
  let X := x.toNat
  have hXlo : 2 ^ 64 ≤ X := by
    have hcast : ((2 ^ 64 : Nat) : Int) = pow2 64 := (pow2_natCast 64).symm
    have htmp : ((2 ^ 64 : Nat) : Int) ≤ x := by rwa [hcast]
    exact (Int.le_toNat (n := 2 ^ 64) hx0).2 htmp
  have hXhi : X < 2 ^ 95 := by
    have hcast : ((2 ^ 95 : Nat) : Int) = pow2 95 := (pow2_natCast 95).symm
    have htmp : x < ((2 ^ 95 : Nat) : Int) := by rwa [hcast]
    exact (Int.toNat_lt hx0).2 htmp
  let sx0 := X % limbBase
  let sx1 := (X / limbBase) % limbBase
  let sx2 := (X / limbBase ^ 2) % limbBase
  let p := fxpBitlen96C sx0 sx1 sx2
  let k := 96 - p
  let dList := fxpShl96Lt96C sx0 sx1 sx2 k
  let d := tripleOfList dList
  let d0 := d.1
  let d1 := d.2.1
  let d2 := d.2.2
  let d32 : Int := (d2 : Int)
  let d64 : Int := d32 * pow2 32 + (d1 : Int)
  let d96 : Int := d64 * pow2 32 + (d0 : Int)
  let y : Int := recipStage64 d64 (recipStage32 d32 * pow2 32)
  let R : Int := fxpRecipFastR d32 d64 d96
  have hB2 : limbBase ^ 2 = 2 ^ 64 := by
    rw [show limbBase = 2 ^ 32 from rfl, ← Nat.pow_mul]
  have hB3 : limbBase ^ 3 = 2 ^ 96 := by
    rw [show limbBase = 2 ^ 32 from rfl, ← Nat.pow_mul]
  have hX_lt_B3 : X < limbBase ^ 3 := by rw [hB3]; omega
  have hXne : X ≠ 0 := by omega
  let b := Nat.log2 X
  have hp_eq : p = b + 1 := by
    dsimp [p, b, sx0, sx1, sx2]
    exact fxpBitlen96C_eq_log2_of_top hXlo hXhi
  have hb_ge : 64 ≤ b :=
    (Nat.le_log2 (n := X) (k := 64) hXne).2 hXlo
  have hb_lt : b < 95 :=
    (Nat.log2_lt (n := X) (k := 95) hXne).2 hXhi
  have hk_eq : k = 95 - b := by dsimp [k]; omega
  have hk1 : 1 ≤ k := by omega
  have hk31 : k ≤ 31 := by omega
  have hklt32 : k < 32 := by omega
  have hlowb : 2 ^ b ≤ X := Nat.log2_self_le hXne
  have hhighb : X < 2 ^ (b + 1) :=
    (Nat.log2_lt (n := X) (k := b + 1) hXne).1 (Nat.lt_succ_self b)
  have hDlo : 2 ^ 95 ≤ X * 2 ^ k := by
    rw [hk_eq]
    have hpow : 2 ^ b * 2 ^ (95 - b) = 2 ^ 95 := by
      rw [← Nat.pow_add]
      congr 1
      omega
    calc
      2 ^ 95 = 2 ^ b * 2 ^ (95 - b) := hpow.symm
      _ ≤ X * 2 ^ (95 - b) := Nat.mul_le_mul_right (2 ^ (95 - b)) hlowb
  have hDhi : X * 2 ^ k < 2 ^ 96 := by
    rw [hk_eq]
    have hpow : 2 ^ (b + 1) * 2 ^ (95 - b) = 2 ^ 96 := by
      rw [← Nat.pow_add]
      congr 1
      omega
    calc
      X * 2 ^ (95 - b) < 2 ^ (b + 1) * 2 ^ (95 - b) :=
        Nat.mul_lt_mul_of_pos_right hhighb (Nat.pow_pos (by decide : 0 < 2))
      _ = 2 ^ 96 := hpow
  have hdList_val : limbVal dList = X * 2 ^ k := by
    dsimp [dList, sx0, sx1, sx2]
    exact fxpShl96Lt96C_value (X := X) (n := k) hX_lt_B3 hklt32 (by rw [hB3]; exact hDhi)
  have hd_len : dList.length = 3 := rfl
  have hd_list_eq3 : dList = [d.1, d.2.1, d.2.2] := by
    dsimp [d]
    exact tripleOfList_eq_list_of_length3 hd_len
  have hd_val : d0 + d1 * limbBase + d2 * limbBase ^ 2 = X * 2 ^ k := by
    have htriple : d0 + d1 * limbBase + d2 * limbBase ^ 2 = limbVal dList := by
      dsimp [d0, d1, d2, d]
      exact tripleOfList_val_eq_limbVal hd_list_eq3
    rw [htriple, hdList_val]
  have hdList_bounds := fxpShl96Lt96C_bounds (a0 := sx0) (a1 := sx1) (a2 := sx2)
    (n := k)
    (by dsimp [sx0]; exact Nat.mod_lt X (by decide : 0 < limbBase))
    (by dsimp [sx1]; exact Nat.mod_lt _ (by decide : 0 < limbBase))
    (by dsimp [sx2]; exact Nat.mod_lt _ (by decide : 0 < limbBase)) hklt32
  have hd_bounds : d0 < limbBase ∧ d1 < limbBase ∧ d2 < limbBase := by
    dsimp [d0, d1, d2, d]
    exact tripleOfList_bounds hdList_bounds
  have hd0lt : d0 < limbBase := hd_bounds.1
  have hd1lt : d1 < limbBase := hd_bounds.2.1
  have hd2lt : d2 < limbBase := hd_bounds.2.2
  have hrem_lt : d0 + d1 * limbBase < limbBase ^ 2 := by
    rw [Nat.pow_two]
    have hx0 : d0 ≤ limbBase - 1 := by omega
    have hx1 : d1 ≤ limbBase - 1 := by omega
    have hmul : limbBase * d1 ≤ limbBase * (limbBase - 1) :=
      Nat.mul_le_mul_left limbBase hx1
    have hconst : limbBase * (limbBase - 1) + (limbBase - 1) + 1 = limbBase * limbBase := by
      have hB1 : limbBase - 1 + 1 = limbBase := Nat.sub_add_cancel (by decide)
      calc
        limbBase * (limbBase - 1) + (limbBase - 1) + 1 =
            limbBase * (limbBase - 1) + ((limbBase - 1) + 1) := by omega
        _ = limbBase * (limbBase - 1) + limbBase := by rw [hB1]
        _ = limbBase * (limbBase - 1) + limbBase * 1 := by rw [Nat.mul_one]
        _ = limbBase * ((limbBase - 1) + 1) := by rw [Nat.mul_add]
        _ = limbBase * limbBase := by rw [hB1]
    have hcomm : d1 * limbBase = limbBase * d1 := Nat.mul_comm d1 limbBase
    omega
  have hd2lo : 2 ^ 31 ≤ d2 := by
    by_cases h : d2 < 2 ^ 31
    · exfalso
      have hd2le : d2 + 1 ≤ 2 ^ 31 := by omega
      have hDlt : X * 2 ^ k < 2 ^ 95 := by
        rw [← hd_val]
        have hsplit : d0 + d1 * limbBase + d2 * limbBase ^ 2 =
            d2 * limbBase ^ 2 + (d0 + d1 * limbBase) := by ac_rfl
        rw [hsplit]
        have hlt : d2 * limbBase ^ 2 + (d0 + d1 * limbBase) <
            (d2 + 1) * limbBase ^ 2 := by
          have h1 : d0 + d1 * limbBase < limbBase ^ 2 := hrem_lt
          have h2 : (d2 + 1) * limbBase ^ 2 = d2 * limbBase ^ 2 + limbBase ^ 2 := by
            rw [Nat.add_mul, Nat.one_mul]
          omega
        have hle : (d2 + 1) * limbBase ^ 2 ≤ 2 ^ 31 * limbBase ^ 2 :=
          Nat.mul_le_mul_right (limbBase ^ 2) hd2le
        have hpow : 2 ^ 31 * limbBase ^ 2 = 2 ^ 95 := by
          rw [hB2, ← Nat.pow_add]
        exact Nat.lt_of_lt_of_le hlt (by rwa [hpow] at hle)
      omega
    · omega
  have hpow31 : pow2 31 = ((2 ^ 31 : Nat) : Int) := (pow2_natCast 31).symm
  have hpow32 : pow2 32 = ((2 ^ 32 : Nat) : Int) := (pow2_natCast 32).symm
  have hd32lo : pow2 31 ≤ d32 := by
    dsimp [d32]
    rw [hpow31]
    exact Int.ofNat_le.2 hd2lo
  have hd32hi : d32 < pow2 32 := by
    dsimp [d32]
    rw [hpow32]
    apply Int.ofNat_lt.2
    have : limbBase = 2 ^ 32 := rfl
    rw [← this]
    exact hd2lt
  have hd1lo : 0 ≤ (d1 : Int) := Int.natCast_nonneg d1
  have hd1hi : (d1 : Int) < pow2 32 := by
    rw [hpow32]
    apply Int.ofNat_lt.2
    have : limbBase = 2 ^ 32 := rfl
    rw [← this]
    exact hd1lt
  have hd0lo : 0 ≤ (d0 : Int) := Int.natCast_nonneg d0
  have hd0hi : (d0 : Int) < pow2 32 := by
    rw [hpow32]
    apply Int.ofNat_lt.2
    have : limbBase = 2 ^ 32 := rfl
    rw [← this]
    exact hd0lt
  have hxX : (X : Int) = x := Int.toNat_of_nonneg hx0
  have hL : x * pow2 k = ((X * 2 ^ k : Nat) : Int) := by
    rw [← hxX]
    simp [pow2]
  have hRcast : ((d0 + d1 * limbBase + d2 * limbBase ^ 2 : Nat) : Int) = d96 := by
    dsimp [d96, d64, d32]
    have hB : limbBase = 2 ^ 32 := rfl
    rw [hpow32, hB]
    rw [show (2 : Nat) = 1 + 1 by decide, Int.pow_add, Int.pow_one]
    rw [Int.add_mul]
    ac_rfl
  have hdrel : d96 = x * pow2 k := by
    rw [hL, ← hd_val, hRcast]
  have hdlo : pow2 95 ≤ d96 := by
    rw [hdrel, hL, ← pow2_natCast 95]
    exact Int.ofNat_le.2 hDlo
  have hdhi : d96 < pow2 96 := by
    rw [hdrel, hL, ← pow2_natCast 96]
    exact Int.ofNat_lt.2 hDhi
  have hd64_nonneg : 0 ≤ d64 := by
    dsimp [d64]
    exact Int.add_nonneg (Int.mul_nonneg (by omega) (by decide : (0 : Int) ≤ pow2 32)) hd1lo
  have hd64_lt : d64 < pow2 64 := by
    dsimp [d64]
    have hd32le : d32 ≤ pow2 32 - 1 := by omega
    have hd1le : (d1 : Int) ≤ pow2 32 - 1 := by omega
    have h1 : d32 * pow2 32 ≤ (pow2 32 - 1) * pow2 32 :=
      Int.mul_le_mul_of_nonneg_right hd32le (by decide : (0 : Int) ≤ pow2 32)
    have hconst : (pow2 32 - 1) * pow2 32 + (pow2 32 - 1) = pow2 64 - 1 := by decide
    omega
  have hyin_nonneg : 0 ≤ recipStage32 d32 * pow2 32 := by
    exact Int.mul_nonneg (recipStage32_bounds d32).1 (by decide)
  have hyin_lt : recipStage32 d32 * pow2 32 < pow2 64 := by
    have hz := recipStage32_bounds d32
    have h1 : recipStage32 d32 * pow2 32 ≤ (pow2 32 - 1) * pow2 32 :=
      Int.mul_le_mul_of_nonneg_right (by omega : recipStage32 d32 ≤ pow2 32 - 1)
        (by decide : (0 : Int) ≤ pow2 32)
    have hconst : (pow2 32 - 1) * pow2 32 = pow2 64 - pow2 32 := by decide
    omega
  have hyb := recipStage64_bounds hd64_nonneg hd64_lt hyin_nonneg hyin_lt
  have hy0 : 0 ≤ y := hyb.1
  have hy64 : y ≤ pow2 64 := by omega
  have hEtight := recipStageFinal_input_residual_tight4 hd32lo hd32hi
    hd1lo hd1hi hd0lo hd0hi
  have hconst : (171 : Int) * pow2 118 ≤ 225 * pow2 118 + 32 * pow2 107 := by
    have h1 : (171 : Int) * pow2 118 ≤ 225 * pow2 118 :=
      Int.mul_le_mul_of_nonneg_right (by decide : (171 : Int) ≤ 225)
        (Int.le_of_lt (pow2_pos 118))
    have h2 : 0 ≤ (32 : Int) * pow2 107 :=
      Int.mul_nonneg (by decide) (Int.le_of_lt (pow2_pos 107))
    omega
  have hE : -(225 * pow2 118 + 32 * pow2 107) ≤ d96 * y - pow2 158 ∧
      d96 * y - pow2 158 ≤ 225 * pow2 118 + 32 * pow2 107 := by
    dsimp [d96, y, d64, d32]
    dsimp [d96, y, d64, d32] at hEtight
    constructor <;> omega
  have hR_eq : R = recipStageFinal d96 y := rfl
  have hRb := recipStageFinal_bounds128 hdlo hdhi hy0 hy64 hE
  have hR0 : 0 ≤ R := by rw [hR_eq]; exact hRb.1
  have hRle : R ≤ pow2 127 := by
    rw [hR_eq]
    exact recipStageFinal_le_127 hdlo hdhi hy0 hy64
  have hRpow_nonneg : 0 ≤ R * pow2 k :=
    Int.mul_nonneg hR0 (Int.le_of_lt (pow2_pos k))
  have ha_ub : a ≤ pow2 95 - 1 := by
    have hp : (1 : Int) ≤ pow2 95 := by
      have := pow2_pos 95
      omega
    omega
  have ha_lb : -pow2 95 ≤ a := halo
  have hkpow_le : pow2 k ≤ pow2 31 := by
    have hk31' : k ≤ 31 := hk31
    have hpow : pow2 31 = pow2 k * pow2 (31 - k) := by
      rw [pow2_mul_pow2 k (31 - k)]
      congr 1
      omega
    have hge1 : (1 : Int) ≤ pow2 (31 - k) := by
      have := pow2_pos (31 - k)
      omega
    calc
      pow2 k = pow2 k * 1 := by rw [Int.mul_one]
      _ ≤ pow2 k * pow2 (31 - k) :=
        Int.mul_le_mul_of_nonneg_left hge1 (Int.le_of_lt (pow2_pos k))
      _ = pow2 31 := hpow.symm
  have hRk_ub : R * pow2 k ≤ pow2 127 * pow2 31 := by
    have h1 : R * pow2 k ≤ pow2 127 * pow2 k :=
      Int.mul_le_mul_of_nonneg_right hRle (Int.le_of_lt (pow2_pos k))
    have h2 : pow2 127 * pow2 k ≤ pow2 127 * pow2 31 :=
      Int.mul_le_mul_of_nonneg_left hkpow_le (Int.le_of_lt (pow2_pos 127))
    exact Int.le_trans h1 h2
  have hRk_nonneg : 0 ≤ R * pow2 k := hRpow_nonneg
  have hP_ub : a * R * pow2 k ≤ pow2 253 - pow2 158 := by
    have hmul1 : a * (R * pow2 k) ≤ (pow2 95 - 1) * (R * pow2 k) :=
      Int.mul_le_mul_of_nonneg_right ha_ub hRk_nonneg
    have hmul2 : (pow2 95 - 1) * (R * pow2 k) ≤ (pow2 95 - 1) * (pow2 127 * pow2 31) :=
      Int.mul_le_mul_of_nonneg_left hRk_ub (by
        have hp : (0 : Int) ≤ pow2 95 := Int.le_of_lt (pow2_pos 95)
        omega)
    have hpow : pow2 127 * pow2 31 = pow2 158 := by
      rw [pow2_mul_pow2 127 31]
    have hconst : (pow2 95 - 1) * pow2 158 = pow2 253 - pow2 158 := by
      rw [Int.sub_mul, Int.one_mul, pow2_mul_pow2 95 158]
    have hreassoc : a * R * pow2 k = a * (R * pow2 k) := by ac_rfl
    rw [hreassoc]
    calc
      a * (R * pow2 k) ≤ (pow2 95 - 1) * (R * pow2 k) := hmul1
      _ ≤ (pow2 95 - 1) * (pow2 127 * pow2 31) := hmul2
      _ = (pow2 95 - 1) * pow2 158 := by rw [hpow]
      _ = pow2 253 - pow2 158 := hconst
  have hP_lb : -pow2 253 ≤ a * R * pow2 k := by
    have hmul1 : (-pow2 95) * (R * pow2 k) ≤ a * (R * pow2 k) :=
      Int.mul_le_mul_of_nonneg_right ha_lb hRk_nonneg
    have hmul2 : (-pow2 95) * (pow2 127 * pow2 31) ≤ (-pow2 95) * (R * pow2 k) := by
      have hneg : (-pow2 95) ≤ 0 := by
        have := pow2_pos 95
        omega
      exact Int.mul_le_mul_of_nonpos_left hneg hRk_ub
    have hpow : pow2 127 * pow2 31 = pow2 158 := by rw [pow2_mul_pow2 127 31]
    have hconst : (-pow2 95) * pow2 158 = -pow2 253 := by
      rw [Int.neg_mul, pow2_mul_pow2 95 158]
    have hreassoc : a * R * pow2 k = a * (R * pow2 k) := by ac_rfl
    rw [hreassoc]
    calc
      -pow2 253 = (-pow2 95) * pow2 158 := hconst.symm
      _ = (-pow2 95) * (pow2 127 * pow2 31) := by rw [hpow]
      _ ≤ (-pow2 95) * (R * pow2 k) := hmul2
      _ ≤ a * (R * pow2 k) := hmul1
  have hRlt : R < pow2 128 := by
    rw [hR_eq]
    exact hRb.2
  exact ⟨hk1, hk31, hP_lb, hP_ub, hR0, hRlt⟩

theorem fxpMulRecipCompiledModel_representable {a x : Int}
    (hxlo : pow2 64 ≤ x) (hxhi : x < pow2 95)
    (halo : -pow2 95 ≤ a) (hahi : a < pow2 95) :
    Representable 96 (fxpMulRecipCompiledModel a x) := by
  have hx0 : 0 ≤ x := by
    have hp : (0 : Int) < pow2 64 := pow2_pos 64
    omega
  let X := x.toNat
  have hXlo : 2 ^ 64 ≤ X := by
    have hcast : ((2 ^ 64 : Nat) : Int) = pow2 64 := (pow2_natCast 64).symm
    have htmp : ((2 ^ 64 : Nat) : Int) ≤ x := by rwa [hcast]
    exact (Int.le_toNat (n := 2 ^ 64) hx0).2 htmp
  have hXhi : X < 2 ^ 95 := by
    have hcast : ((2 ^ 95 : Nat) : Int) = pow2 95 := (pow2_natCast 95).symm
    have htmp : x < ((2 ^ 95 : Nat) : Int) := by rwa [hcast]
    exact (Int.toNat_lt hx0).2 htmp
  let sx0 := X % limbBase
  let sx1 := (X / limbBase) % limbBase
  let sx2 := (X / limbBase ^ 2) % limbBase
  let p := fxpBitlen96C sx0 sx1 sx2
  let k := 96 - p
  let dList := fxpShl96Lt96C sx0 sx1 sx2 k
  let d := tripleOfList dList
  let d0 := d.1
  let d1 := d.2.1
  let d2 := d.2.2
  let d32 : Int := (d2 : Int)
  let d64 : Int := d32 * pow2 32 + (d1 : Int)
  let d96 : Int := d64 * pow2 32 + (d0 : Int)
  let y : Int := recipStage64 d64 (recipStage32 d32 * pow2 32)
  let R : Int := fxpRecipFastR d32 d64 d96
  have hB2 : limbBase ^ 2 = 2 ^ 64 := by
    rw [show limbBase = 2 ^ 32 from rfl, ← Nat.pow_mul]
  have hB3 : limbBase ^ 3 = 2 ^ 96 := by
    rw [show limbBase = 2 ^ 32 from rfl, ← Nat.pow_mul]
  have hX_lt_B3 : X < limbBase ^ 3 := by rw [hB3]; omega
  have hXne : X ≠ 0 := by omega
  let b := Nat.log2 X
  have hp_eq : p = b + 1 := by
    dsimp [p, b, sx0, sx1, sx2]
    exact fxpBitlen96C_eq_log2_of_top hXlo hXhi
  have hb_ge : 64 ≤ b :=
    (Nat.le_log2 (n := X) (k := 64) hXne).2 hXlo
  have hb_lt : b < 95 :=
    (Nat.log2_lt (n := X) (k := 95) hXne).2 hXhi
  have hk_eq : k = 95 - b := by dsimp [k]; omega
  have hk1 : 1 ≤ k := by omega
  have hk31 : k ≤ 31 := by omega
  have hklt32 : k < 32 := by omega
  have hlowb : 2 ^ b ≤ X := Nat.log2_self_le hXne
  have hhighb : X < 2 ^ (b + 1) :=
    (Nat.log2_lt (n := X) (k := b + 1) hXne).1 (Nat.lt_succ_self b)
  have hDlo : 2 ^ 95 ≤ X * 2 ^ k := by
    rw [hk_eq]
    have hpow : 2 ^ b * 2 ^ (95 - b) = 2 ^ 95 := by
      rw [← Nat.pow_add]
      congr 1
      omega
    calc
      2 ^ 95 = 2 ^ b * 2 ^ (95 - b) := hpow.symm
      _ ≤ X * 2 ^ (95 - b) := Nat.mul_le_mul_right (2 ^ (95 - b)) hlowb
  have hDhi : X * 2 ^ k < 2 ^ 96 := by
    rw [hk_eq]
    have hpow : 2 ^ (b + 1) * 2 ^ (95 - b) = 2 ^ 96 := by
      rw [← Nat.pow_add]
      congr 1
      omega
    calc
      X * 2 ^ (95 - b) < 2 ^ (b + 1) * 2 ^ (95 - b) :=
        Nat.mul_lt_mul_of_pos_right hhighb (Nat.pow_pos (by decide : 0 < 2))
      _ = 2 ^ 96 := hpow
  have hdList_val : limbVal dList = X * 2 ^ k := by
    dsimp [dList, sx0, sx1, sx2]
    exact fxpShl96Lt96C_value (X := X) (n := k) hX_lt_B3 hklt32 (by rw [hB3]; exact hDhi)
  have hd_len : dList.length = 3 := rfl
  have hd_list_eq3 : dList = [d.1, d.2.1, d.2.2] := by
    dsimp [d]
    exact tripleOfList_eq_list_of_length3 hd_len
  have hd_val : d0 + d1 * limbBase + d2 * limbBase ^ 2 = X * 2 ^ k := by
    have htriple : d0 + d1 * limbBase + d2 * limbBase ^ 2 = limbVal dList := by
      dsimp [d0, d1, d2, d]
      exact tripleOfList_val_eq_limbVal hd_list_eq3
    rw [htriple, hdList_val]
  have hdList_bounds := fxpShl96Lt96C_bounds (a0 := sx0) (a1 := sx1) (a2 := sx2)
    (n := k)
    (by dsimp [sx0]; exact Nat.mod_lt X (by decide : 0 < limbBase))
    (by dsimp [sx1]; exact Nat.mod_lt _ (by decide : 0 < limbBase))
    (by dsimp [sx2]; exact Nat.mod_lt _ (by decide : 0 < limbBase)) hklt32
  have hd_bounds : d0 < limbBase ∧ d1 < limbBase ∧ d2 < limbBase := by
    dsimp [d0, d1, d2, d]
    exact tripleOfList_bounds hdList_bounds
  have hd0lt : d0 < limbBase := hd_bounds.1
  have hd1lt : d1 < limbBase := hd_bounds.2.1
  have hd2lt : d2 < limbBase := hd_bounds.2.2
  have hrem_lt : d0 + d1 * limbBase < limbBase ^ 2 := by
    rw [Nat.pow_two]
    have hx0 : d0 ≤ limbBase - 1 := by omega
    have hx1 : d1 ≤ limbBase - 1 := by omega
    have hmul : limbBase * d1 ≤ limbBase * (limbBase - 1) :=
      Nat.mul_le_mul_left limbBase hx1
    have hconst : limbBase * (limbBase - 1) + (limbBase - 1) + 1 = limbBase * limbBase := by
      have hB1 : limbBase - 1 + 1 = limbBase := Nat.sub_add_cancel (by decide)
      calc
        limbBase * (limbBase - 1) + (limbBase - 1) + 1 =
            limbBase * (limbBase - 1) + ((limbBase - 1) + 1) := by omega
        _ = limbBase * (limbBase - 1) + limbBase := by rw [hB1]
        _ = limbBase * (limbBase - 1) + limbBase * 1 := by rw [Nat.mul_one]
        _ = limbBase * ((limbBase - 1) + 1) := by rw [Nat.mul_add]
        _ = limbBase * limbBase := by rw [hB1]
    have hcomm : d1 * limbBase = limbBase * d1 := Nat.mul_comm d1 limbBase
    omega
  have hd2lo : 2 ^ 31 ≤ d2 := by
    by_cases h : d2 < 2 ^ 31
    · exfalso
      have hd2le : d2 + 1 ≤ 2 ^ 31 := by omega
      have hDlt : X * 2 ^ k < 2 ^ 95 := by
        rw [← hd_val]
        have hsplit : d0 + d1 * limbBase + d2 * limbBase ^ 2 =
            d2 * limbBase ^ 2 + (d0 + d1 * limbBase) := by ac_rfl
        rw [hsplit]
        have hlt : d2 * limbBase ^ 2 + (d0 + d1 * limbBase) <
            (d2 + 1) * limbBase ^ 2 := by
          have h1 : d0 + d1 * limbBase < limbBase ^ 2 := hrem_lt
          have h2 : (d2 + 1) * limbBase ^ 2 = d2 * limbBase ^ 2 + limbBase ^ 2 := by
            rw [Nat.add_mul, Nat.one_mul]
          omega
        have hle : (d2 + 1) * limbBase ^ 2 ≤ 2 ^ 31 * limbBase ^ 2 :=
          Nat.mul_le_mul_right (limbBase ^ 2) hd2le
        have hpow : 2 ^ 31 * limbBase ^ 2 = 2 ^ 95 := by
          rw [hB2, ← Nat.pow_add]
        exact Nat.lt_of_lt_of_le hlt (by rwa [hpow] at hle)
      omega
    · omega
  have hpow31 : pow2 31 = ((2 ^ 31 : Nat) : Int) := (pow2_natCast 31).symm
  have hpow32 : pow2 32 = ((2 ^ 32 : Nat) : Int) := (pow2_natCast 32).symm
  have hd32lo : pow2 31 ≤ d32 := by
    dsimp [d32]
    rw [hpow31]
    exact Int.ofNat_le.2 hd2lo
  have hd32hi : d32 < pow2 32 := by
    dsimp [d32]
    rw [hpow32]
    apply Int.ofNat_lt.2
    have : limbBase = 2 ^ 32 := rfl
    rw [← this]
    exact hd2lt
  have hd1lo : 0 ≤ (d1 : Int) := Int.natCast_nonneg d1
  have hd1hi : (d1 : Int) < pow2 32 := by
    rw [hpow32]
    apply Int.ofNat_lt.2
    have : limbBase = 2 ^ 32 := rfl
    rw [← this]
    exact hd1lt
  have hd0lo : 0 ≤ (d0 : Int) := Int.natCast_nonneg d0
  have hd0hi : (d0 : Int) < pow2 32 := by
    rw [hpow32]
    apply Int.ofNat_lt.2
    have : limbBase = 2 ^ 32 := rfl
    rw [← this]
    exact hd0lt
  have hxX : (X : Int) = x := Int.toNat_of_nonneg hx0
  have hL : x * pow2 k = ((X * 2 ^ k : Nat) : Int) := by
    rw [← hxX]
    simp [pow2]
  have hRcast : ((d0 + d1 * limbBase + d2 * limbBase ^ 2 : Nat) : Int) = d96 := by
    dsimp [d96, d64, d32]
    have hB : limbBase = 2 ^ 32 := rfl
    rw [hpow32, hB]
    rw [show (2 : Nat) = 1 + 1 by decide, Int.pow_add, Int.pow_one]
    rw [Int.add_mul]
    ac_rfl
  have hdrel : d96 = x * pow2 k := by
    rw [hL, ← hd_val, hRcast]
  have hdlo : pow2 95 ≤ d96 := by
    rw [hdrel, hL, ← pow2_natCast 95]
    exact Int.ofNat_le.2 hDlo
  have hdhi : d96 < pow2 96 := by
    rw [hdrel, hL, ← pow2_natCast 96]
    exact Int.ofNat_lt.2 hDhi
  have hd64_nonneg : 0 ≤ d64 := by
    dsimp [d64]
    exact Int.add_nonneg (Int.mul_nonneg (by omega) (by decide : (0 : Int) ≤ pow2 32)) hd1lo
  have hd64_lt : d64 < pow2 64 := by
    dsimp [d64]
    have hd32le : d32 ≤ pow2 32 - 1 := by omega
    have hd1le : (d1 : Int) ≤ pow2 32 - 1 := by omega
    have h1 : d32 * pow2 32 ≤ (pow2 32 - 1) * pow2 32 :=
      Int.mul_le_mul_of_nonneg_right hd32le (by decide : (0 : Int) ≤ pow2 32)
    have hconst : (pow2 32 - 1) * pow2 32 + (pow2 32 - 1) = pow2 64 - 1 := by decide
    omega
  have hyin_nonneg : 0 ≤ recipStage32 d32 * pow2 32 := by
    exact Int.mul_nonneg (recipStage32_bounds d32).1 (by decide)
  have hyin_lt : recipStage32 d32 * pow2 32 < pow2 64 := by
    have hz := recipStage32_bounds d32
    have h1 : recipStage32 d32 * pow2 32 ≤ (pow2 32 - 1) * pow2 32 :=
      Int.mul_le_mul_of_nonneg_right (by omega : recipStage32 d32 ≤ pow2 32 - 1)
        (by decide : (0 : Int) ≤ pow2 32)
    have hconst : (pow2 32 - 1) * pow2 32 = pow2 64 - pow2 32 := by decide
    omega
  have hyb := recipStage64_bounds hd64_nonneg hd64_lt hyin_nonneg hyin_lt
  have hy0 : 0 ≤ y := hyb.1
  have hy64 : y ≤ pow2 64 := by omega
  have hEtight := recipStageFinal_input_residual_tight4 hd32lo hd32hi
    hd1lo hd1hi hd0lo hd0hi
  have hconst : (171 : Int) * pow2 118 ≤ 225 * pow2 118 + 32 * pow2 107 := by
    have h1 : (171 : Int) * pow2 118 ≤ 225 * pow2 118 :=
      Int.mul_le_mul_of_nonneg_right (by decide : (171 : Int) ≤ 225)
        (Int.le_of_lt (pow2_pos 118))
    have h2 : 0 ≤ (32 : Int) * pow2 107 :=
      Int.mul_nonneg (by decide) (Int.le_of_lt (pow2_pos 107))
    omega
  have hE : -(225 * pow2 118 + 32 * pow2 107) ≤ d96 * y - pow2 158 ∧
      d96 * y - pow2 158 ≤ 225 * pow2 118 + 32 * pow2 107 := by
    dsimp [d96, y, d64, d32]
    dsimp [d96, y, d64, d32] at hEtight
    constructor <;> omega
  have hR_eq : R = recipStageFinal d96 y := rfl
  have hRb := recipStageFinal_bounds128 hdlo hdhi hy0 hy64 hE
  have hR0 : 0 ≤ R := by rw [hR_eq]; exact hRb.1
  have hRle : R ≤ pow2 127 := by
    rw [hR_eq]
    exact recipStageFinal_le_127 hdlo hdhi hy0 hy64
  have hRpow_nonneg : 0 ≤ R * pow2 k :=
    Int.mul_nonneg hR0 (Int.le_of_lt (pow2_pos k))
  have ha_ub : a ≤ pow2 95 - 1 := by
    have hp : (1 : Int) ≤ pow2 95 := by
      have := pow2_pos 95
      omega
    omega
  have ha_lb : -pow2 95 ≤ a := halo
  have hkpow_le : pow2 k ≤ pow2 31 := by
    have hk31' : k ≤ 31 := hk31
    have hpow : pow2 31 = pow2 k * pow2 (31 - k) := by
      rw [pow2_mul_pow2 k (31 - k)]
      congr 1
      omega
    have hge1 : (1 : Int) ≤ pow2 (31 - k) := by
      have := pow2_pos (31 - k)
      omega
    calc
      pow2 k = pow2 k * 1 := by rw [Int.mul_one]
      _ ≤ pow2 k * pow2 (31 - k) :=
        Int.mul_le_mul_of_nonneg_left hge1 (Int.le_of_lt (pow2_pos k))
      _ = pow2 31 := hpow.symm
  have hRk_ub : R * pow2 k ≤ pow2 127 * pow2 31 := by
    have h1 : R * pow2 k ≤ pow2 127 * pow2 k :=
      Int.mul_le_mul_of_nonneg_right hRle (Int.le_of_lt (pow2_pos k))
    have h2 : pow2 127 * pow2 k ≤ pow2 127 * pow2 31 :=
      Int.mul_le_mul_of_nonneg_left hkpow_le (Int.le_of_lt (pow2_pos 127))
    exact Int.le_trans h1 h2
  have hRk_nonneg : 0 ≤ R * pow2 k := hRpow_nonneg
  have hP_ub : a * R * pow2 k ≤ pow2 253 - pow2 158 := by
    have hmul1 : a * (R * pow2 k) ≤ (pow2 95 - 1) * (R * pow2 k) :=
      Int.mul_le_mul_of_nonneg_right ha_ub hRk_nonneg
    have hmul2 : (pow2 95 - 1) * (R * pow2 k) ≤ (pow2 95 - 1) * (pow2 127 * pow2 31) :=
      Int.mul_le_mul_of_nonneg_left hRk_ub (by
        have hp : (0 : Int) ≤ pow2 95 := Int.le_of_lt (pow2_pos 95)
        omega)
    have hpow : pow2 127 * pow2 31 = pow2 158 := by
      rw [pow2_mul_pow2 127 31]
    have hconst : (pow2 95 - 1) * pow2 158 = pow2 253 - pow2 158 := by
      rw [Int.sub_mul, Int.one_mul, pow2_mul_pow2 95 158]
    have hreassoc : a * R * pow2 k = a * (R * pow2 k) := by ac_rfl
    rw [hreassoc]
    calc
      a * (R * pow2 k) ≤ (pow2 95 - 1) * (R * pow2 k) := hmul1
      _ ≤ (pow2 95 - 1) * (pow2 127 * pow2 31) := hmul2
      _ = (pow2 95 - 1) * pow2 158 := by rw [hpow]
      _ = pow2 253 - pow2 158 := hconst
  have hP_lb : -pow2 253 ≤ a * R * pow2 k := by
    have hmul1 : (-pow2 95) * (R * pow2 k) ≤ a * (R * pow2 k) :=
      Int.mul_le_mul_of_nonneg_right ha_lb hRk_nonneg
    have hmul2 : (-pow2 95) * (pow2 127 * pow2 31) ≤ (-pow2 95) * (R * pow2 k) := by
      have hneg : (-pow2 95) ≤ 0 := by
        have := pow2_pos 95
        omega
      exact Int.mul_le_mul_of_nonpos_left hneg hRk_ub
    have hpow : pow2 127 * pow2 31 = pow2 158 := by rw [pow2_mul_pow2 127 31]
    have hconst : (-pow2 95) * pow2 158 = -pow2 253 := by
      rw [Int.neg_mul, pow2_mul_pow2 95 158]
    have hreassoc : a * R * pow2 k = a * (R * pow2 k) := by ac_rfl
    rw [hreassoc]
    calc
      -pow2 253 = (-pow2 95) * pow2 158 := hconst.symm
      _ = (-pow2 95) * (pow2 127 * pow2 31) := by rw [hpow]
      _ ≤ (-pow2 95) * (R * pow2 k) := hmul2
      _ ≤ a * (R * pow2 k) := hmul1
  let out := roundShiftEven 158 (a * R * pow2 k)
  have hround : -pow2 157 ≤ a * R * pow2 k - out * pow2 158 ∧
      a * R * pow2 k - out * pow2 158 ≤ pow2 157 := by
    dsimp [out]
    exact roundShiftEven_error 158 (by decide) (a * R * pow2 k)
  have hpow158 : pow2 158 = 2 * pow2 157 := pow2_succ_eq 158 (by decide)
  have hout_ub : out < pow2 95 := by
    by_cases hge : pow2 95 ≤ out
    · exfalso
      have hmul := Int.mul_le_mul_of_nonneg_right hge
        (Int.le_of_lt (pow2_pos 158))
      have h158 : pow2 95 * pow2 158 = pow2 253 := by
        rw [pow2_mul_pow2 95 158]
      have hlt : out * pow2 158 ≤ pow2 253 - pow2 157 := by omega
      have h157pos : (0 : Int) < pow2 157 := pow2_pos 157
      omega
    · omega
  have hout_lb : -pow2 95 ≤ out := by
    by_cases hlt : out < -pow2 95
    · exfalso
      have hle : out ≤ -pow2 95 - 1 := by omega
      have hmul := Int.mul_le_mul_of_nonneg_right hle
        (Int.le_of_lt (pow2_pos 158))
      have hneg : (-pow2 95 - 1 : Int) = -(pow2 95 + 1) := by omega
      have h158 : (pow2 95 + 1) * pow2 158 = pow2 253 + pow2 158 := by
        rw [Int.add_mul, Int.one_mul, pow2_mul_pow2 95 158]
      have hmul' : out * pow2 158 ≤ -(pow2 253 + pow2 158) := by
        calc
          out * pow2 158 ≤ (-pow2 95 - 1) * pow2 158 := hmul
          _ = -((pow2 95 + 1) * pow2 158) := by rw [hneg, Int.neg_mul]
          _ = -(pow2 253 + pow2 158) := by rw [h158]
      have hP_le : a * R * pow2 k ≤ -(pow2 253 + pow2 158) + pow2 157 := by
        omega
      have hP_lt : a * R * pow2 k < -pow2 253 := by
        have hp157 : (0 : Int) < pow2 157 := pow2_pos 157
        omega
      omega
    · omega
  dsimp [fxpMulRecipCompiledModel]
  change -pow2 95 ≤ out ∧ out < pow2 95
  exact ⟨hout_lb, hout_ub⟩

end FixedPoint
