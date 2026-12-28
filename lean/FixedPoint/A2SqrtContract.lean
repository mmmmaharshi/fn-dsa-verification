import FixedPoint.A2Stage32
import FixedPoint.A2Scaling
import FixedPoint.A2Bridge
import FixedPoint.FprInvModel

set_option exponentiation.threshold 1000

namespace FixedPoint

theorem nonneg_le_of_sq_le_sq {a b : Int}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a * a ≤ b * b) : a ≤ b := by
  by_cases hab : a ≤ b
  · exact hab
  · have hba : b < a := by omega
    have hlt : b * b < a * a := Int.mul_self_lt_mul_self hb hba
    omega

theorem rsqrt_hmain_from_residual {x m r : Int} {t sh : Nat}
    (hxlo : pow2 64 ≤ x) (hxhi : x < pow2 95)
    (ht_even : t % 2 = 0) (ht_le : t ≤ 30)
    (hm : m = x * pow2 t)
    (hsh : sh = 110 - t / 2)
    (hr0 : 0 ≤ r)
    (hres : -(pow2 206 + pow2 199) ≤ m * r * r - pow2 284 ∧
      m * r * r - pow2 284 ≤ pow2 206 + pow2 199) :
    41 * (pow2 206 + pow2 199) ≤ 120 * r * pow2 sh * pow2 t := by
  let D := pow2 206 + pow2 199
  let S := pow2 sh
  let T2 := pow2 t
  let R := r * S * T2
  let U := 120 * R
  let V := 41 * D
  have hxpos : 0 < x := by
    have hp : (0 : Int) < pow2 64 := pow2_pos 64
    omega
  have hSpos : 0 < S := by dsimp [S]; exact pow2_pos sh
  have hT2pos : 0 < T2 := by dsimp [T2]; exact pow2_pos t
  have hDpos : 0 < D := by
    dsimp [D]
    have h1 : (0 : Int) < pow2 206 := pow2_pos 206
    have h2 : (0 : Int) < pow2 199 := pow2_pos 199
    omega
  have hU0 : 0 ≤ U := by
    dsimp [U, R]
    exact Int.mul_nonneg (by decide : (0 : Int) ≤ 120)
      (Int.mul_nonneg (Int.mul_nonneg hr0 (Int.le_of_lt hSpos))
        (Int.le_of_lt hT2pos))
  have hV0 : 0 ≤ V := by
    dsimp [V]
    exact Int.mul_nonneg (by decide : (0 : Int) ≤ 41) (Int.le_of_lt hDpos)
  have ht2 : 2 * (t / 2) = t := by
    have h := Nat.div_add_mod t 2
    rw [ht_even] at h
    simpa using h
  have hsum : sh + sh + t = 220 := by omega
  have hpow : S * S * T2 = pow2 220 := by
    dsimp [S, T2]
    calc
      pow2 sh * pow2 sh * pow2 t = (pow2 sh * pow2 sh) * pow2 t := by rw [Int.mul_assoc]
      _ = pow2 (sh + sh) * pow2 t := by rw [pow2_mul_pow2 sh sh]
      _ = pow2 (sh + sh + t) := by rw [pow2_mul_pow2 (sh + sh) t]
      _ = pow2 220 := by rw [hsum]
  have hE : pow2 284 - D ≤ m * r * r := by
    dsimp [D]
    omega
  have hE' : pow2 284 - D ≤ x * T2 * r * r := by
    dsimp [T2]
    rw [hm] at hE
    exact hE
  have hfacpos : 0 < S * S * T2 := by
    exact Int.mul_pos (Int.mul_pos hSpos hSpos) hT2pos
  have hmul := Int.mul_le_mul_of_nonneg_right hE' (Int.le_of_lt hfacpos)
  have hRlower : (pow2 284 - D) * pow2 220 ≤ x * R * R := by
    have hL : (pow2 284 - D) * (S * S * T2) =
        (pow2 284 - D) * pow2 220 := by rw [hpow]
    have hR : x * T2 * r * r * (S * S * T2) =
        x * (r * S * T2) * (r * S * T2) := by ac_rfl
    rw [hL, hR] at hmul
    dsimp [R]
    exact hmul
  have hbig : 14400 * ((pow2 284 - D) * pow2 220) ≤ x * U * U := by
    have h1 := Int.mul_le_mul_of_nonneg_left hRlower (by decide : (0 : Int) ≤ 14400)
    have hEq : x * U * U = 14400 * (x * R * R) := by
      dsimp [U]
      have h120 : (120 : Int) * 120 = 14400 := by decide
      calc
        x * (120 * R) * (120 * R) = (120 * 120) * (x * R * R) := by ac_rfl
        _ = 14400 * (x * R * R) := by rw [h120]
    rw [hEq]
    exact h1
  have hnum : 1681 * pow2 95 * D * D ≤
      14400 * ((pow2 284 - D) * pow2 220) := by
    dsimp [D]
    decide
  have hxle : x ≤ pow2 95 := by omega
  have hD2nonneg : 0 ≤ D * D := by
    exact Int.mul_nonneg (Int.le_of_lt hDpos) (Int.le_of_lt hDpos)
  have hx_le_num : 1681 * x * D * D ≤ 1681 * pow2 95 * D * D := by
    have h1 : x * (D * D) ≤ pow2 95 * (D * D) :=
      Int.mul_le_mul_of_nonneg_right hxle hD2nonneg
    have hleft : 1681 * x * D * D = 1681 * (x * (D * D)) := by ac_rfl
    have hright : 1681 * pow2 95 * D * D = 1681 * (pow2 95 * (D * D)) := by ac_rfl
    rw [hleft, hright]
    exact Int.mul_le_mul_of_nonneg_left h1 (by decide : (0 : Int) ≤ 1681)
  have hVsq : V * V = 1681 * D * D := by
    dsimp [V]
    have h41 : (41 : Int) * 41 = 1681 := by decide
    calc
      (41 * D) * (41 * D) = (41 * 41) * (D * D) := by ac_rfl
      _ = 1681 * D * D := by rw [h41]; ac_rfl
  have hxVU : x * V * V ≤ x * U * U := by
    calc
      x * V * V = x * (V * V) := by ac_rfl
      _ = x * (1681 * D * D) := by rw [hVsq]
      _ = 1681 * x * D * D := by ac_rfl
      _ ≤ 1681 * pow2 95 * D * D := hx_le_num
      _ ≤ 14400 * ((pow2 284 - D) * pow2 220) := hnum
      _ ≤ x * U * U := hbig
  have hVsq_le_Usq : V * V ≤ U * U := by
    have h1 : x * (V * V) ≤ x * (U * U) := by
      have hxVU' : x * (V * V) ≤ x * (U * U) := by
        have hEqV : x * V * V = x * (V * V) := by ac_rfl
        have hEqU : x * U * U = x * (U * U) := by ac_rfl
        rwa [hEqV, hEqU] at hxVU
      exact hxVU'
    exact Int.le_of_mul_le_mul_left h1 hxpos
  have hVU : V ≤ U := nonneg_le_of_sq_le_sq hV0 hU0 hVsq_le_Usq
  dsimp [V, U, R, D, S, T2] at hVU
  -- normalize target
  have htarget : 41 * (pow2 206 + pow2 199) ≤ 120 * r * pow2 sh * pow2 t := by
    simpa [Int.mul_assoc] using hVU
  exact htarget


theorem rsqrt_sq_sub_three (A H : Int) :
    (A - 3 * H) * (A - 3 * H) = A * A - 6 * A * H + 9 * H * H := by
  have h := rsqrt_int_sq_sub_expand A (3 * H)
  have h2 : 2 * (A * (3 * H)) = 6 * A * H := by
    have h23 : (2 : Int) * 3 = 6 := by decide
    calc
      2 * (A * (3 * H)) = (2 * 3) * (A * H) := by ac_rfl
      _ = 6 * A * H := by rw [h23]; ac_rfl
  have h3 : (3 * H) * (3 * H) = 9 * H * H := by
    have h33 : (3 : Int) * 3 = 9 := by decide
    calc
      (3 * H) * (3 * H) = (3 * 3) * (H * H) := by ac_rfl
      _ = 9 * H * H := by rw [h33]; ac_rfl
  rw [h, h2, h3]

theorem rsqrt_sq_add_three (A H : Int) :
    (A + 3 * H) * (A + 3 * H) = A * A + 6 * A * H + 9 * H * H := by
  have h := rsqrt_int_sq_add_expand A (3 * H)
  have h2 : 2 * (A * (3 * H)) = 6 * A * H := by
    have h23 : (2 : Int) * 3 = 6 := by decide
    calc
      2 * (A * (3 * H)) = (2 * 3) * (A * H) := by ac_rfl
      _ = 6 * A * H := by rw [h23]; ac_rfl
  have h3 : (3 * H) * (3 * H) = 9 * H * H := by
    have h33 : (3 : Int) * 3 = 9 := by decide
    calc
      (3 * H) * (3 * H) = (3 * 3) * (H * H) := by ac_rfl
      _ = 9 * H * H := by rw [h33]; ac_rfl
  rw [h, h2, h3]

theorem fprSqrt_round_contract_core {x m r : Int} {t sh : Nat}
    (hxlo : pow2 64 ≤ x) (hxhi : x < pow2 95)
    (ht_even : t % 2 = 0) (ht_le : t ≤ 30)
    (hm : m = x * pow2 t)
    (hsh : sh = 110 - t / 2)
    (hr0 : 0 ≤ r)
    (hres : -(pow2 206 + pow2 199) ≤ m * r * r - pow2 284 ∧
      m * r * r - pow2 284 ≤ pow2 206 + pow2 199) :
    let z := roundShiftEven sh (x * r)
    0 ≤ z ∧ (z - 2) * (z - 2) ≤ x * pow2 64 ∧
      x * pow2 64 ≤ (z + 2) * (z + 2) := by
  let D := pow2 206 + pow2 199
  let S := pow2 sh
  let H := pow2 (sh - 1)
  let A := x * r
  let P0 := x * pow2 64
  let z := roundShiftEven sh A
  let E := m * r * r - pow2 284
  let A0sq := P0 * S * S
  let F := A * A - A0sq
  have hxpos : 0 < x := by
    have hp : (0 : Int) < pow2 64 := pow2_pos 64
    omega
  have hx0 : 0 ≤ x := Int.le_of_lt hxpos
  have hSpos : 0 < S := by dsimp [S]; exact pow2_pos sh
  have hHpos : 0 < H := by dsimp [H]; exact pow2_pos (sh - 1)
  have ht2 : 2 * (t / 2) = t := by
    have h := Nat.div_add_mod t 2
    rw [ht_even] at h
    simpa using h
  have hdiv_le : t / 2 ≤ 15 := by
    exact Nat.div_le_of_le_mul (by omega : t ≤ 15 * 2)
  have hshpos : 1 ≤ sh := by omega
  have hS_eq : S = 2 * H := by
    dsimp [S, H]
    exact pow2_succ_eq sh hshpos
  have hsum : sh + sh + t = 220 := by omega
  have hpow220 : S * S * pow2 t = pow2 220 := by
    dsimp [S]
    calc
      pow2 sh * pow2 sh * pow2 t = (pow2 sh * pow2 sh) * pow2 t := by rw [Int.mul_assoc]
      _ = pow2 (sh + sh) * pow2 t := by rw [pow2_mul_pow2 sh sh]
      _ = pow2 (sh + sh + t) := by rw [pow2_mul_pow2 (sh + sh) t]
      _ = pow2 220 := by rw [hsum]
  have hA0 : 0 ≤ A := by
    dsimp [A]
    exact Int.mul_nonneg hx0 hr0
  have hround := roundShiftEven_error sh hshpos A
  have hdelta : -(H) ≤ z * S - A ∧ z * S - A ≤ H := by
    dsimp [H, S, z]
    omega
  have hz0 : 0 ≤ z := by
    by_cases hz : 0 ≤ z
    · exact hz
    · have hzle : z ≤ -1 := by omega
      have hzS : z * S ≤ -S := by
        have h := Int.mul_le_mul_of_nonneg_right hzle (Int.le_of_lt hSpos)
        have hneg : (-1 : Int) * S = -S := by rw [Int.neg_one_mul]
        rwa [hneg] at h
      have hSH : H < S := by rw [hS_eq]; omega
      have hlower := hround.2
      omega
  have hE_lo : -D ≤ E := by dsimp [D, E]; omega
  have hE_hi : E ≤ D := by dsimp [D, E]; omega
  have h284 : pow2 64 * (S * S * pow2 t) = pow2 284 := by
    rw [hpow220, pow2_mul_pow2 64 220]
  have hFrel : F * pow2 t = x * E := by
    dsimp [F, A, A0sq, P0, E]
    calc
      (x * r * (x * r) - x * pow2 64 * S * S) * pow2 t =
          x * r * (x * r) * pow2 t - x * pow2 64 * S * S * pow2 t := by
            rw [Int.sub_mul]
      _ = x * x * r * r * pow2 t - x * (pow2 64 * (S * S * pow2 t)) := by ac_rfl
      _ = x * x * r * r * pow2 t - x * pow2 284 := by rw [h284]
      _ = x * (x * pow2 t * r * r - pow2 284) := by
            rw [Int.mul_sub]
            ac_rfl
      _ = x * (m * r * r - pow2 284) := by
            rw [hm]
  have hFpos : F * pow2 t ≤ x * D := by
    have h := Int.mul_le_mul_of_nonneg_left hE_hi hx0
    rw [← hFrel] at h
    exact h
  have hFneg : -(F * pow2 t) ≤ x * D := by
    have h := Int.mul_le_mul_of_nonneg_left hE_lo hx0
    have hneg : x * (-D) = -(x * D) := by rw [Int.mul_neg]
    rw [hneg, ← hFrel] at h
    omega
  have hmain := rsqrt_hmain_from_residual hxlo hxhi ht_even ht_le hm hsh hr0 hres
  have hmain' : 41 * D ≤ 120 * r * S * pow2 t := by
    dsimp [D, S]
    exact hmain
  let XD := x * D
  have hXD0 : 0 ≤ XD := by dsimp [XD]; exact Int.mul_nonneg hx0 (Int.le_of_lt (by dsimp [D]; have := pow2_pos 206; have := pow2_pos 199; omega))
  have hmainX : 41 * XD ≤ 120 * A * S * pow2 t := by
    have h := Int.mul_le_mul_of_nonneg_left hmain' hx0
    dsimp [XD, A]
    have hleft : x * (41 * D) = 41 * (x * D) := by ac_rfl
    have hright : x * (120 * r * S * pow2 t) = 120 * (x * r) * S * pow2 t := by ac_rfl
    rwa [hleft, hright] at h
  have h90base : 90 * pow2 220 ≤ pow2 64 * pow2 206 := by decide
  have hDge : pow2 206 ≤ D := by
    dsimp [D]
    have hp : (0 : Int) < pow2 199 := pow2_pos 199
    omega
  have hprod : pow2 64 * pow2 206 ≤ x * D :=
    Int.mul_le_mul hxlo hDge (Int.le_of_lt (pow2_pos 206)) hx0
  have htiny : 90 * S * S * pow2 t ≤ XD := by
    have hbase : 90 * pow2 220 ≤ XD := Int.le_trans h90base hprod
    dsimp [XD] at hbase ⊢
    have hEq : 90 * S * S * pow2 t = 90 * pow2 220 := by
      have : S * S * pow2 t = pow2 220 := hpow220
      calc
        90 * S * S * pow2 t = 90 * (S * S * pow2 t) := by ac_rfl
        _ = 90 * pow2 220 := by rw [this]
    rwa [hEq]
  have h12AS : 4 * XD + 9 * S * S * pow2 t ≤ 12 * A * S * pow2 t := by
    have h10 : 10 * (4 * XD + 9 * S * S * pow2 t) ≤
        10 * (12 * A * S * pow2 t) := by
      have hleft : 10 * (4 * XD + 9 * S * S * pow2 t) =
          40 * XD + 90 * S * S * pow2 t := by
        rw [Int.mul_add]
        have h4 : (10 : Int) * 4 = 40 := by decide
        have h9 : (10 : Int) * 9 = 90 := by decide
        calc
          10 * (4 * XD) + 10 * (9 * S * S * pow2 t) =
              (10 * 4) * XD + (10 * 9) * (S * S * pow2 t) := by ac_rfl
          _ = 40 * XD + 90 * S * S * pow2 t := by rw [h4, h9]; ac_rfl
      have hright : 10 * (12 * A * S * pow2 t) = 120 * A * S * pow2 t := by
        have h12 : (10 : Int) * 12 = 120 := by decide
        calc
          10 * (12 * A * S * pow2 t) = (10 * 12) * (A * S * pow2 t) := by ac_rfl
          _ = 120 * A * S * pow2 t := by rw [h12]; ac_rfl
      rw [hleft, hright]
      have hmid : 40 * XD + 90 * S * S * pow2 t ≤ 41 * XD := by omega
      exact Int.le_trans hmid hmainX
    exact Int.le_of_mul_le_mul_left h10 (by decide : (0 : Int) < 10)
  have hS2H : S * S = 4 * H * H := by
    rw [hS_eq]
    have h4 : (2 : Int) * 2 = 4 := by decide
    calc
      (2 * H) * (2 * H) = (2 * 2) * (H * H) := by ac_rfl
      _ = 4 * H * H := by rw [h4]; ac_rfl
  have hAHS : A * S = 2 * A * H := by rw [hS_eq]; ac_rfl
  have hplusF : F + 9 * H * H ≤ 6 * A * H := by
    have h1 : (4 * F + 9 * S * S) * pow2 t ≤ (12 * A * S) * pow2 t := by
      have hL : (4 * F + 9 * S * S) * pow2 t =
          4 * (F * pow2 t) + 9 * (S * S * pow2 t) := by
        rw [Int.add_mul]
        ac_rfl
      have hR : (12 * A * S) * pow2 t = 12 * A * S * pow2 t := by ac_rfl
      rw [hL, hR]
      have h1a : 4 * (F * pow2 t) ≤ 4 * XD :=
        Int.mul_le_mul_of_nonneg_left hFpos (by decide : (0 : Int) ≤ 4)
      have h1b : 4 * (F * pow2 t) + 9 * (S * S * pow2 t) ≤
          4 * XD + 9 * S * S * pow2 t := by
        have hEq : 9 * (S * S * pow2 t) = 9 * S * S * pow2 t := by ac_rfl
        rw [hEq]
        omega
      exact Int.le_trans h1b h12AS
    have h2 : 4 * F + 9 * S * S ≤ 12 * A * S :=
      Int.le_of_mul_le_mul_right h1 (pow2_pos t)
    have h3 : 4 * (F + 9 * H * H) ≤ 4 * (6 * A * H) := by
      have hEqL : 4 * (F + 9 * H * H) = 4 * F + 9 * S * S := by
        have h9 : 4 * (F + 9 * H * H) = 4 * F + 36 * H * H := by
          rw [Int.mul_add]
          have h36 : (4 : Int) * 9 = 36 := by decide
          calc
            4 * F + 4 * (9 * H * H) = 4 * F + (4 * 9) * (H * H) := by ac_rfl
            _ = 4 * F + 36 * H * H := by rw [h36]; ac_rfl
        have hEqR : 9 * S * S = 36 * H * H := by
          have h1 : 9 * S * S = 9 * (S * S) := by ac_rfl
          rw [h1, hS2H]
          have h36 : (9 : Int) * 4 = 36 := by decide
          calc
            9 * (4 * H * H) = (9 * 4) * (H * H) := by ac_rfl
            _ = 36 * H * H := by rw [h36]; ac_rfl
        rw [h9, ← hEqR]
      have hEqR : 4 * (6 * A * H) = 12 * A * S := by
        have h24 : (4 : Int) * 6 = 24 := by decide
        have h12 : (12 : Int) * 2 = 24 := by decide
        calc
          4 * (6 * A * H) = (4 * 6) * (A * H) := by ac_rfl
          _ = 24 * (A * H) := by rw [h24]
          _ = (12 * 2) * (A * H) := by rw [h12]
          _ = 12 * A * (2 * H) := by ac_rfl
          _ = 12 * A * S := by rw [← hS_eq]
      rw [hEqL, hEqR]
      exact h2
    exact Int.le_of_mul_le_mul_left h3 (by decide : (0 : Int) < 4)
  have hnegF : -F + 9 * H * H ≤ 6 * A * H := by
    have h1 : (-4 * F + 9 * S * S) * pow2 t ≤ (12 * A * S) * pow2 t := by
      have hL : (-4 * F + 9 * S * S) * pow2 t =
          4 * (-(F * pow2 t)) + 9 * (S * S * pow2 t) := by
        rw [Int.add_mul]
        have hneg : (-4 * F) * pow2 t = 4 * (-(F * pow2 t)) := by
          calc
            (-4 * F) * pow2 t = (-(4 * F)) * pow2 t := by rw [Int.neg_mul 4 F]
            _ = -((4 * F) * pow2 t) := Int.neg_mul (4 * F) (pow2 t)
            _ = -(4 * (F * pow2 t)) := by ac_rfl
            _ = 4 * (-(F * pow2 t)) := (Int.mul_neg 4 (F * pow2 t)).symm
        rw [hneg]
        ac_rfl
      have hR : (12 * A * S) * pow2 t = 12 * A * S * pow2 t := by ac_rfl
      rw [hL, hR]
      have h1a : 4 * (-(F * pow2 t)) ≤ 4 * XD :=
        Int.mul_le_mul_of_nonneg_left hFneg (by decide : (0 : Int) ≤ 4)
      have h1b : 4 * (-(F * pow2 t)) + 9 * (S * S * pow2 t) ≤
          4 * XD + 9 * S * S * pow2 t := by
        have hEq : 9 * (S * S * pow2 t) = 9 * S * S * pow2 t := by ac_rfl
        rw [hEq]
        omega
      exact Int.le_trans h1b h12AS
    have h2 : -4 * F + 9 * S * S ≤ 12 * A * S :=
      Int.le_of_mul_le_mul_right h1 (pow2_pos t)
    have h3 : 4 * (-F + 9 * H * H) ≤ 4 * (6 * A * H) := by
      have hEqL : 4 * (-F + 9 * H * H) = -4 * F + 9 * S * S := by
        have h9 : 4 * (-F + 9 * H * H) = -4 * F + 36 * H * H := by
          rw [Int.mul_add]
          have hneg : 4 * -F = -4 * F := by
            rw [Int.mul_neg]
            rw [Int.neg_mul]
          have h36 : (4 : Int) * 9 = 36 := by decide
          calc
            4 * -F + 4 * (9 * H * H) = -4 * F + (4 * 9) * (H * H) := by
              rw [hneg]; ac_rfl
            _ = -4 * F + 36 * H * H := by rw [h36]; ac_rfl
        have hEqR : 9 * S * S = 36 * H * H := by
          have h1 : 9 * S * S = 9 * (S * S) := by ac_rfl
          rw [h1, hS2H]
          have h36 : (9 : Int) * 4 = 36 := by decide
          calc
            9 * (4 * H * H) = (9 * 4) * (H * H) := by ac_rfl
            _ = 36 * H * H := by rw [h36]; ac_rfl
        rw [h9, ← hEqR]
      have hEqR : 4 * (6 * A * H) = 12 * A * S := by
        have h24 : (4 : Int) * 6 = 24 := by decide
        have h12 : (12 : Int) * 2 = 24 := by decide
        calc
          4 * (6 * A * H) = (4 * 6) * (A * H) := by ac_rfl
          _ = 24 * (A * H) := by rw [h24]
          _ = (12 * 2) * (A * H) := by rw [h12]
          _ = 12 * A * (2 * H) := by ac_rfl
          _ = 12 * A * S := by rw [← hS_eq]
      rw [hEqL, hEqR]
      exact h2
    exact Int.le_of_mul_le_mul_left h3 (by decide : (0 : Int) < 4)
  have hlower_sq : (A - 3 * H) * (A - 3 * H) ≤ A0sq := by
    have hEq : A0sq - (A - 3 * H) * (A - 3 * H) =
        -F + 6 * A * H - 9 * H * H := by
      dsimp [F, A0sq]
      rw [rsqrt_sq_sub_three]
      omega
    omega
  have hupper_sq : A0sq ≤ (A + 3 * H) * (A + 3 * H) := by
    have hEq : (A + 3 * H) * (A + 3 * H) - A0sq =
        F + 6 * A * H + 9 * H * H := by
      dsimp [F, A0sq]
      rw [rsqrt_sq_add_three]
      omega
    have hH2 : 0 ≤ H * H :=
      Int.mul_nonneg (Int.le_of_lt hHpos) (Int.le_of_lt hHpos)
    have hbase : 0 ≤ F + 6 * A * H + 9 * H * H := by
      have h1 : 9 * H * H ≤ F + 6 * A * H := by omega
      have h2 : 0 ≤ 9 * H * H := by
        have hEq : 9 * H * H = 9 * (H * H) := by ac_rfl
        rw [hEq]
        exact Int.mul_nonneg (by decide : (0 : Int) ≤ 9) hH2
      omega
    omega
  have hscale2 : A0sq = P0 * S * S := rfl
  -- Upper contract inequality.
  have hz_upper : P0 * S * S ≤ ((z + 2) * S) * ((z + 2) * S) := by
    have h1 : A0sq ≤ ((A + 3 * H) * (A + 3 * H)) := hupper_sq
    have hle : A + 3 * H ≤ (z + 2) * S := by
      have hd := hdelta.1
      have hS2 : S = 2 * H := hS_eq
      have : (z + 2) * S = z * S + 2 * S := by rw [Int.add_mul]
      rw [this]
      have h2S : 2 * S = 4 * H := by rw [hS2]; ac_rfl
      omega
    have hnonnegA : 0 ≤ A + 3 * H := by
      have hA3 : 0 ≤ 3 * H := Int.mul_nonneg (by decide : (0 : Int) ≤ 3) (Int.le_of_lt hHpos)
      omega
    have hnonnegZ : 0 ≤ (z + 2) * S := by
      have hz2 : 0 ≤ z + 2 := by omega
      exact Int.mul_nonneg hz2 (Int.le_of_lt hSpos)
    have hsq := Int.mul_le_mul hle hle hnonnegA hnonnegZ
    exact Int.le_trans h1 hsq
  have hupper_final : P0 ≤ (z + 2) * (z + 2) := by
    have hSsq : 0 < S * S := Int.mul_pos hSpos hSpos
    have hEqL : ((z + 2) * S) * ((z + 2) * S) = ((z + 2) * (z + 2)) * (S * S) := by ac_rfl
    have hEqP : P0 * S * S = P0 * (S * S) := by ac_rfl
    have h1 : P0 * (S * S) ≤ ((z + 2) * (z + 2)) * (S * S) := by
      rw [← hEqP, ← hEqL]
      exact hz_upper
    exact Int.le_of_mul_le_mul_right h1 hSsq
  -- Lower contract inequality.
  have hlower_final : (z - 2) * (z - 2) ≤ P0 := by
    by_cases hz2 : 2 ≤ z
    · have hzS0 : 0 ≤ (z - 2) * S := by
        have hz20 : 0 ≤ z - 2 := by omega
        exact Int.mul_nonneg hz20 (Int.le_of_lt hSpos)
      have hle : (z - 2) * S ≤ A - 3 * H := by
        have hd := hdelta.2
        have hsub : (z - 2) * S = z * S - 2 * S := by rw [Int.sub_mul]
        rw [hsub]
        have h2S : 2 * S = 4 * H := by rw [hS_eq]; ac_rfl
        omega
      have hnonnegA3 : 0 ≤ A - 3 * H := by omega
      have hsq := Int.mul_le_mul hle hle hzS0 hnonnegA3
      have h1 : ((z - 2) * (z - 2)) * (S * S) ≤ A0sq := by
        have hEqL : ((z - 2) * S) * ((z - 2) * S) =
            ((z - 2) * (z - 2)) * (S * S) := by ac_rfl
        rw [← hEqL]
        exact Int.le_trans hsq hlower_sq
      have hSsq : 0 < S * S := Int.mul_pos hSpos hSpos
      have hEqP : A0sq = P0 * (S * S) := by dsimp [A0sq]; ac_rfl
      rw [hEqP] at h1
      exact Int.le_of_mul_le_mul_right h1 hSsq
    · have hzle : z ≤ 1 := by omega
      have hzsmall : (z - 2) * (z - 2) ≤ 4 := by
        have hz0' := hz0
        have : z = 0 ∨ z = 1 := by omega
        rcases this with h | h
        · rw [h]; decide
        · rw [h]; decide
      have hP0 : 4 ≤ P0 := by
        dsimp [P0]
        have hx4 : 4 ≤ x := by
          have h4 : (4 : Int) ≤ pow2 64 := by decide
          omega
        have h4p : (4 : Int) ≤ pow2 64 := by decide
        have h := Int.mul_le_mul hx4 h4p (by decide : (0 : Int) ≤ 4) hx0
        omega
      exact Int.le_trans hzsmall hP0
  exact ⟨hz0, hlower_final, hupper_final⟩


theorem rsqrtFinal96_nonneg_of_pre {m y : Int}
    (hm0 : 0 ≤ m) (hy0 : 0 ≤ y) (hpre : RsqrtPreBound m y) :
    0 ≤ rsqrtFinal96 m y := by
  let a := Int.fdiv (m * y) (pow2 64)
  let fa := Int.fmod (m * y) (pow2 64)
  let b := Int.fdiv (a * y) (pow2 62)
  let fb := Int.fmod (a * y) (pow2 62)
  let e := 3 * pow2 94 - b
  let r := Int.fdiv (e * y) (pow2 63)
  have hd := rsqrtFinal96_decomp m y
  change a * pow2 64 + fa = m * y ∧
    0 ≤ fa ∧ fa < pow2 64 ∧
    b * pow2 62 + fb = a * y ∧
    0 ≤ fb ∧ fb < pow2 62 ∧
    r * pow2 63 + Int.fmod (e * y) (pow2 63) = e * y ∧
    0 ≤ Int.fmod (e * y) (pow2 63) ∧
    Int.fmod (e * y) (pow2 63) < pow2 63 at hd
  rcases hd with ⟨h1, hfa0, _, h2, hfb0, _, _, _, _⟩
  have hpre' := hpre
  dsimp [RsqrtPreBound] at hpre'
  have hxlt : m * y * y < pow2 221 := by
    have hp : pow2 220 + (pow2 181 + pow2 160) < pow2 221 := by decide
    omega
  have haP : a * pow2 64 ≤ m * y := by omega
  have hbP : b * pow2 62 ≤ a * y := by omega
  have hb126 : b * pow2 126 ≤ m * y * y := by
    have h1 : (b * pow2 62) * pow2 64 ≤ (a * y) * pow2 64 :=
      Int.mul_le_mul_of_nonneg_right hbP (Int.le_of_lt (pow2_pos 64))
    have h2 : (a * y) * pow2 64 = (a * pow2 64) * y := by ac_rfl
    have h3 : (a * pow2 64) * y ≤ (m * y) * y :=
      Int.mul_le_mul_of_nonneg_right haP hy0
    have h4 : (b * pow2 62) * pow2 64 = b * pow2 126 := by
      calc
        (b * pow2 62) * pow2 64 = b * (pow2 62 * pow2 64) := by ac_rfl
        _ = b * pow2 126 := by rw [pow2_mul_pow2 62 64]
    rw [h4] at h1
    exact Int.le_trans h1 (by rw [h2]; exact h3)
  have hb_lt : b < pow2 95 := by
    have hlt : b * pow2 126 < pow2 95 * pow2 126 := by
      have hpow : pow2 95 * pow2 126 = pow2 221 := by rw [pow2_mul_pow2 95 126]
      rw [hpow]
      exact Int.lt_of_le_of_lt hb126 hxlt
    exact Int.lt_of_mul_lt_mul_right hlt (Int.le_of_lt (pow2_pos 126))
  have he_pos : 0 < e := by
    dsimp [e]
    have hpow : pow2 95 < 3 * pow2 94 := by decide
    omega
  have hey0 : 0 ≤ e * y := Int.mul_nonneg (Int.le_of_lt he_pos) hy0
  dsimp [rsqrtFinal96]
  change 0 ≤ Int.fdiv (e * y) (pow2 63)
  exact Int.fdiv_nonneg hey0 (Int.le_of_lt (pow2_pos 63))


def fprSqrtT (x : Int) : Nat :=
  let X := x.toNat
  let p := Nat.log2 X + 1
  2 * ((96 - p) / 2)

def fprSqrtModel (x : Int) : Int :=
  let t := fprSqrtT x
  let m := x * pow2 t
  let y := rsqrtAfter64 (Int.fdiv m (pow2 32))
  let r := rsqrtFinal96 m y
  roundShiftEven (fprSqrtShift t) (x * r)

theorem fprSqrtT_props {x : Int}
    (hxlo : pow2 64 ≤ x) (hxhi : x < pow2 95) :
    let t := fprSqrtT x
    t % 2 = 0 ∧ t ≤ 30 ∧
      pow2 94 ≤ x * pow2 t ∧ x * pow2 t < pow2 96 := by
  let X := x.toNat
  let p := Nat.log2 X + 1
  let t := 2 * ((96 - p) / 2)
  have hx0 : 0 ≤ x := by
    have hp : (0 : Int) < pow2 64 := pow2_pos 64
    omega
  have hcast64 : ((2 ^ 64 : Nat) : Int) = pow2 64 := by
    simpa [pow2] using Int.natCast_pow 2 64
  have hcast95 : ((2 ^ 95 : Nat) : Int) = pow2 95 := by
    simpa [pow2] using Int.natCast_pow 2 95
  have hcast94 : ((2 ^ 94 : Nat) : Int) = pow2 94 := by
    simpa [pow2] using Int.natCast_pow 2 94
  have hcast96 : ((2 ^ 96 : Nat) : Int) = pow2 96 := by
    simpa [pow2] using Int.natCast_pow 2 96
  have hXlo : 2 ^ 64 ≤ X := by
    have htmp : ((2 ^ 64 : Nat) : Int) ≤ x := by
      rw [hcast64]
      exact hxlo
    exact (Int.le_toNat (n := 2 ^ 64) hx0).2 htmp
  have hXhi : X < 2 ^ 95 := by
    have htmp : x < ((2 ^ 95 : Nat) : Int) := by
      rw [hcast95]
      exact hxhi
    exact (Int.toNat_lt hx0).2 htmp
  have hXne : X ≠ 0 := by omega
  have hp_lo : 65 ≤ p := by
    dsimp [p]
    have hlog := (Nat.le_log2 (n := X) (k := 64) hXne).2 hXlo
    omega
  have hp_hi : p ≤ 95 := by
    dsimp [p]
    have hlog : Nat.log2 X < 95 :=
      (Nat.log2_lt (n := X) (k := 95) hXne).2 hXhi
    omega
  have ht_even : t % 2 = 0 := by
    dsimp [t]
    exact Nat.mul_mod_right 2 ((96 - p) / 2)
  have ht_le : t ≤ 30 := by
    have hcases : p = 65 ∨ 66 ≤ p := by omega
    rcases hcases with hp65 | hp66
    · have hsub : 96 - p = 31 := by omega
      dsimp [t]
      rw [hsub]
      decide
    · have hdiv : (96 - p) / 2 ≤ 15 :=
        Nat.div_le_of_le_mul (by omega : 96 - p ≤ 15 * 2)
      dsimp [t]
      omega
  have hdivmod := Nat.div_add_mod (96 - p) 2
  have hrem := Nat.mod_two_eq_zero_or_one (96 - p)
  have hpt : p + t = 95 ∨ p + t = 96 := by
    dsimp [t]
    omega
  have hlog_low : 2 ^ (p - 1) ≤ X := by
    have h := Nat.log2_self_le hXne
    have hp1 : p - 1 = Nat.log2 X := by dsimp [p]
    rwa [hp1]
  have hlog_high : X < 2 ^ p := by
    dsimp [p]
    exact (Nat.log2_lt (n := X) (k := Nat.log2 X + 1) hXne).1
      (Nat.lt_succ_self _)
  have hm_lo_nat : 2 ^ 94 ≤ X * 2 ^ t := by
    have h1 : 2 ^ (p - 1) * 2 ^ t ≤ X * 2 ^ t :=
      Nat.mul_le_mul hlog_low (Nat.le_refl _)
    have h2 : 2 ^ (p - 1) * 2 ^ t = 2 ^ ((p - 1) + t) :=
      (Nat.pow_add 2 (p - 1) t).symm
    have hle : 94 ≤ (p - 1) + t := by omega
    have h3 : 2 ^ 94 ≤ 2 ^ ((p - 1) + t) :=
      Nat.pow_le_pow_right (by decide : 0 < 2) hle
    exact Nat.le_trans h3 (by rw [← h2]; exact h1)
  have hm_hi_nat : X * 2 ^ t < 2 ^ 96 := by
    have h1 : X * 2 ^ t < 2 ^ p * 2 ^ t :=
      Nat.mul_lt_mul_of_pos_right hlog_high (Nat.pow_pos (by decide : 0 < 2))
    have h2 : 2 ^ p * 2 ^ t = 2 ^ (p + t) :=
      (Nat.pow_add 2 p t).symm
    have hle : p + t ≤ 96 := by omega
    have h3 : 2 ^ (p + t) ≤ 2 ^ 96 :=
      Nat.pow_le_pow_right (by decide : 0 < 2) hle
    exact Nat.lt_of_lt_of_le (by rwa [h2] at h1) h3
  have hXeq : (X : Int) = x := Int.toNat_of_nonneg hx0
  have hpowcast : ((2 ^ t : Nat) : Int) = pow2 t := by
    simpa [pow2] using Int.natCast_pow 2 t
  have hm_lo : pow2 94 ≤ x * pow2 t := by
    have h := (Int.ofNat_le (m := 2 ^ 94) (n := X * 2 ^ t)).2 hm_lo_nat
    rw [hcast94, Int.natCast_mul, hXeq, hpowcast] at h
    exact h
  have hm_hi : x * pow2 t < pow2 96 := by
    have h := (Int.ofNat_lt (n := X * 2 ^ t) (m := 2 ^ 96)).2 hm_hi_nat
    rw [hcast96, Int.natCast_mul, hXeq, hpowcast] at h
    exact h
  dsimp [fprSqrtT]
  exact ⟨ht_even, ht_le, hm_lo, hm_hi⟩


theorem fprSqrtModel_satisfies_contract : SqrtContract fprSqrtModel := by
  intro x hxlo hxhi
  let t := fprSqrtT x
  let m := x * pow2 t
  let y := rsqrtAfter64 (Int.fdiv m (pow2 32))
  let r := rsqrtFinal96 m y
  have hprops : t % 2 = 0 ∧ t ≤ 30 ∧
      pow2 94 ≤ m ∧ m < pow2 96 := by
    dsimp [t, m]
    exact fprSqrtT_props hxlo hxhi
  have ht_even : t % 2 = 0 := hprops.1
  have ht_le : t ≤ 30 := hprops.2.1
  have hm94 : pow2 94 ≤ m := hprops.2.2.1
  have hm96 : m < pow2 96 := hprops.2.2.2
  have hm0 : 0 ≤ m := by
    have hp : (0 : Int) < pow2 94 := pow2_pos 94
    omega
  have hy_b := rsqrtAfter64_bounds (Int.fdiv m (pow2 32))
  have hy0 : 0 ≤ y := by dsimp [y]; exact hy_b.1
  have hy64 : y < pow2 64 := by dsimp [y]; exact hy_b.2
  have hpre : RsqrtPreBound m y := by
    dsimp [y]
    exact rsqrtPreBound_of_normalized hm94 hm96
  have hr0 : 0 ≤ r := by
    dsimp [r, y]
    exact rsqrtFinal96_nonneg_of_pre hm0 hy0 hpre
  have hres : -(pow2 206 + pow2 199) ≤ m * r * r - pow2 284 ∧
      m * r * r - pow2 284 ≤ pow2 206 + pow2 199 := by
    dsimp [r, y]
    exact rsqrtFinal96_Q94_error_bound_normalized hm94 hm96
  have hcore := fprSqrt_round_contract_core
    (x := x) (m := m) (r := r) (t := t) (sh := fprSqrtShift t)
    hxlo hxhi ht_even ht_le rfl rfl hr0 hres
  simpa [fprSqrtModel, t, m, y, r] using hcore


theorem fprSqrtModel_eq_postModel {x : Int}
    (hxlo : pow2 64 ≤ x) (hxhi : x < pow2 95) :
    let t := fprSqrtT x
    let m := x * pow2 t
    let y := rsqrtAfter64 (Int.fdiv m (pow2 32))
    let r := rsqrtFinal96 m y
    fprSqrtModel x = fprSqrtPostModel x.toNat r.toNat (fprSqrtShift t) := by
  intro t m y r
  have hprops : t % 2 = 0 ∧ t ≤ 30 ∧
      pow2 94 ≤ m ∧ m < pow2 96 := by
    dsimp [t, m]
    exact fprSqrtT_props hxlo hxhi
  have hm94 : pow2 94 ≤ m := hprops.2.2.1
  have hm96 : m < pow2 96 := hprops.2.2.2
  have hm0 : 0 ≤ m := by
    have hp : (0 : Int) < pow2 94 := pow2_pos 94
    omega
  have hy_b := rsqrtAfter64_bounds (Int.fdiv m (pow2 32))
  have hy0 : 0 ≤ y := by dsimp [y]; exact hy_b.1
  have hpre : RsqrtPreBound m y := by
    dsimp [y]
    exact rsqrtPreBound_of_normalized hm94 hm96
  have hr0 : 0 ≤ r := by
    dsimp [r, y]
    exact rsqrtFinal96_nonneg_of_pre hm0 hy0 hpre
  have hx0 : 0 ≤ x := by
    have hp : (0 : Int) < pow2 64 := pow2_pos 64
    omega
  have hxnat : (x.toNat : Int) = x := Int.toNat_of_nonneg hx0
  have hrnat : (r.toNat : Int) = r := Int.toNat_of_nonneg hr0
  have hcast : ((x.toNat * r.toNat : Nat) : Int) = x * r := by
    rw [Int.natCast_mul, hxnat, hrnat]
  have hfm : fprSqrtModel x = roundShiftEven (fprSqrtShift t) (x * r) := rfl
  have hpost : fprSqrtPostModel x.toNat r.toNat (fprSqrtShift t) =
      roundShiftEven (fprSqrtShift t) ((x.toNat * r.toNat : Nat) : Int) := rfl
  rw [hfm, hpost, hcast]

end FixedPoint
