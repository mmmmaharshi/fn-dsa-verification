/-
  FixedPoint/Stage64Prop.lean

  Propagation of the verified 32-bit stage bound into the 64-bit stage:
  bounds the residual `d64 * (z32 * 2^32) - 2^127` entering
  `recipStage64`, and bounds the residual leaving `recipStage64`.
-/

import FixedPoint.BitStep32Second

namespace FixedPoint

theorem recipStage64_input_residual {d32 d1 : Int}
    (hd32lo : pow2 31 ≤ d32) (hd32hi : d32 < pow2 32)
    (hd1lo : 0 ≤ d1) (hd1hi : d1 < pow2 32) :
    -(pow2 115) ≤ (d32 * pow2 32 + d1) * (recipStage32 d32 * pow2 32) - pow2 127 ∧
      (d32 * pow2 32 + d1) * (recipStage32 d32 * pow2 32) - pow2 127 ≤ pow2 115 := by
  let z := recipStage32 d32
  let d64 := d32 * pow2 32 + d1
  let y := z * pow2 32
  change -(pow2 115) ≤ d64 * y - pow2 127 ∧ d64 * y - pow2 127 ≤ pow2 115
  have hz := recipStage32_bounds d32
  have hE := recipStage32_residual_bound_exact hd32lo hd32hi
  have hE' : -(pow2 50) ≤ d32 * z - pow2 63 ∧
      d32 * z - pow2 63 ≤ pow2 50 := by
    dsimp [z]; exact hE
  let E := d32 * z - pow2 63
  have hE_mul_lo : -(pow2 114) ≤ E * pow2 64 := by
    have hm := Int.mul_le_mul_of_nonneg_right hE'.1 (by decide : (0:Int) ≤ pow2 64)
    have heq : (-(pow2 50)) * pow2 64 = -pow2 114 := by decide
    rwa [heq] at hm
  have hE_mul_hi : E * pow2 64 ≤ pow2 114 := by
    have hm := Int.mul_le_mul_of_nonneg_right hE'.2 (by decide : (0:Int) ≤ pow2 64)
    have heq : pow2 50 * pow2 64 = pow2 114 := by decide
    rwa [heq] at hm
  have hz0 : 0 ≤ z := hz.1
  have hzP : z < pow2 32 := hz.2
  have hd1z0 : 0 ≤ d1 * z := Int.mul_nonneg hd1lo hz0
  have hd1zP : d1 * z < pow2 64 := by
    have h1 : d1 * z ≤ d1 * pow2 32 :=
      Int.mul_le_mul_of_nonneg_left (by omega) hd1lo
    have h2 : d1 * pow2 32 < pow2 32 * pow2 32 :=
      Int.mul_lt_mul_of_pos_right hd1hi (by decide : (0:Int) < pow2 32)
    have h3 := Int.lt_of_le_of_lt h1 h2
    have hq : pow2 32 * pow2 32 = pow2 64 := by decide
    rwa [hq] at h3
  have hd1z_mul_lo : 0 ≤ d1 * z * pow2 32 :=
    Int.mul_nonneg hd1z0 (by decide)
  have hd1z_mul_hi : d1 * z * pow2 32 ≤ pow2 96 := by
    have hm := Int.mul_le_mul_of_nonneg_right (by omega : d1 * z ≤ pow2 64)
      (by decide : (0:Int) ≤ pow2 32)
    have heq : pow2 64 * pow2 32 = pow2 96 := by decide
    rwa [heq] at hm
  have hid : d64 * y - pow2 127 = E * pow2 64 + d1 * z * pow2 32 := by
    have hPP : pow2 32 * pow2 32 = pow2 64 := by decide
    have h127 : pow2 63 * pow2 64 = pow2 127 := by decide
    have hd64y : d64 * y = (d32 * z) * pow2 64 + d1 * z * pow2 32 := by
      dsimp [d64, y]
      rw [Int.add_mul]
      have h1 : d32 * pow2 32 * (z * pow2 32) = d32 * z * pow2 64 := by
        calc
          d32 * pow2 32 * (z * pow2 32) = d32 * (pow2 32 * (z * pow2 32)) := by
            rw [Int.mul_assoc]
          _ = d32 * (z * (pow2 32 * pow2 32)) := by
            rw [Int.mul_left_comm (pow2 32) z (pow2 32)]
          _ = d32 * (z * pow2 64) := by rw [hPP]
          _ = d32 * z * pow2 64 := by rw [Int.mul_assoc]
      have h2 : d1 * (z * pow2 32) = d1 * z * pow2 32 := by
        rw [Int.mul_assoc]
      rw [h1, h2]
    have hEz : d32 * z = pow2 63 + E := by dsimp [E]; omega
    rw [hd64y, hEz, Int.add_mul, h127]
    omega
  rw [hid]
  constructor
  · have hc : -(pow2 115) ≤ -(pow2 114) := by decide
    omega
  · have hc : pow2 114 + pow2 96 ≤ pow2 115 := by decide
    omega


theorem recip64RemA_bounds (d y : Int) :
    0 ≤ recip64RemA d y ∧ recip64RemA d y < pow2 64 := by
  have hp : 0 < pow2 64 := by decide
  have heq : recip64RemA d y = Int.fmod (d * y) (pow2 64) := by
    have h := Int.fdiv_mul_add_fmod (d * y) (pow2 64)
    dsimp [recip64RemA]; omega
  rw [heq]
  exact ⟨Int.fmod_nonneg_of_pos _ hp, Int.fmod_lt_of_pos _ hp⟩

theorem recip64RemB_bounds (d y : Int) :
    0 ≤ recip64RemB d y ∧ recip64RemB d y < pow2 64 := by
  have hp : 0 < pow2 64 := by decide
  have heq : recip64RemB d y =
      Int.fmod (y * (pow2 64 - Int.fdiv (d * y) (pow2 64))) (pow2 64) := by
    have h := Int.fdiv_mul_add_fmod
      (y * (pow2 64 - Int.fdiv (d * y) (pow2 64))) (pow2 64)
    dsimp [recip64RemB]; omega
  rw [heq]
  exact ⟨Int.fmod_nonneg_of_pos _ hp, Int.fmod_lt_of_pos _ hp⟩

/-- Residual bound leaving `recipStage64`: if `d64` and its input word `y`
    lie in 64-bit range and `|d*y - 2^127| <= 2^115`, then
    `|d * recipStage64 d y - 2^126| <= 2^103`. -/
theorem recipStage64_output_residual {d y : Int}
    (hd0 : 0 ≤ d) (hdP : d < pow2 64)
    (hy0 : 0 ≤ y) (hyP : y < pow2 64)
    (hR : -(pow2 115) ≤ d * y - pow2 127 ∧
      d * y - pow2 127 ≤ pow2 115) :
    -(pow2 103) ≤ d * recipStage64 d y - pow2 126 ∧
      d * recipStage64 d y - pow2 126 ≤ pow2 103 := by
  let P := pow2 64
  let u := d * y
  let R := u - pow2 127
  let r := recipStage64 d y
  let X := d * r - pow2 126
  let remA := recip64RemA d y
  let remB := recip64RemB d y
  have hPpos : 0 < P := by decide
  have hP2 : P * P = pow2 128 := by dsimp [P]; decide
  have hR' : -(pow2 115) ≤ R ∧ R ≤ pow2 115 := by dsimp [R, u]; exact hR
  have hRsq : R * R ≤ pow2 230 := by
    have h := sq_le_bound hR'.1 hR'.2 (by decide : (0:Int) ≤ pow2 115)
    have hq : pow2 115 * pow2 115 = pow2 230 := by decide
    rwa [hq] at h
  have hR0 : 0 ≤ R * R := by
    by_cases h : 0 ≤ R
    · exact Int.mul_nonneg h h
    · have hn : 0 ≤ -R := by omega
      have := Int.mul_nonneg hn hn
      rwa [Int.neg_mul_neg] at this
  have hu0 : 0 ≤ u := Int.mul_nonneg hd0 hy0
  have huP : u < pow2 128 := by
    have h1 : u ≤ d * P :=
      Int.mul_le_mul_of_nonneg_left (by omega) hd0
    have h2 : d * P < P * P := Int.mul_lt_mul_of_pos_right hdP hPpos
    have h3 := Int.lt_of_le_of_lt h1 h2
    rwa [hP2] at h3
  have hrA := recip64RemA_bounds d y
  have hrB := recip64RemB_bounds d y
  have hterm1_lo : 0 ≤ u * remA := Int.mul_nonneg hu0 hrA.1
  have hterm1_hi : u * remA < pow2 192 := by
    have h1 : u * remA ≤ u * P :=
      Int.mul_le_mul_of_nonneg_left (by omega) hu0
    have h2 : u * P < pow2 128 * P :=
      Int.mul_lt_mul_of_pos_right huP hPpos
    have hq : pow2 128 * P = pow2 192 := by dsimp [P]; decide
    have h3 := Int.lt_of_le_of_lt h1 h2
    rwa [hq] at h3
  have hdB_lo : 0 ≤ d * remB := Int.mul_nonneg hd0 hrB.1
  have hterm2_lo : 0 ≤ d * remB * P :=
    Int.mul_nonneg hdB_lo (Int.le_of_lt hPpos)
  have hterm2_hi : d * remB * P < pow2 192 := by
    have h1 : d * remB < P * P := by
      have ha : d * remB ≤ d * P :=
        Int.mul_le_mul_of_nonneg_left (by omega) hd0
      have hb : d * P < P * P := Int.mul_lt_mul_of_pos_right hdP hPpos
      exact Int.lt_of_le_of_lt ha hb
    have h2 := Int.mul_lt_mul_of_pos_right h1 hPpos
    have hq : P * P * P = pow2 192 := by dsimp [P]; decide
    rwa [hq] at h2
  have hdecomp := recipStage64_decomp d y
  have hu_eq : u = pow2 127 + R := by dsimp [R, u]; omega
  have htarget : pow2 128 = P * P := hP2.symm
  have h254 : pow2 126 * pow2 128 = pow2 254 := by decide
  have hTsq : pow2 127 * pow2 127 = pow2 254 := by decide
  have hprod : (pow2 127 + R) * (pow2 127 - R) = pow2 254 - R * R := by
    calc
      (pow2 127 + R) * (pow2 127 - R) =
          pow2 127 * (pow2 127 - R) + R * (pow2 127 - R) := by
        rw [Int.add_mul]
      _ = (pow2 127 * pow2 127 - pow2 127 * R) +
          (R * pow2 127 - R * R) := by
        simp only [Int.mul_sub]
      _ = pow2 254 - R * R := by
        rw [hTsq, Int.mul_comm R (pow2 127)]
        omega
  have hmul := congrArg (fun x => d * x) hdecomp
  have hright : d * (y * (pow2 128 - u) + y * remA - remB * P) =
      u * (pow2 128 - u) + u * remA - d * remB * P := by
    rw [Int.mul_sub, Int.mul_add]
    have h1 : d * (y * (pow2 128 - u)) = u * (pow2 128 - u) := by
      dsimp [u]; rw [← Int.mul_assoc, Int.mul_comm d y]
    have h2 : d * (y * remA) = u * remA := by
      dsimp [u]; rw [← Int.mul_assoc, Int.mul_comm d y]
    have h3 : d * (remB * P) = d * remB * P := by rw [Int.mul_assoc]
    rw [h1, h2, h3]
  have hleft : d * (r * pow2 128) = P * P * X + pow2 254 := by
    have hsplit : d * (r * pow2 128) =
        (d * r) * pow2 128 := by rw [Int.mul_assoc]
    rw [hsplit]
    have hsub : (d * r) * pow2 128 =
        (d * r - pow2 126) * pow2 128 + pow2 254 := by
      rw [Int.sub_mul]
      have hc : pow2 126 * pow2 128 = pow2 254 := h254
      rw [hc]
      omega
    rw [hsub, htarget]
    have hcomm : (d * r - pow2 126) * (P * P) =
        P * P * (d * r - pow2 126) := Int.mul_comm _ _
    rw [hcomm]
  have hid : P * P * X = -(R * R) + u * remA - d * remB * P := by
    have hmain : d * (r * pow2 128) =
        u * (pow2 128 - u) + u * remA - d * remB * P := by
      calc
        d * (r * pow2 128) = d * (y * (pow2 128 - u) + y * remA - remB * P) := hmul
        _ = u * (pow2 128 - u) + u * remA - d * remB * P := hright
    rw [hleft] at hmain
    have h128 : pow2 128 = pow2 127 + pow2 127 := by decide
    have hcomp : pow2 128 - u = pow2 127 - R := by dsimp [R, u]; omega
    have hroot : u * (pow2 128 - u) = pow2 254 - R * R := by
      rw [hcomp, hu_eq, hprod]
    rw [hroot] at hmain
    omega
  have hP2pos : 0 < P * P := Int.mul_pos hPpos hPpos
  have hRHS_low : -(pow2 231) ≤ -(R * R) + u * remA - d * remB * P := by
    have hc : pow2 230 + pow2 192 ≤ pow2 231 := by decide
    omega
  have hRHS_hi : -(R * R) + u * remA - d * remB * P ≤ pow2 231 := by
    have hc : pow2 192 ≤ pow2 231 := by decide
    omega
  have hPlow : -(pow2 231) ≤ P * P * X := by rw [hid]; exact hRHS_low
  have hPhigh : P * P * X ≤ pow2 231 := by rw [hid]; exact hRHS_hi
  constructor
  · have hP103 : P * P * (-pow2 103) = -pow2 231 := by
      have hP103' : pow2 128 * (-pow2 103) = -pow2 231 := by
        rw [Int.mul_neg]
        have hq : pow2 128 * pow2 103 = pow2 231 := by decide
        rw [hq]
      rwa [hP2]
    have hm : P * P * (-pow2 103) ≤ P * P * X := by
      rw [hP103]; exact hPlow
    exact Int.le_of_mul_le_mul_left hm hP2pos
  · have hP103 : P * P * pow2 103 = pow2 231 := by
      rw [hP2]
      have hq : pow2 128 * pow2 103 = pow2 231 := by decide
      exact hq
    have hm : P * P * X ≤ P * P * pow2 103 := by
      rw [hP103]; exact hPhigh
    exact Int.le_of_mul_le_mul_left hm hP2pos


/-- Combined propagation: the verified 32-bit stage bound gives, after the
    64-bit stage, `|d64 * y3 - 2^126| <= 2^103` from `d64` low word `d1`. -/
theorem recipStage64_after_stage32_residual {d32 d1 : Int}
    (hd32lo : pow2 31 ≤ d32) (hd32hi : d32 < pow2 32)
    (hd1lo : 0 ≤ d1) (hd1hi : d1 < pow2 32) :
    -(pow2 103) ≤
      (d32 * pow2 32 + d1) *
        recipStage64 (d32 * pow2 32 + d1) (recipStage32 d32 * pow2 32) -
        pow2 126 ∧
      (d32 * pow2 32 + d1) *
        recipStage64 (d32 * pow2 32 + d1) (recipStage32 d32 * pow2 32) -
        pow2 126 ≤ pow2 103 := by
  let z := recipStage32 d32
  let d64 := d32 * pow2 32 + d1
  let y := z * pow2 32
  change -(pow2 103) ≤ d64 * recipStage64 d64 y - pow2 126 ∧
    d64 * recipStage64 d64 y - pow2 126 ≤ pow2 103
  have hz := recipStage32_bounds d32
  have hR := recipStage64_input_residual hd32lo hd32hi hd1lo hd1hi
  have hR' : -(pow2 115) ≤ d64 * y - pow2 127 ∧
      d64 * y - pow2 127 ≤ pow2 115 := by
    dsimp [z, d64, y] at hR ⊢
    exact hR
  have hd64_nonneg : 0 ≤ d64 := by
    dsimp [d64]
    exact Int.add_nonneg (Int.mul_nonneg (by
      have hp : (0:Int) ≤ pow2 31 := by decide
      omega) (by decide)) hd1lo
  have hd64_lt : d64 < pow2 64 := by
    dsimp [d64]
    have hd32le : d32 ≤ pow2 32 - 1 := by omega
    have hd1le : d1 ≤ pow2 32 - 1 := by omega
    have h1 : d32 * pow2 32 ≤ (pow2 32 - 1) * pow2 32 :=
      Int.mul_le_mul_of_nonneg_right hd32le (by decide : (0:Int) ≤ pow2 32)
    have hconst : (pow2 32 - 1) * pow2 32 + (pow2 32 - 1) = pow2 64 - 1 := by decide
    omega
  have hy_nonneg : 0 ≤ y := by
    dsimp [y]
    exact Int.mul_nonneg hz.1 (by decide)
  have hy_lt : y < pow2 64 := by
    dsimp [y]
    have h1 : z * pow2 32 ≤ (pow2 32 - 1) * pow2 32 :=
      Int.mul_le_mul_of_nonneg_right (by omega : z ≤ pow2 32 - 1)
        (by decide : (0:Int) ≤ pow2 32)
    have hconst : (pow2 32 - 1) * pow2 32 = pow2 64 - pow2 32 := by decide
    omega
  exact recipStage64_output_residual hd64_nonneg hd64_lt hy_nonneg hy_lt hR'


/-- Lift of the 64-bit residual to the full 96-bit divisor.  With
    `d96 = d64 * 2^32 + dlow`, the residual entering `recipStageFinal`
    satisfies `|d96 * y3 - 2^158| <= 2^136`. -/
theorem recipStageFinal_input_residual {d32 d1 dlow : Int}
    (hd32lo : pow2 31 ≤ d32) (hd32hi : d32 < pow2 32)
    (hd1lo : 0 ≤ d1) (hd1hi : d1 < pow2 32)
    (hdlowlo : 0 ≤ dlow) (hdlowhi : dlow < pow2 32) :
    -(pow2 136) ≤
      (((d32 * pow2 32 + d1) * pow2 32 + dlow) *
        recipStage64 (d32 * pow2 32 + d1) (recipStage32 d32 * pow2 32) -
        pow2 158) ∧
      (((d32 * pow2 32 + d1) * pow2 32 + dlow) *
        recipStage64 (d32 * pow2 32 + d1) (recipStage32 d32 * pow2 32) -
        pow2 158) ≤ pow2 136 := by
  let z := recipStage32 d32
  let d64 := d32 * pow2 32 + d1
  let y := z * pow2 32
  let y3 := recipStage64 d64 y
  let d96 := d64 * pow2 32 + dlow
  let R3 := d64 * y3 - pow2 126
  let E96 := d96 * y3 - pow2 158
  change -(pow2 136) ≤ E96 ∧ E96 ≤ pow2 136
  have hz := recipStage32_bounds d32
  have hR3 := recipStage64_after_stage32_residual hd32lo hd32hi hd1lo hd1hi
  have hR3' : -(pow2 103) ≤ R3 ∧ R3 ≤ pow2 103 := by
    dsimp [R3, d64, y3, y, z] at hR3 ⊢
    exact hR3
  have hd64_nonneg : 0 ≤ d64 := by
    dsimp [d64]
    exact Int.add_nonneg (Int.mul_nonneg (by
      have hp : (0:Int) ≤ pow2 31 := by decide
      omega) (by decide)) hd1lo
  have hd64_lt : d64 < pow2 64 := by
    dsimp [d64]
    have hd32le : d32 ≤ pow2 32 - 1 := by omega
    have hd1le : d1 ≤ pow2 32 - 1 := by omega
    have h1 : d32 * pow2 32 ≤ (pow2 32 - 1) * pow2 32 :=
      Int.mul_le_mul_of_nonneg_right hd32le (by decide : (0:Int) ≤ pow2 32)
    have hconst : (pow2 32 - 1) * pow2 32 + (pow2 32 - 1) = pow2 64 - 1 := by decide
    omega
  have hy_nonneg : 0 ≤ y := by
    dsimp [y]
    exact Int.mul_nonneg hz.1 (by decide)
  have hy_lt : y < pow2 64 := by
    dsimp [y]
    have h1 : z * pow2 32 ≤ (pow2 32 - 1) * pow2 32 :=
      Int.mul_le_mul_of_nonneg_right (by omega : z ≤ pow2 32 - 1)
        (by decide : (0:Int) ≤ pow2 32)
    have hconst : (pow2 32 - 1) * pow2 32 = pow2 64 - pow2 32 := by decide
    omega
  have hy3 := recipStage64_bounds hd64_nonneg hd64_lt hy_nonneg hy_lt
  have hy3_nonneg : 0 ≤ y3 := hy3.1
  have hy3_lt : y3 < pow2 64 := hy3.2
  have hid : E96 = R3 * pow2 32 + dlow * y3 := by
    dsimp [E96, R3, d96]
    have hconst : pow2 126 * pow2 32 = pow2 158 := by decide
    have hterm : (d64 * pow2 32) * y3 = (d64 * y3) * pow2 32 := by
      simp [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    rw [Int.add_mul, hterm]
    rw [Int.sub_mul, Int.mul_comm dlow y3, ← hconst]
    omega
  have hRmul_lo : -(pow2 135) ≤ R3 * pow2 32 := by
    have hm := Int.mul_le_mul_of_nonneg_right hR3'.1 (by decide : (0:Int) ≤ pow2 32)
    have heq : (-pow2 103) * pow2 32 = -pow2 135 := by decide
    rwa [heq] at hm
  have hRmul_hi : R3 * pow2 32 ≤ pow2 135 := by
    have hm := Int.mul_le_mul_of_nonneg_right hR3'.2 (by decide : (0:Int) ≤ pow2 32)
    have heq : pow2 103 * pow2 32 = pow2 135 := by decide
    rwa [heq] at hm
  have hlow_lo : 0 ≤ dlow * y3 := Int.mul_nonneg hdlowlo hy3_nonneg
  have hlow_hi : dlow * y3 ≤ pow2 96 := by
    have hdl_le : dlow ≤ pow2 32 := by omega
    have hy3_le : y3 ≤ pow2 64 := by omega
    have hm := Int.mul_le_mul hdl_le hy3_le hy3_nonneg
      (by decide : (0:Int) ≤ pow2 32)
    have heq : pow2 32 * pow2 64 = pow2 96 := by decide
    rwa [heq] at hm
  rw [hid]
  constructor
  · have hc : -(pow2 136) ≤ -(pow2 135) := by decide
    omega
  · have hc : pow2 135 + pow2 96 ≤ pow2 136 := by decide
    omega

theorem recipStage64_input_residual_tight {d32 d1 : Int}
    (hd32lo : pow2 31 ≤ d32) (hd32hi : d32 < pow2 32)
    (hd1lo : 0 ≤ d1) (hd1hi : d1 < pow2 32) :
    -(pow2 113) ≤ (d32 * pow2 32 + d1) * (recipStage32 d32 * pow2 32) - pow2 127 ∧
      (d32 * pow2 32 + d1) * (recipStage32 d32 * pow2 32) - pow2 127 ≤ pow2 113 := by
  let z := recipStage32 d32
  let d64 := d32 * pow2 32 + d1
  let y := z * pow2 32
  change -(pow2 113) ≤ d64 * y - pow2 127 ∧ d64 * y - pow2 127 ≤ pow2 113
  have hz := recipStage32_bounds d32
  have hE := recipStage32_residual_bound_48 hd32lo hd32hi
  have hE' : -(pow2 48) ≤ d32 * z - pow2 63 ∧
      d32 * z - pow2 63 ≤ pow2 48 := by
    dsimp [z]; exact hE
  let E := d32 * z - pow2 63
  have hE_mul_lo : -(pow2 112) ≤ E * pow2 64 := by
    have hm := Int.mul_le_mul_of_nonneg_right hE'.1 (by decide : (0:Int) ≤ pow2 64)
    have heq : (-(pow2 48)) * pow2 64 = -pow2 112 := by decide
    rwa [heq] at hm
  have hE_mul_hi : E * pow2 64 ≤ pow2 112 := by
    have hm := Int.mul_le_mul_of_nonneg_right hE'.2 (by decide : (0:Int) ≤ pow2 64)
    have heq : pow2 48 * pow2 64 = pow2 112 := by decide
    rwa [heq] at hm
  have hz0 : 0 ≤ z := hz.1
  have hzP : z < pow2 32 := hz.2
  have hd1z0 : 0 ≤ d1 * z := Int.mul_nonneg hd1lo hz0
  have hd1zP : d1 * z < pow2 64 := by
    have h1 : d1 * z ≤ d1 * pow2 32 :=
      Int.mul_le_mul_of_nonneg_left (by omega) hd1lo
    have h2 : d1 * pow2 32 < pow2 32 * pow2 32 :=
      Int.mul_lt_mul_of_pos_right hd1hi (by decide : (0:Int) < pow2 32)
    have h3 := Int.lt_of_le_of_lt h1 h2
    have hq : pow2 32 * pow2 32 = pow2 64 := by decide
    rwa [hq] at h3
  have hd1z_mul_lo : 0 ≤ d1 * z * pow2 32 :=
    Int.mul_nonneg hd1z0 (by decide)
  have hd1z_mul_hi : d1 * z * pow2 32 ≤ pow2 96 := by
    have hm := Int.mul_le_mul_of_nonneg_right (by omega : d1 * z ≤ pow2 64)
      (by decide : (0:Int) ≤ pow2 32)
    have heq : pow2 64 * pow2 32 = pow2 96 := by decide
    rwa [heq] at hm
  have hid : d64 * y - pow2 127 = E * pow2 64 + d1 * z * pow2 32 := by
    have hPP : pow2 32 * pow2 32 = pow2 64 := by decide
    have h127 : pow2 63 * pow2 64 = pow2 127 := by decide
    have hd64y : d64 * y = (d32 * z) * pow2 64 + d1 * z * pow2 32 := by
      dsimp [d64, y]
      rw [Int.add_mul]
      have h1 : d32 * pow2 32 * (z * pow2 32) = d32 * z * pow2 64 := by
        calc
          d32 * pow2 32 * (z * pow2 32) = d32 * (pow2 32 * (z * pow2 32)) := by
            rw [Int.mul_assoc]
          _ = d32 * (z * (pow2 32 * pow2 32)) := by
            rw [Int.mul_left_comm (pow2 32) z (pow2 32)]
          _ = d32 * (z * pow2 64) := by rw [hPP]
          _ = d32 * z * pow2 64 := by rw [Int.mul_assoc]
      have h2 : d1 * (z * pow2 32) = d1 * z * pow2 32 := by
        rw [Int.mul_assoc]
      rw [h1, h2]
    have hEz : d32 * z = pow2 63 + E := by dsimp [E]; omega
    rw [hd64y, hEz, Int.add_mul, h127]
    omega
  rw [hid]
  constructor
  · have hc : -(pow2 113) ≤ -(pow2 112) := by decide
    omega
  · have hc : pow2 112 + pow2 96 ≤ pow2 113 := by decide
    omega


theorem recipStage64_output_residual_tight {d y : Int}
    (hd0 : 0 ≤ d) (hdP : d < pow2 64)
    (hy0 : 0 ≤ y) (hyP : y < pow2 64)
    (hR : -(pow2 113) ≤ d * y - pow2 127 ∧
      d * y - pow2 127 ≤ pow2 113) :
    -(pow2 99) ≤ d * recipStage64 d y - pow2 126 ∧
      d * recipStage64 d y - pow2 126 ≤ pow2 99 := by
  let P := pow2 64
  let u := d * y
  let R := u - pow2 127
  let r := recipStage64 d y
  let X := d * r - pow2 126
  let remA := recip64RemA d y
  let remB := recip64RemB d y
  have hPpos : 0 < P := by decide
  have hP2 : P * P = pow2 128 := by dsimp [P]; decide
  have hR' : -(pow2 113) ≤ R ∧ R ≤ pow2 113 := by dsimp [R, u]; exact hR
  have hRsq : R * R ≤ pow2 226 := by
    have h := sq_le_bound hR'.1 hR'.2 (by decide : (0:Int) ≤ pow2 113)
    have hq : pow2 113 * pow2 113 = pow2 226 := by decide
    rwa [hq] at h
  have hR0 : 0 ≤ R * R := by
    by_cases h : 0 ≤ R
    · exact Int.mul_nonneg h h
    · have hn : 0 ≤ -R := by omega
      have := Int.mul_nonneg hn hn
      rwa [Int.neg_mul_neg] at this
  have hu0 : 0 ≤ u := Int.mul_nonneg hd0 hy0
  have huP : u < pow2 128 := by
    have h1 : u ≤ d * P :=
      Int.mul_le_mul_of_nonneg_left (by omega) hd0
    have h2 : d * P < P * P := Int.mul_lt_mul_of_pos_right hdP hPpos
    have h3 := Int.lt_of_le_of_lt h1 h2
    rwa [hP2] at h3
  have hrA := recip64RemA_bounds d y
  have hrB := recip64RemB_bounds d y
  have hterm1_lo : 0 ≤ u * remA := Int.mul_nonneg hu0 hrA.1
  have hterm1_hi : u * remA < pow2 192 := by
    have h1 : u * remA ≤ u * P :=
      Int.mul_le_mul_of_nonneg_left (by omega) hu0
    have h2 : u * P < pow2 128 * P :=
      Int.mul_lt_mul_of_pos_right huP hPpos
    have hq : pow2 128 * P = pow2 192 := by dsimp [P]; decide
    have h3 := Int.lt_of_le_of_lt h1 h2
    rwa [hq] at h3
  have hdB_lo : 0 ≤ d * remB := Int.mul_nonneg hd0 hrB.1
  have hterm2_lo : 0 ≤ d * remB * P :=
    Int.mul_nonneg hdB_lo (Int.le_of_lt hPpos)
  have hterm2_hi : d * remB * P < pow2 192 := by
    have h1 : d * remB < P * P := by
      have ha : d * remB ≤ d * P :=
        Int.mul_le_mul_of_nonneg_left (by omega) hd0
      have hb : d * P < P * P := Int.mul_lt_mul_of_pos_right hdP hPpos
      exact Int.lt_of_le_of_lt ha hb
    have h2 := Int.mul_lt_mul_of_pos_right h1 hPpos
    have hq : P * P * P = pow2 192 := by dsimp [P]; decide
    rwa [hq] at h2
  have hdecomp := recipStage64_decomp d y
  have hu_eq : u = pow2 127 + R := by dsimp [R, u]; omega
  have htarget : pow2 128 = P * P := hP2.symm
  have h254 : pow2 126 * pow2 128 = pow2 254 := by decide
  have hTsq : pow2 127 * pow2 127 = pow2 254 := by decide
  have hprod : (pow2 127 + R) * (pow2 127 - R) = pow2 254 - R * R := by
    calc
      (pow2 127 + R) * (pow2 127 - R) =
          pow2 127 * (pow2 127 - R) + R * (pow2 127 - R) := by
        rw [Int.add_mul]
      _ = (pow2 127 * pow2 127 - pow2 127 * R) +
          (R * pow2 127 - R * R) := by
        simp only [Int.mul_sub]
      _ = pow2 254 - R * R := by
        rw [hTsq, Int.mul_comm R (pow2 127)]
        omega
  have hmul := congrArg (fun x => d * x) hdecomp
  have hright : d * (y * (pow2 128 - u) + y * remA - remB * P) =
      u * (pow2 128 - u) + u * remA - d * remB * P := by
    rw [Int.mul_sub, Int.mul_add]
    have h1 : d * (y * (pow2 128 - u)) = u * (pow2 128 - u) := by
      dsimp [u]; rw [← Int.mul_assoc, Int.mul_comm d y]
    have h2 : d * (y * remA) = u * remA := by
      dsimp [u]; rw [← Int.mul_assoc, Int.mul_comm d y]
    have h3 : d * (remB * P) = d * remB * P := by rw [Int.mul_assoc]
    rw [h1, h2, h3]
  have hleft : d * (r * pow2 128) = P * P * X + pow2 254 := by
    have hsplit : d * (r * pow2 128) =
        (d * r) * pow2 128 := by rw [Int.mul_assoc]
    rw [hsplit]
    have hsub : (d * r) * pow2 128 =
        (d * r - pow2 126) * pow2 128 + pow2 254 := by
      rw [Int.sub_mul]
      have hc : pow2 126 * pow2 128 = pow2 254 := h254
      rw [hc]
      omega
    rw [hsub, htarget]
    have hcomm : (d * r - pow2 126) * (P * P) =
        P * P * (d * r - pow2 126) := Int.mul_comm _ _
    rw [hcomm]
  have hid : P * P * X = -(R * R) + u * remA - d * remB * P := by
    have hmain : d * (r * pow2 128) =
        u * (pow2 128 - u) + u * remA - d * remB * P := by
      calc
        d * (r * pow2 128) = d * (y * (pow2 128 - u) + y * remA - remB * P) := hmul
        _ = u * (pow2 128 - u) + u * remA - d * remB * P := hright
    rw [hleft] at hmain
    have h128 : pow2 128 = pow2 127 + pow2 127 := by decide
    have hcomp : pow2 128 - u = pow2 127 - R := by dsimp [R, u]; omega
    have hroot : u * (pow2 128 - u) = pow2 254 - R * R := by
      rw [hcomp, hu_eq, hprod]
    rw [hroot] at hmain
    omega
  have hP2pos : 0 < P * P := Int.mul_pos hPpos hPpos
  have hRHS_low : -(pow2 227) ≤ -(R * R) + u * remA - d * remB * P := by
    have hc : pow2 226 + pow2 192 ≤ pow2 227 := by decide
    omega
  have hRHS_hi : -(R * R) + u * remA - d * remB * P ≤ pow2 227 := by
    have hc : pow2 192 ≤ pow2 227 := by decide
    omega
  have hPlow : -(pow2 227) ≤ P * P * X := by rw [hid]; exact hRHS_low
  have hPhigh : P * P * X ≤ pow2 227 := by rw [hid]; exact hRHS_hi
  constructor
  · have hP103 : P * P * (-pow2 99) = -pow2 227 := by
      have hP103' : pow2 128 * (-pow2 99) = -pow2 227 := by
        rw [Int.mul_neg]
        have hq : pow2 128 * pow2 99 = pow2 227 := by decide
        rw [hq]
      rwa [hP2]
    have hm : P * P * (-pow2 99) ≤ P * P * X := by
      rw [hP103]; exact hPlow
    exact Int.le_of_mul_le_mul_left hm hP2pos
  · have hP103 : P * P * pow2 99 = pow2 227 := by
      rw [hP2]
      have hq : pow2 128 * pow2 99 = pow2 227 := by decide
      exact hq
    have hm : P * P * X ≤ P * P * pow2 99 := by
      rw [hP103]; exact hPhigh
    exact Int.le_of_mul_le_mul_left hm hP2pos


/-- Combined propagation: the verified 32-bit stage bound gives, after the
    64-bit stage, `|d64 * y3 - 2^126| <= 2^103` from `d64` low word `d1`. -/
theorem recipStage64_after_stage32_residual_tight {d32 d1 : Int}
    (hd32lo : pow2 31 ≤ d32) (hd32hi : d32 < pow2 32)
    (hd1lo : 0 ≤ d1) (hd1hi : d1 < pow2 32) :
    -(pow2 99) ≤
      (d32 * pow2 32 + d1) *
        recipStage64 (d32 * pow2 32 + d1) (recipStage32 d32 * pow2 32) -
        pow2 126 ∧
      (d32 * pow2 32 + d1) *
        recipStage64 (d32 * pow2 32 + d1) (recipStage32 d32 * pow2 32) -
        pow2 126 ≤ pow2 99 := by
  let z := recipStage32 d32
  let d64 := d32 * pow2 32 + d1
  let y := z * pow2 32
  change -(pow2 99) ≤ d64 * recipStage64 d64 y - pow2 126 ∧
    d64 * recipStage64 d64 y - pow2 126 ≤ pow2 99
  have hz := recipStage32_bounds d32
  have hR := recipStage64_input_residual_tight hd32lo hd32hi hd1lo hd1hi
  have hR' : -(pow2 113) ≤ d64 * y - pow2 127 ∧
      d64 * y - pow2 127 ≤ pow2 113 := by
    dsimp [z, d64, y] at hR ⊢
    exact hR
  have hd64_nonneg : 0 ≤ d64 := by
    dsimp [d64]
    exact Int.add_nonneg (Int.mul_nonneg (by
      have hp : (0:Int) ≤ pow2 31 := by decide
      omega) (by decide)) hd1lo
  have hd64_lt : d64 < pow2 64 := by
    dsimp [d64]
    have hd32le : d32 ≤ pow2 32 - 1 := by omega
    have hd1le : d1 ≤ pow2 32 - 1 := by omega
    have h1 : d32 * pow2 32 ≤ (pow2 32 - 1) * pow2 32 :=
      Int.mul_le_mul_of_nonneg_right hd32le (by decide : (0:Int) ≤ pow2 32)
    have hconst : (pow2 32 - 1) * pow2 32 + (pow2 32 - 1) = pow2 64 - 1 := by decide
    omega
  have hy_nonneg : 0 ≤ y := by
    dsimp [y]
    exact Int.mul_nonneg hz.1 (by decide)
  have hy_lt : y < pow2 64 := by
    dsimp [y]
    have h1 : z * pow2 32 ≤ (pow2 32 - 1) * pow2 32 :=
      Int.mul_le_mul_of_nonneg_right (by omega : z ≤ pow2 32 - 1)
        (by decide : (0:Int) ≤ pow2 32)
    have hconst : (pow2 32 - 1) * pow2 32 = pow2 64 - pow2 32 := by decide
    omega
  exact recipStage64_output_residual_tight hd64_nonneg hd64_lt hy_nonneg hy_lt hR'


/-- Lift of the 64-bit residual to the full 96-bit divisor.  With
    `d96 = d64 * 2^32 + dlow`, the residual entering `recipStageFinal`
    satisfies `|d96 * y3 - 2^158| <= 2^136`. -/
theorem recipStageFinal_input_residual_tight {d32 d1 dlow : Int}
    (hd32lo : pow2 31 ≤ d32) (hd32hi : d32 < pow2 32)
    (hd1lo : 0 ≤ d1) (hd1hi : d1 < pow2 32)
    (hdlowlo : 0 ≤ dlow) (hdlowhi : dlow < pow2 32) :
    -(pow2 132) ≤
      (((d32 * pow2 32 + d1) * pow2 32 + dlow) *
        recipStage64 (d32 * pow2 32 + d1) (recipStage32 d32 * pow2 32) -
        pow2 158) ∧
      (((d32 * pow2 32 + d1) * pow2 32 + dlow) *
        recipStage64 (d32 * pow2 32 + d1) (recipStage32 d32 * pow2 32) -
        pow2 158) ≤ pow2 132 := by
  let z := recipStage32 d32
  let d64 := d32 * pow2 32 + d1
  let y := z * pow2 32
  let y3 := recipStage64 d64 y
  let d96 := d64 * pow2 32 + dlow
  let R3 := d64 * y3 - pow2 126
  let E96 := d96 * y3 - pow2 158
  change -(pow2 132) ≤ E96 ∧ E96 ≤ pow2 132
  have hz := recipStage32_bounds d32
  have hR3 := recipStage64_after_stage32_residual_tight hd32lo hd32hi hd1lo hd1hi
  have hR3' : -(pow2 99) ≤ R3 ∧ R3 ≤ pow2 99 := by
    dsimp [R3, d64, y3, y, z] at hR3 ⊢
    exact hR3
  have hd64_nonneg : 0 ≤ d64 := by
    dsimp [d64]
    exact Int.add_nonneg (Int.mul_nonneg (by
      have hp : (0:Int) ≤ pow2 31 := by decide
      omega) (by decide)) hd1lo
  have hd64_lt : d64 < pow2 64 := by
    dsimp [d64]
    have hd32le : d32 ≤ pow2 32 - 1 := by omega
    have hd1le : d1 ≤ pow2 32 - 1 := by omega
    have h1 : d32 * pow2 32 ≤ (pow2 32 - 1) * pow2 32 :=
      Int.mul_le_mul_of_nonneg_right hd32le (by decide : (0:Int) ≤ pow2 32)
    have hconst : (pow2 32 - 1) * pow2 32 + (pow2 32 - 1) = pow2 64 - 1 := by decide
    omega
  have hy_nonneg : 0 ≤ y := by
    dsimp [y]
    exact Int.mul_nonneg hz.1 (by decide)
  have hy_lt : y < pow2 64 := by
    dsimp [y]
    have h1 : z * pow2 32 ≤ (pow2 32 - 1) * pow2 32 :=
      Int.mul_le_mul_of_nonneg_right (by omega : z ≤ pow2 32 - 1)
        (by decide : (0:Int) ≤ pow2 32)
    have hconst : (pow2 32 - 1) * pow2 32 = pow2 64 - pow2 32 := by decide
    omega
  have hy3 := recipStage64_bounds hd64_nonneg hd64_lt hy_nonneg hy_lt
  have hy3_nonneg : 0 ≤ y3 := hy3.1
  have hy3_lt : y3 < pow2 64 := hy3.2
  have hid : E96 = R3 * pow2 32 + dlow * y3 := by
    dsimp [E96, R3, d96]
    have hconst : pow2 126 * pow2 32 = pow2 158 := by decide
    have hterm : (d64 * pow2 32) * y3 = (d64 * y3) * pow2 32 := by
      simp [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    rw [Int.add_mul, hterm]
    rw [Int.sub_mul, Int.mul_comm dlow y3, ← hconst]
    omega
  have hRmul_lo : -(pow2 131) ≤ R3 * pow2 32 := by
    have hm := Int.mul_le_mul_of_nonneg_right hR3'.1 (by decide : (0:Int) ≤ pow2 32)
    have heq : (-pow2 99) * pow2 32 = -pow2 131 := by decide
    rwa [heq] at hm
  have hRmul_hi : R3 * pow2 32 ≤ pow2 131 := by
    have hm := Int.mul_le_mul_of_nonneg_right hR3'.2 (by decide : (0:Int) ≤ pow2 32)
    have heq : pow2 99 * pow2 32 = pow2 131 := by decide
    rwa [heq] at hm
  have hlow_lo : 0 ≤ dlow * y3 := Int.mul_nonneg hdlowlo hy3_nonneg
  have hlow_hi : dlow * y3 ≤ pow2 96 := by
    have hdl_le : dlow ≤ pow2 32 := by omega
    have hy3_le : y3 ≤ pow2 64 := by omega
    have hm := Int.mul_le_mul hdl_le hy3_le hy3_nonneg
      (by decide : (0:Int) ≤ pow2 32)
    have heq : pow2 32 * pow2 64 = pow2 96 := by decide
    rwa [heq] at hm
  rw [hid]
  constructor
  · have hc : -(pow2 132) ≤ -(pow2 131) := by decide
    omega
  · have hc : pow2 131 + pow2 96 ≤ pow2 132 := by decide
    omega


theorem recipStage64_input_residual_tight2 {d32 d1 : Int}
    (hd32lo : pow2 31 ≤ d32) (hd32hi : d32 < pow2 32)
    (hd1lo : 0 ≤ d1) (hd1hi : d1 < pow2 32) :
    -((pow2 112 + pow2 96)) ≤ (d32 * pow2 32 + d1) * (recipStage32 d32 * pow2 32) - pow2 127 ∧
      (d32 * pow2 32 + d1) * (recipStage32 d32 * pow2 32) - pow2 127 ≤ (pow2 112 + pow2 96) := by
  let z := recipStage32 d32
  let d64 := d32 * pow2 32 + d1
  let y := z * pow2 32
  change -((pow2 112 + pow2 96)) ≤ d64 * y - pow2 127 ∧ d64 * y - pow2 127 ≤ (pow2 112 + pow2 96)
  have hz := recipStage32_bounds d32
  have hE := recipStage32_residual_bound_48 hd32lo hd32hi
  have hE' : -(pow2 48) ≤ d32 * z - pow2 63 ∧
      d32 * z - pow2 63 ≤ pow2 48 := by
    dsimp [z]; exact hE
  let E := d32 * z - pow2 63
  have hE_mul_lo : -(pow2 112) ≤ E * pow2 64 := by
    have hm := Int.mul_le_mul_of_nonneg_right hE'.1 (by decide : (0:Int) ≤ pow2 64)
    have heq : (-(pow2 48)) * pow2 64 = -pow2 112 := by decide
    rwa [heq] at hm
  have hE_mul_hi : E * pow2 64 ≤ pow2 112 := by
    have hm := Int.mul_le_mul_of_nonneg_right hE'.2 (by decide : (0:Int) ≤ pow2 64)
    have heq : pow2 48 * pow2 64 = pow2 112 := by decide
    rwa [heq] at hm
  have hz0 : 0 ≤ z := hz.1
  have hzP : z < pow2 32 := hz.2
  have hd1z0 : 0 ≤ d1 * z := Int.mul_nonneg hd1lo hz0
  have hd1zP : d1 * z < pow2 64 := by
    have h1 : d1 * z ≤ d1 * pow2 32 :=
      Int.mul_le_mul_of_nonneg_left (by omega) hd1lo
    have h2 : d1 * pow2 32 < pow2 32 * pow2 32 :=
      Int.mul_lt_mul_of_pos_right hd1hi (by decide : (0:Int) < pow2 32)
    have h3 := Int.lt_of_le_of_lt h1 h2
    have hq : pow2 32 * pow2 32 = pow2 64 := by decide
    rwa [hq] at h3
  have hd1z_mul_lo : 0 ≤ d1 * z * pow2 32 :=
    Int.mul_nonneg hd1z0 (by decide)
  have hd1z_mul_hi : d1 * z * pow2 32 ≤ pow2 96 := by
    have hm := Int.mul_le_mul_of_nonneg_right (by omega : d1 * z ≤ pow2 64)
      (by decide : (0:Int) ≤ pow2 32)
    have heq : pow2 64 * pow2 32 = pow2 96 := by decide
    rwa [heq] at hm
  have hid : d64 * y - pow2 127 = E * pow2 64 + d1 * z * pow2 32 := by
    have hPP : pow2 32 * pow2 32 = pow2 64 := by decide
    have h127 : pow2 63 * pow2 64 = pow2 127 := by decide
    have hd64y : d64 * y = (d32 * z) * pow2 64 + d1 * z * pow2 32 := by
      dsimp [d64, y]
      rw [Int.add_mul]
      have h1 : d32 * pow2 32 * (z * pow2 32) = d32 * z * pow2 64 := by
        calc
          d32 * pow2 32 * (z * pow2 32) = d32 * (pow2 32 * (z * pow2 32)) := by
            rw [Int.mul_assoc]
          _ = d32 * (z * (pow2 32 * pow2 32)) := by
            rw [Int.mul_left_comm (pow2 32) z (pow2 32)]
          _ = d32 * (z * pow2 64) := by rw [hPP]
          _ = d32 * z * pow2 64 := by rw [Int.mul_assoc]
      have h2 : d1 * (z * pow2 32) = d1 * z * pow2 32 := by
        rw [Int.mul_assoc]
      rw [h1, h2]
    have hEz : d32 * z = pow2 63 + E := by dsimp [E]; omega
    rw [hd64y, hEz, Int.add_mul, h127]
    omega
  rw [hid]
  constructor
  · have hc : -((pow2 112 + pow2 96)) ≤ -(pow2 112) := by decide
    omega
  · have hc : pow2 112 + pow2 96 ≤ (pow2 112 + pow2 96) := by decide
    omega


theorem recipStage64_output_residual_tight2 {d y : Int}
    (hd0 : 0 ≤ d) (hdP : d < pow2 64)
    (hy0 : 0 ≤ y) (hyP : y < pow2 64)
    (hR : -((pow2 112 + pow2 96)) ≤ d * y - pow2 127 ∧
      d * y - pow2 127 ≤ (pow2 112 + pow2 96)) :
    -((pow2 96 + pow2 83)) ≤ d * recipStage64 d y - pow2 126 ∧
      d * recipStage64 d y - pow2 126 ≤ (pow2 96 + pow2 83) := by
  let P := pow2 64
  let u := d * y
  let R := u - pow2 127
  let r := recipStage64 d y
  let X := d * r - pow2 126
  let remA := recip64RemA d y
  let remB := recip64RemB d y
  have hPpos : 0 < P := by decide
  have hP2 : P * P = pow2 128 := by dsimp [P]; decide
  have hR' : -((pow2 112 + pow2 96)) ≤ R ∧ R ≤ (pow2 112 + pow2 96) := by dsimp [R, u]; exact hR
  have hRsq : R * R ≤ pow2 224 + pow2 210 := by
    have hB : (0:Int) ≤ pow2 112 + pow2 96 := by decide
    have h := sq_le_bound hR'.1 hR'.2 hB
    have hq : (pow2 112 + pow2 96) * (pow2 112 + pow2 96) ≤
        pow2 224 + pow2 210 := by decide
    exact Int.le_trans h hq
  have hR0 : 0 ≤ R * R := by
    by_cases h : 0 ≤ R
    · exact Int.mul_nonneg h h
    · have hn : 0 ≤ -R := by omega
      have := Int.mul_nonneg hn hn
      rwa [Int.neg_mul_neg] at this
  have hu0 : 0 ≤ u := Int.mul_nonneg hd0 hy0
  have huP : u < pow2 128 := by
    have h1 : u ≤ d * P :=
      Int.mul_le_mul_of_nonneg_left (by omega) hd0
    have h2 : d * P < P * P := Int.mul_lt_mul_of_pos_right hdP hPpos
    have h3 := Int.lt_of_le_of_lt h1 h2
    rwa [hP2] at h3
  have hrA := recip64RemA_bounds d y
  have hrB := recip64RemB_bounds d y
  have hterm1_lo : 0 ≤ u * remA := Int.mul_nonneg hu0 hrA.1
  have hterm1_hi : u * remA < pow2 192 := by
    have h1 : u * remA ≤ u * P :=
      Int.mul_le_mul_of_nonneg_left (by omega) hu0
    have h2 : u * P < pow2 128 * P :=
      Int.mul_lt_mul_of_pos_right huP hPpos
    have hq : pow2 128 * P = pow2 192 := by dsimp [P]; decide
    have h3 := Int.lt_of_le_of_lt h1 h2
    rwa [hq] at h3
  have hdB_lo : 0 ≤ d * remB := Int.mul_nonneg hd0 hrB.1
  have hterm2_lo : 0 ≤ d * remB * P :=
    Int.mul_nonneg hdB_lo (Int.le_of_lt hPpos)
  have hterm2_hi : d * remB * P < pow2 192 := by
    have h1 : d * remB < P * P := by
      have ha : d * remB ≤ d * P :=
        Int.mul_le_mul_of_nonneg_left (by omega) hd0
      have hb : d * P < P * P := Int.mul_lt_mul_of_pos_right hdP hPpos
      exact Int.lt_of_le_of_lt ha hb
    have h2 := Int.mul_lt_mul_of_pos_right h1 hPpos
    have hq : P * P * P = pow2 192 := by dsimp [P]; decide
    rwa [hq] at h2
  have hdecomp := recipStage64_decomp d y
  have hu_eq : u = pow2 127 + R := by dsimp [R, u]; omega
  have htarget : pow2 128 = P * P := hP2.symm
  have h254 : pow2 126 * pow2 128 = pow2 254 := by decide
  have hTsq : pow2 127 * pow2 127 = pow2 254 := by decide
  have hprod : (pow2 127 + R) * (pow2 127 - R) = pow2 254 - R * R := by
    calc
      (pow2 127 + R) * (pow2 127 - R) =
          pow2 127 * (pow2 127 - R) + R * (pow2 127 - R) := by
        rw [Int.add_mul]
      _ = (pow2 127 * pow2 127 - pow2 127 * R) +
          (R * pow2 127 - R * R) := by
        simp only [Int.mul_sub]
      _ = pow2 254 - R * R := by
        rw [hTsq, Int.mul_comm R (pow2 127)]
        omega
  have hmul := congrArg (fun x => d * x) hdecomp
  have hright : d * (y * (pow2 128 - u) + y * remA - remB * P) =
      u * (pow2 128 - u) + u * remA - d * remB * P := by
    rw [Int.mul_sub, Int.mul_add]
    have h1 : d * (y * (pow2 128 - u)) = u * (pow2 128 - u) := by
      dsimp [u]; rw [← Int.mul_assoc, Int.mul_comm d y]
    have h2 : d * (y * remA) = u * remA := by
      dsimp [u]; rw [← Int.mul_assoc, Int.mul_comm d y]
    have h3 : d * (remB * P) = d * remB * P := by rw [Int.mul_assoc]
    rw [h1, h2, h3]
  have hleft : d * (r * pow2 128) = P * P * X + pow2 254 := by
    have hsplit : d * (r * pow2 128) =
        (d * r) * pow2 128 := by rw [Int.mul_assoc]
    rw [hsplit]
    have hsub : (d * r) * pow2 128 =
        (d * r - pow2 126) * pow2 128 + pow2 254 := by
      rw [Int.sub_mul]
      have hc : pow2 126 * pow2 128 = pow2 254 := h254
      rw [hc]
      omega
    rw [hsub, htarget]
    have hcomm : (d * r - pow2 126) * (P * P) =
        P * P * (d * r - pow2 126) := Int.mul_comm _ _
    rw [hcomm]
  have hid : P * P * X = -(R * R) + u * remA - d * remB * P := by
    have hmain : d * (r * pow2 128) =
        u * (pow2 128 - u) + u * remA - d * remB * P := by
      calc
        d * (r * pow2 128) = d * (y * (pow2 128 - u) + y * remA - remB * P) := hmul
        _ = u * (pow2 128 - u) + u * remA - d * remB * P := hright
    rw [hleft] at hmain
    have h128 : pow2 128 = pow2 127 + pow2 127 := by decide
    have hcomp : pow2 128 - u = pow2 127 - R := by dsimp [R, u]; omega
    have hroot : u * (pow2 128 - u) = pow2 254 - R * R := by
      rw [hcomp, hu_eq, hprod]
    rw [hroot] at hmain
    omega
  have hP2pos : 0 < P * P := Int.mul_pos hPpos hPpos
  have hRHS_low : -(pow2 224 + pow2 211) ≤ -(R * R) + u * remA - d * remB * P := by
    have hc : pow2 224 + pow2 210 + pow2 192 ≤ pow2 224 + pow2 211 := by decide
    omega
  have hRHS_hi : -(R * R) + u * remA - d * remB * P ≤ pow2 224 + pow2 211 := by
    have hc : pow2 192 ≤ pow2 224 + pow2 211 := by decide
    omega
  have hPlow : -(pow2 224 + pow2 211) ≤ P * P * X := by rw [hid]; exact hRHS_low
  have hPhigh : P * P * X ≤ pow2 224 + pow2 211 := by rw [hid]; exact hRHS_hi
  constructor
  · have hPB : P * P * (pow2 96 + pow2 83) = pow2 224 + pow2 211 := by
      rw [hP2, Int.mul_add]
      have h1 : pow2 128 * pow2 96 = pow2 224 := by decide
      have h2 : pow2 128 * pow2 83 = pow2 211 := by decide
      rw [h1, h2]
    have hneg : P * P * (-(pow2 96 + pow2 83)) = -(pow2 224 + pow2 211) := by
      rw [Int.mul_neg, hPB]
    have hm : P * P * (-(pow2 96 + pow2 83)) ≤ P * P * X := by
      rw [hneg]; exact hPlow
    exact Int.le_of_mul_le_mul_left hm hP2pos
  · have hPB : P * P * (pow2 96 + pow2 83) = pow2 224 + pow2 211 := by
      rw [hP2, Int.mul_add]
      have h1 : pow2 128 * pow2 96 = pow2 224 := by decide
      have h2 : pow2 128 * pow2 83 = pow2 211 := by decide
      rw [h1, h2]
    have hm : P * P * X ≤ P * P * (pow2 96 + pow2 83) := by
      rw [hPB]; exact hPhigh
    exact Int.le_of_mul_le_mul_left hm hP2pos

theorem recipStage64_after_stage32_residual_tight2 {d32 d1 : Int}
    (hd32lo : pow2 31 ≤ d32) (hd32hi : d32 < pow2 32)
    (hd1lo : 0 ≤ d1) (hd1hi : d1 < pow2 32) :
    -((pow2 96 + pow2 83)) ≤
      (d32 * pow2 32 + d1) *
        recipStage64 (d32 * pow2 32 + d1) (recipStage32 d32 * pow2 32) -
        pow2 126 ∧
      (d32 * pow2 32 + d1) *
        recipStage64 (d32 * pow2 32 + d1) (recipStage32 d32 * pow2 32) -
        pow2 126 ≤ (pow2 96 + pow2 83) := by
  let z := recipStage32 d32
  let d64 := d32 * pow2 32 + d1
  let y := z * pow2 32
  change -((pow2 96 + pow2 83)) ≤ d64 * recipStage64 d64 y - pow2 126 ∧
    d64 * recipStage64 d64 y - pow2 126 ≤ (pow2 96 + pow2 83)
  have hz := recipStage32_bounds d32
  have hR := recipStage64_input_residual_tight2 hd32lo hd32hi hd1lo hd1hi
  have hR' : -((pow2 112 + pow2 96)) ≤ d64 * y - pow2 127 ∧
      d64 * y - pow2 127 ≤ (pow2 112 + pow2 96) := by
    dsimp [z, d64, y] at hR ⊢
    exact hR
  have hd64_nonneg : 0 ≤ d64 := by
    dsimp [d64]
    exact Int.add_nonneg (Int.mul_nonneg (by
      have hp : (0:Int) ≤ pow2 31 := by decide
      omega) (by decide)) hd1lo
  have hd64_lt : d64 < pow2 64 := by
    dsimp [d64]
    have hd32le : d32 ≤ pow2 32 - 1 := by omega
    have hd1le : d1 ≤ pow2 32 - 1 := by omega
    have h1 : d32 * pow2 32 ≤ (pow2 32 - 1) * pow2 32 :=
      Int.mul_le_mul_of_nonneg_right hd32le (by decide : (0:Int) ≤ pow2 32)
    have hconst : (pow2 32 - 1) * pow2 32 + (pow2 32 - 1) = pow2 64 - 1 := by decide
    omega
  have hy_nonneg : 0 ≤ y := by
    dsimp [y]
    exact Int.mul_nonneg hz.1 (by decide)
  have hy_lt : y < pow2 64 := by
    dsimp [y]
    have h1 : z * pow2 32 ≤ (pow2 32 - 1) * pow2 32 :=
      Int.mul_le_mul_of_nonneg_right (by omega : z ≤ pow2 32 - 1)
        (by decide : (0:Int) ≤ pow2 32)
    have hconst : (pow2 32 - 1) * pow2 32 = pow2 64 - pow2 32 := by decide
    omega
  exact recipStage64_output_residual_tight2 hd64_nonneg hd64_lt hy_nonneg hy_lt hR'


/-- Lift of the 64-bit residual to the full 96-bit divisor.  With
    `d96 = d64 * 2^32 + dlow`, the residual entering `recipStageFinal`
    satisfies `|d96 * y3 - 2^158| <= 2^136`. -/
theorem recipStageFinal_input_residual_tight2 {d32 d1 dlow : Int}
    (hd32lo : pow2 31 ≤ d32) (hd32hi : d32 < pow2 32)
    (hd1lo : 0 ≤ d1) (hd1hi : d1 < pow2 32)
    (hdlowlo : 0 ≤ dlow) (hdlowhi : dlow < pow2 32) :
    -(pow2 128 + pow2 116) ≤
      (((d32 * pow2 32 + d1) * pow2 32 + dlow) *
        recipStage64 (d32 * pow2 32 + d1) (recipStage32 d32 * pow2 32) -
        pow2 158) ∧
      (((d32 * pow2 32 + d1) * pow2 32 + dlow) *
        recipStage64 (d32 * pow2 32 + d1) (recipStage32 d32 * pow2 32) -
        pow2 158) ≤ pow2 128 + pow2 116 := by
  let z := recipStage32 d32
  let d64 := d32 * pow2 32 + d1
  let y := z * pow2 32
  let y3 := recipStage64 d64 y
  let d96 := d64 * pow2 32 + dlow
  let R3 := d64 * y3 - pow2 126
  let E96 := d96 * y3 - pow2 158
  change -(pow2 128 + pow2 116) ≤ E96 ∧ E96 ≤ pow2 128 + pow2 116
  have hz := recipStage32_bounds d32
  have hR3 := recipStage64_after_stage32_residual_tight2 hd32lo hd32hi hd1lo hd1hi
  have hR3' : -((pow2 96 + pow2 83)) ≤ R3 ∧ R3 ≤ (pow2 96 + pow2 83) := by
    dsimp [R3, d64, y3, y, z] at hR3 ⊢
    exact hR3
  have hd64_nonneg : 0 ≤ d64 := by
    dsimp [d64]
    exact Int.add_nonneg (Int.mul_nonneg (by
      have hp : (0:Int) ≤ pow2 31 := by decide
      omega) (by decide)) hd1lo
  have hd64_lt : d64 < pow2 64 := by
    dsimp [d64]
    have hd32le : d32 ≤ pow2 32 - 1 := by omega
    have hd1le : d1 ≤ pow2 32 - 1 := by omega
    have h1 : d32 * pow2 32 ≤ (pow2 32 - 1) * pow2 32 :=
      Int.mul_le_mul_of_nonneg_right hd32le (by decide : (0:Int) ≤ pow2 32)
    have hconst : (pow2 32 - 1) * pow2 32 + (pow2 32 - 1) = pow2 64 - 1 := by decide
    omega
  have hy_nonneg : 0 ≤ y := by
    dsimp [y]
    exact Int.mul_nonneg hz.1 (by decide)
  have hy_lt : y < pow2 64 := by
    dsimp [y]
    have h1 : z * pow2 32 ≤ (pow2 32 - 1) * pow2 32 :=
      Int.mul_le_mul_of_nonneg_right (by omega : z ≤ pow2 32 - 1)
        (by decide : (0:Int) ≤ pow2 32)
    have hconst : (pow2 32 - 1) * pow2 32 = pow2 64 - pow2 32 := by decide
    omega
  have hy3 := recipStage64_bounds hd64_nonneg hd64_lt hy_nonneg hy_lt
  have hy3_nonneg : 0 ≤ y3 := hy3.1
  have hy3_lt : y3 < pow2 64 := hy3.2
  have hid : E96 = R3 * pow2 32 + dlow * y3 := by
    dsimp [E96, R3, d96]
    have hconst : pow2 126 * pow2 32 = pow2 158 := by decide
    have hterm : (d64 * pow2 32) * y3 = (d64 * y3) * pow2 32 := by
      simp [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    rw [Int.add_mul, hterm]
    rw [Int.sub_mul, Int.mul_comm dlow y3, ← hconst]
    omega
  have hRmul_lo : -((pow2 128 + pow2 115)) ≤ R3 * pow2 32 := by
    have hm := Int.mul_le_mul_of_nonneg_right hR3'.1 (by decide : (0:Int) ≤ pow2 32)
    have heq : (-(pow2 96 + pow2 83)) * pow2 32 = -(pow2 128 + pow2 115) := by decide
    rwa [heq] at hm
  have hRmul_hi : R3 * pow2 32 ≤ (pow2 128 + pow2 115) := by
    have hm := Int.mul_le_mul_of_nonneg_right hR3'.2 (by decide : (0:Int) ≤ pow2 32)
    have heq : (pow2 96 + pow2 83) * pow2 32 = (pow2 128 + pow2 115) := by decide
    rwa [heq] at hm
  have hlow_lo : 0 ≤ dlow * y3 := Int.mul_nonneg hdlowlo hy3_nonneg
  have hlow_hi : dlow * y3 ≤ pow2 96 := by
    have hdl_le : dlow ≤ pow2 32 := by omega
    have hy3_le : y3 ≤ pow2 64 := by omega
    have hm := Int.mul_le_mul hdl_le hy3_le hy3_nonneg
      (by decide : (0:Int) ≤ pow2 32)
    have heq : pow2 32 * pow2 64 = pow2 96 := by decide
    rwa [heq] at hm
  rw [hid]
  constructor
  · have hc : -(pow2 128 + pow2 116) ≤ -((pow2 128 + pow2 115)) := by decide
    omega
  · have hc : (pow2 128 + pow2 115) + pow2 96 ≤ pow2 128 + pow2 116 := by decide
    omega

theorem recipStage64_input_residual_tight3 {d32 d1 : Int}
    (hd32lo : pow2 31 ≤ d32) (hd32hi : d32 < pow2 32)
    (hd1lo : 0 ≤ d1) (hd1hi : d1 < pow2 32) :
    -((pow2 111 + pow2 96)) ≤ (d32 * pow2 32 + d1) * (recipStage32 d32 * pow2 32) - pow2 127 ∧
      (d32 * pow2 32 + d1) * (recipStage32 d32 * pow2 32) - pow2 127 ≤ (pow2 111 + pow2 96) := by
  let z := recipStage32 d32
  let d64 := d32 * pow2 32 + d1
  let y := z * pow2 32
  change -((pow2 111 + pow2 96)) ≤ d64 * y - pow2 127 ∧ d64 * y - pow2 127 ≤ (pow2 111 + pow2 96)
  have hz := recipStage32_bounds d32
  have hE := recipStage32_residual_bound_47 hd32lo hd32hi
  have hE' : -(pow2 47) ≤ d32 * z - pow2 63 ∧
      d32 * z - pow2 63 ≤ pow2 47 := by
    dsimp [z]; exact hE
  let E := d32 * z - pow2 63
  have hE_mul_lo : -(pow2 111) ≤ E * pow2 64 := by
    have hm := Int.mul_le_mul_of_nonneg_right hE'.1 (by decide : (0:Int) ≤ pow2 64)
    have heq : (-(pow2 47)) * pow2 64 = -pow2 111 := by decide
    rwa [heq] at hm
  have hE_mul_hi : E * pow2 64 ≤ pow2 111 := by
    have hm := Int.mul_le_mul_of_nonneg_right hE'.2 (by decide : (0:Int) ≤ pow2 64)
    have heq : pow2 47 * pow2 64 = pow2 111 := by decide
    rwa [heq] at hm
  have hz0 : 0 ≤ z := hz.1
  have hzP : z < pow2 32 := hz.2
  have hd1z0 : 0 ≤ d1 * z := Int.mul_nonneg hd1lo hz0
  have hd1zP : d1 * z < pow2 64 := by
    have h1 : d1 * z ≤ d1 * pow2 32 :=
      Int.mul_le_mul_of_nonneg_left (by omega) hd1lo
    have h2 : d1 * pow2 32 < pow2 32 * pow2 32 :=
      Int.mul_lt_mul_of_pos_right hd1hi (by decide : (0:Int) < pow2 32)
    have h3 := Int.lt_of_le_of_lt h1 h2
    have hq : pow2 32 * pow2 32 = pow2 64 := by decide
    rwa [hq] at h3
  have hd1z_mul_lo : 0 ≤ d1 * z * pow2 32 :=
    Int.mul_nonneg hd1z0 (by decide)
  have hd1z_mul_hi : d1 * z * pow2 32 ≤ pow2 96 := by
    have hm := Int.mul_le_mul_of_nonneg_right (by omega : d1 * z ≤ pow2 64)
      (by decide : (0:Int) ≤ pow2 32)
    have heq : pow2 64 * pow2 32 = pow2 96 := by decide
    rwa [heq] at hm
  have hid : d64 * y - pow2 127 = E * pow2 64 + d1 * z * pow2 32 := by
    have hPP : pow2 32 * pow2 32 = pow2 64 := by decide
    have h127 : pow2 63 * pow2 64 = pow2 127 := by decide
    have hd64y : d64 * y = (d32 * z) * pow2 64 + d1 * z * pow2 32 := by
      dsimp [d64, y]
      rw [Int.add_mul]
      have h1 : d32 * pow2 32 * (z * pow2 32) = d32 * z * pow2 64 := by
        calc
          d32 * pow2 32 * (z * pow2 32) = d32 * (pow2 32 * (z * pow2 32)) := by
            rw [Int.mul_assoc]
          _ = d32 * (z * (pow2 32 * pow2 32)) := by
            rw [Int.mul_left_comm (pow2 32) z (pow2 32)]
          _ = d32 * (z * pow2 64) := by rw [hPP]
          _ = d32 * z * pow2 64 := by rw [Int.mul_assoc]
      have h2 : d1 * (z * pow2 32) = d1 * z * pow2 32 := by
        rw [Int.mul_assoc]
      rw [h1, h2]
    have hEz : d32 * z = pow2 63 + E := by dsimp [E]; omega
    rw [hd64y, hEz, Int.add_mul, h127]
    omega
  rw [hid]
  constructor
  · have hc : -((pow2 111 + pow2 96)) ≤ -(pow2 111) := by decide
    omega
  · have hc : pow2 111 + pow2 96 ≤ (pow2 111 + pow2 96) := by decide
    omega


theorem recipStage64_output_residual_tight3 {d y : Int}
    (hd0 : 0 ≤ d) (hdP : d < pow2 64)
    (hy0 : 0 ≤ y) (hyP : y < pow2 64)
    (hR : -((pow2 111 + pow2 96)) ≤ d * y - pow2 127 ∧
      d * y - pow2 127 ≤ (pow2 111 + pow2 96)) :
    -((pow2 94 + pow2 83)) ≤ d * recipStage64 d y - pow2 126 ∧
      d * recipStage64 d y - pow2 126 ≤ (pow2 94 + pow2 83) := by
  let P := pow2 64
  let u := d * y
  let R := u - pow2 127
  let r := recipStage64 d y
  let X := d * r - pow2 126
  let remA := recip64RemA d y
  let remB := recip64RemB d y
  have hPpos : 0 < P := by decide
  have hP2 : P * P = pow2 128 := by dsimp [P]; decide
  have hR' : -((pow2 111 + pow2 96)) ≤ R ∧ R ≤ (pow2 111 + pow2 96) := by dsimp [R, u]; exact hR
  have hRsq : R * R ≤ pow2 222 + pow2 209 := by
    have hB : (0:Int) ≤ pow2 111 + pow2 96 := by decide
    have h := sq_le_bound hR'.1 hR'.2 hB
    have hq : (pow2 111 + pow2 96) * (pow2 111 + pow2 96) ≤
        pow2 222 + pow2 209 := by decide
    exact Int.le_trans h hq
  have hR0 : 0 ≤ R * R := by
    by_cases h : 0 ≤ R
    · exact Int.mul_nonneg h h
    · have hn : 0 ≤ -R := by omega
      have := Int.mul_nonneg hn hn
      rwa [Int.neg_mul_neg] at this
  have hu0 : 0 ≤ u := Int.mul_nonneg hd0 hy0
  have huP : u < pow2 128 := by
    have h1 : u ≤ d * P :=
      Int.mul_le_mul_of_nonneg_left (by omega) hd0
    have h2 : d * P < P * P := Int.mul_lt_mul_of_pos_right hdP hPpos
    have h3 := Int.lt_of_le_of_lt h1 h2
    rwa [hP2] at h3
  have hrA := recip64RemA_bounds d y
  have hrB := recip64RemB_bounds d y
  have hterm1_lo : 0 ≤ u * remA := Int.mul_nonneg hu0 hrA.1
  have hterm1_hi : u * remA < pow2 192 := by
    have h1 : u * remA ≤ u * P :=
      Int.mul_le_mul_of_nonneg_left (by omega) hu0
    have h2 : u * P < pow2 128 * P :=
      Int.mul_lt_mul_of_pos_right huP hPpos
    have hq : pow2 128 * P = pow2 192 := by dsimp [P]; decide
    have h3 := Int.lt_of_le_of_lt h1 h2
    rwa [hq] at h3
  have hdB_lo : 0 ≤ d * remB := Int.mul_nonneg hd0 hrB.1
  have hterm2_lo : 0 ≤ d * remB * P :=
    Int.mul_nonneg hdB_lo (Int.le_of_lt hPpos)
  have hterm2_hi : d * remB * P < pow2 192 := by
    have h1 : d * remB < P * P := by
      have ha : d * remB ≤ d * P :=
        Int.mul_le_mul_of_nonneg_left (by omega) hd0
      have hb : d * P < P * P := Int.mul_lt_mul_of_pos_right hdP hPpos
      exact Int.lt_of_le_of_lt ha hb
    have h2 := Int.mul_lt_mul_of_pos_right h1 hPpos
    have hq : P * P * P = pow2 192 := by dsimp [P]; decide
    rwa [hq] at h2
  have hdecomp := recipStage64_decomp d y
  have hu_eq : u = pow2 127 + R := by dsimp [R, u]; omega
  have htarget : pow2 128 = P * P := hP2.symm
  have h254 : pow2 126 * pow2 128 = pow2 254 := by decide
  have hTsq : pow2 127 * pow2 127 = pow2 254 := by decide
  have hprod : (pow2 127 + R) * (pow2 127 - R) = pow2 254 - R * R := by
    calc
      (pow2 127 + R) * (pow2 127 - R) =
          pow2 127 * (pow2 127 - R) + R * (pow2 127 - R) := by
        rw [Int.add_mul]
      _ = (pow2 127 * pow2 127 - pow2 127 * R) +
          (R * pow2 127 - R * R) := by
        simp only [Int.mul_sub]
      _ = pow2 254 - R * R := by
        rw [hTsq, Int.mul_comm R (pow2 127)]
        omega
  have hmul := congrArg (fun x => d * x) hdecomp
  have hright : d * (y * (pow2 128 - u) + y * remA - remB * P) =
      u * (pow2 128 - u) + u * remA - d * remB * P := by
    rw [Int.mul_sub, Int.mul_add]
    have h1 : d * (y * (pow2 128 - u)) = u * (pow2 128 - u) := by
      dsimp [u]; rw [← Int.mul_assoc, Int.mul_comm d y]
    have h2 : d * (y * remA) = u * remA := by
      dsimp [u]; rw [← Int.mul_assoc, Int.mul_comm d y]
    have h3 : d * (remB * P) = d * remB * P := by rw [Int.mul_assoc]
    rw [h1, h2, h3]
  have hleft : d * (r * pow2 128) = P * P * X + pow2 254 := by
    have hsplit : d * (r * pow2 128) =
        (d * r) * pow2 128 := by rw [Int.mul_assoc]
    rw [hsplit]
    have hsub : (d * r) * pow2 128 =
        (d * r - pow2 126) * pow2 128 + pow2 254 := by
      rw [Int.sub_mul]
      have hc : pow2 126 * pow2 128 = pow2 254 := h254
      rw [hc]
      omega
    rw [hsub, htarget]
    have hcomm : (d * r - pow2 126) * (P * P) =
        P * P * (d * r - pow2 126) := Int.mul_comm _ _
    rw [hcomm]
  have hid : P * P * X = -(R * R) + u * remA - d * remB * P := by
    have hmain : d * (r * pow2 128) =
        u * (pow2 128 - u) + u * remA - d * remB * P := by
      calc
        d * (r * pow2 128) = d * (y * (pow2 128 - u) + y * remA - remB * P) := hmul
        _ = u * (pow2 128 - u) + u * remA - d * remB * P := hright
    rw [hleft] at hmain
    have h128 : pow2 128 = pow2 127 + pow2 127 := by decide
    have hcomp : pow2 128 - u = pow2 127 - R := by dsimp [R, u]; omega
    have hroot : u * (pow2 128 - u) = pow2 254 - R * R := by
      rw [hcomp, hu_eq, hprod]
    rw [hroot] at hmain
    omega
  have hP2pos : 0 < P * P := Int.mul_pos hPpos hPpos
  have hRHS_low : -(pow2 222 + pow2 211) ≤ -(R * R) + u * remA - d * remB * P := by
    have hc : pow2 222 + pow2 209 + pow2 192 ≤ pow2 222 + pow2 211 := by decide
    omega
  have hRHS_hi : -(R * R) + u * remA - d * remB * P ≤ pow2 222 + pow2 211 := by
    have hc : pow2 192 ≤ pow2 222 + pow2 211 := by decide
    omega
  have hPlow : -(pow2 222 + pow2 211) ≤ P * P * X := by rw [hid]; exact hRHS_low
  have hPhigh : P * P * X ≤ pow2 222 + pow2 211 := by rw [hid]; exact hRHS_hi
  constructor
  · have hPB : P * P * (pow2 94 + pow2 83) = pow2 222 + pow2 211 := by
      rw [hP2, Int.mul_add]
      have h1 : pow2 128 * pow2 94 = pow2 222 := by decide
      have h2 : pow2 128 * pow2 83 = pow2 211 := by decide
      rw [h1, h2]
    have hneg : P * P * (-(pow2 94 + pow2 83)) = -(pow2 222 + pow2 211) := by
      rw [Int.mul_neg, hPB]
    have hm : P * P * (-(pow2 94 + pow2 83)) ≤ P * P * X := by
      rw [hneg]; exact hPlow
    exact Int.le_of_mul_le_mul_left hm hP2pos
  · have hPB : P * P * (pow2 94 + pow2 83) = pow2 222 + pow2 211 := by
      rw [hP2, Int.mul_add]
      have h1 : pow2 128 * pow2 94 = pow2 222 := by decide
      have h2 : pow2 128 * pow2 83 = pow2 211 := by decide
      rw [h1, h2]
    have hm : P * P * X ≤ P * P * (pow2 94 + pow2 83) := by
      rw [hPB]; exact hPhigh
    exact Int.le_of_mul_le_mul_left hm hP2pos

theorem recipStage64_after_stage32_residual_tight3 {d32 d1 : Int}
    (hd32lo : pow2 31 ≤ d32) (hd32hi : d32 < pow2 32)
    (hd1lo : 0 ≤ d1) (hd1hi : d1 < pow2 32) :
    -((pow2 94 + pow2 83)) ≤
      (d32 * pow2 32 + d1) *
        recipStage64 (d32 * pow2 32 + d1) (recipStage32 d32 * pow2 32) -
        pow2 126 ∧
      (d32 * pow2 32 + d1) *
        recipStage64 (d32 * pow2 32 + d1) (recipStage32 d32 * pow2 32) -
        pow2 126 ≤ (pow2 94 + pow2 83) := by
  let z := recipStage32 d32
  let d64 := d32 * pow2 32 + d1
  let y := z * pow2 32
  change -((pow2 94 + pow2 83)) ≤ d64 * recipStage64 d64 y - pow2 126 ∧
    d64 * recipStage64 d64 y - pow2 126 ≤ (pow2 94 + pow2 83)
  have hz := recipStage32_bounds d32
  have hR := recipStage64_input_residual_tight3 hd32lo hd32hi hd1lo hd1hi
  have hR' : -((pow2 111 + pow2 96)) ≤ d64 * y - pow2 127 ∧
      d64 * y - pow2 127 ≤ (pow2 111 + pow2 96) := by
    dsimp [z, d64, y] at hR ⊢
    exact hR
  have hd64_nonneg : 0 ≤ d64 := by
    dsimp [d64]
    exact Int.add_nonneg (Int.mul_nonneg (by
      have hp : (0:Int) ≤ pow2 31 := by decide
      omega) (by decide)) hd1lo
  have hd64_lt : d64 < pow2 64 := by
    dsimp [d64]
    have hd32le : d32 ≤ pow2 32 - 1 := by omega
    have hd1le : d1 ≤ pow2 32 - 1 := by omega
    have h1 : d32 * pow2 32 ≤ (pow2 32 - 1) * pow2 32 :=
      Int.mul_le_mul_of_nonneg_right hd32le (by decide : (0:Int) ≤ pow2 32)
    have hconst : (pow2 32 - 1) * pow2 32 + (pow2 32 - 1) = pow2 64 - 1 := by decide
    omega
  have hy_nonneg : 0 ≤ y := by
    dsimp [y]
    exact Int.mul_nonneg hz.1 (by decide)
  have hy_lt : y < pow2 64 := by
    dsimp [y]
    have h1 : z * pow2 32 ≤ (pow2 32 - 1) * pow2 32 :=
      Int.mul_le_mul_of_nonneg_right (by omega : z ≤ pow2 32 - 1)
        (by decide : (0:Int) ≤ pow2 32)
    have hconst : (pow2 32 - 1) * pow2 32 = pow2 64 - pow2 32 := by decide
    omega
  exact recipStage64_output_residual_tight3 hd64_nonneg hd64_lt hy_nonneg hy_lt hR'


/-- Lift of the 64-bit residual to the full 96-bit divisor.  With
    `d96 = d64 * 2^32 + dlow`, the residual entering `recipStageFinal`
    satisfies `|d96 * y3 - 2^158| <= 2^136`. -/
theorem recipStageFinal_input_residual_tight3 {d32 d1 dlow : Int}
    (hd32lo : pow2 31 ≤ d32) (hd32hi : d32 < pow2 32)
    (hd1lo : 0 ≤ d1) (hd1hi : d1 < pow2 32)
    (hdlowlo : 0 ≤ dlow) (hdlowhi : dlow < pow2 32) :
    -(pow2 126 + pow2 116) ≤
      (((d32 * pow2 32 + d1) * pow2 32 + dlow) *
        recipStage64 (d32 * pow2 32 + d1) (recipStage32 d32 * pow2 32) -
        pow2 158) ∧
      (((d32 * pow2 32 + d1) * pow2 32 + dlow) *
        recipStage64 (d32 * pow2 32 + d1) (recipStage32 d32 * pow2 32) -
        pow2 158) ≤ pow2 126 + pow2 116 := by
  let z := recipStage32 d32
  let d64 := d32 * pow2 32 + d1
  let y := z * pow2 32
  let y3 := recipStage64 d64 y
  let d96 := d64 * pow2 32 + dlow
  let R3 := d64 * y3 - pow2 126
  let E96 := d96 * y3 - pow2 158
  change -(pow2 126 + pow2 116) ≤ E96 ∧ E96 ≤ pow2 126 + pow2 116
  have hz := recipStage32_bounds d32
  have hR3 := recipStage64_after_stage32_residual_tight3 hd32lo hd32hi hd1lo hd1hi
  have hR3' : -((pow2 94 + pow2 83)) ≤ R3 ∧ R3 ≤ (pow2 94 + pow2 83) := by
    dsimp [R3, d64, y3, y, z] at hR3 ⊢
    exact hR3
  have hd64_nonneg : 0 ≤ d64 := by
    dsimp [d64]
    exact Int.add_nonneg (Int.mul_nonneg (by
      have hp : (0:Int) ≤ pow2 31 := by decide
      omega) (by decide)) hd1lo
  have hd64_lt : d64 < pow2 64 := by
    dsimp [d64]
    have hd32le : d32 ≤ pow2 32 - 1 := by omega
    have hd1le : d1 ≤ pow2 32 - 1 := by omega
    have h1 : d32 * pow2 32 ≤ (pow2 32 - 1) * pow2 32 :=
      Int.mul_le_mul_of_nonneg_right hd32le (by decide : (0:Int) ≤ pow2 32)
    have hconst : (pow2 32 - 1) * pow2 32 + (pow2 32 - 1) = pow2 64 - 1 := by decide
    omega
  have hy_nonneg : 0 ≤ y := by
    dsimp [y]
    exact Int.mul_nonneg hz.1 (by decide)
  have hy_lt : y < pow2 64 := by
    dsimp [y]
    have h1 : z * pow2 32 ≤ (pow2 32 - 1) * pow2 32 :=
      Int.mul_le_mul_of_nonneg_right (by omega : z ≤ pow2 32 - 1)
        (by decide : (0:Int) ≤ pow2 32)
    have hconst : (pow2 32 - 1) * pow2 32 = pow2 64 - pow2 32 := by decide
    omega
  have hy3 := recipStage64_bounds hd64_nonneg hd64_lt hy_nonneg hy_lt
  have hy3_nonneg : 0 ≤ y3 := hy3.1
  have hy3_lt : y3 < pow2 64 := hy3.2
  have hid : E96 = R3 * pow2 32 + dlow * y3 := by
    dsimp [E96, R3, d96]
    have hconst : pow2 126 * pow2 32 = pow2 158 := by decide
    have hterm : (d64 * pow2 32) * y3 = (d64 * y3) * pow2 32 := by
      simp [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    rw [Int.add_mul, hterm]
    rw [Int.sub_mul, Int.mul_comm dlow y3, ← hconst]
    omega
  have hRmul_lo : -((pow2 126 + pow2 115)) ≤ R3 * pow2 32 := by
    have hm := Int.mul_le_mul_of_nonneg_right hR3'.1 (by decide : (0:Int) ≤ pow2 32)
    have heq : (-(pow2 94 + pow2 83)) * pow2 32 = -(pow2 126 + pow2 115) := by decide
    rwa [heq] at hm
  have hRmul_hi : R3 * pow2 32 ≤ (pow2 126 + pow2 115) := by
    have hm := Int.mul_le_mul_of_nonneg_right hR3'.2 (by decide : (0:Int) ≤ pow2 32)
    have heq : (pow2 94 + pow2 83) * pow2 32 = (pow2 126 + pow2 115) := by decide
    rwa [heq] at hm
  have hlow_lo : 0 ≤ dlow * y3 := Int.mul_nonneg hdlowlo hy3_nonneg
  have hlow_hi : dlow * y3 ≤ pow2 96 := by
    have hdl_le : dlow ≤ pow2 32 := by omega
    have hy3_le : y3 ≤ pow2 64 := by omega
    have hm := Int.mul_le_mul hdl_le hy3_le hy3_nonneg
      (by decide : (0:Int) ≤ pow2 32)
    have heq : pow2 32 * pow2 64 = pow2 96 := by decide
    rwa [heq] at hm
  rw [hid]
  constructor
  · have hc : -(pow2 126 + pow2 116) ≤ -((pow2 126 + pow2 115)) := by decide
    omega
  · have hc : (pow2 126 + pow2 115) + pow2 96 ≤ pow2 126 + pow2 116 := by decide
    omega


/-- Final 96-bit stage contraction residual bound: from the
    `2^126 + 2^116` input bound, the final stage residual
    `T^2 - d * (r * 2^94)` is bounded by
    `2^252 + 2^243 + 2^232 + 2^192 + 2^190`. -/
theorem recipStageFinal_residual_bound {d y : Int}
    (hdlo : pow2 95 ≤ d) (hdhi : d < pow2 96)
    (hy0 : 0 ≤ y) (hy64 : y ≤ pow2 64)
    (hE : -(pow2 126 + pow2 116) ≤ d * y - pow2 158 ∧
      d * y - pow2 158 ≤ pow2 126 + pow2 116) :
    -(pow2 252 + pow2 243 + pow2 232 + pow2 192 + pow2 190) ≤
      pow2 158 * pow2 158 - d * (recipStageFinal d y * pow2 94) ∧
      pow2 158 * pow2 158 - d * (recipStageFinal d y * pow2 94) ≤
        pow2 252 + pow2 243 + pow2 232 + pow2 192 + pow2 190 := by
  let T := pow2 158
  let Rmax := pow2 252 + pow2 243 + pow2 232 + pow2 192 + pow2 190
  change -Rmax ≤ T * T - d * (recipStageFinal d y * pow2 94) ∧
    T * T - d * (recipStageFinal d y * pow2 94) ≤ Rmax
  let E := T - d * y
  let err := y * recipRem1 d y + recipRem2 d y * pow2 32
  have hT : T = pow2 158 := rfl
  have hE' : -(pow2 126 + pow2 116) ≤ E ∧ E ≤ pow2 126 + pow2 116 := by
    dsimp [E, T]; omega
  have hBpos : (0:Int) ≤ pow2 126 + pow2 116 := by decide
  have hEsq : E * E ≤ pow2 252 + pow2 243 + pow2 232 := by
    have h := sq_le_bound hE'.1 hE'.2 hBpos
    have hq : (pow2 126 + pow2 116) * (pow2 126 + pow2 116) =
        pow2 252 + pow2 243 + pow2 232 := by decide
    rwa [hq] at h
  have hEsq0 : 0 ≤ E * E := by
    by_cases h : 0 ≤ E
    · exact Int.mul_nonneg h h
    · have hn : 0 ≤ -E := by omega
      have h := Int.mul_nonneg hn hn
      rwa [Int.neg_mul_neg] at h
  have herr := recipStageFinal_error_bounds64 (d := d) (y := y) hy0 hy64
  have herr' : 0 ≤ err ∧ err ≤ pow2 96 + pow2 94 := by
    dsimp [err]; exact herr
  have hd0 : 0 ≤ d := by
    have hp : (0:Int) ≤ pow2 95 := by decide
    omega
  have hd_le : d ≤ pow2 96 := by omega
  have hd_err0 : 0 ≤ d * err := Int.mul_nonneg hd0 herr'.1
  have hd_err : d * err ≤ pow2 192 + pow2 190 := by
    have h1 : d * err ≤ pow2 96 * err :=
      Int.mul_le_mul_of_nonneg_right hd_le herr'.1
    have h2 : pow2 96 * err ≤ pow2 96 * (pow2 96 + pow2 94) :=
      Int.mul_le_mul_of_nonneg_left herr'.2 (by decide : (0:Int) ≤ pow2 96)
    have h3 : pow2 96 * (pow2 96 + pow2 94) = pow2 192 + pow2 190 := by decide
    have := Int.le_trans h1 h2
    rwa [h3] at this
  have hid := recipStageFinal_residual d y
  have hid' : T * T - d * (recipStageFinal d y * pow2 94) =
      E * E + d * err := by
    dsimp [T, E, err] at hid ⊢
    exact hid
  rw [hid']
  constructor
  · have hc : 0 ≤ pow2 252 + pow2 243 + pow2 232 := by decide
    omega
  · have hc : pow2 252 + pow2 243 + pow2 232 + (pow2 192 + pow2 190) = Rmax := by
      dsimp [Rmax]; omega
    omega


theorem recipStage64_input_residual_tight4 {d32 d1 : Int}
    (hd32lo : pow2 31 ≤ d32) (hd32hi : d32 < pow2 32)
    (hd1lo : 0 ≤ d1) (hd1hi : d1 < pow2 32) :
    -(((13 * pow2 107) + pow2 96)) ≤ (d32 * pow2 32 + d1) * (recipStage32 d32 * pow2 32) - pow2 127 ∧
      (d32 * pow2 32 + d1) * (recipStage32 d32 * pow2 32) - pow2 127 ≤ ((13 * pow2 107) + pow2 96) := by
  let z := recipStage32 d32
  let d64 := d32 * pow2 32 + d1
  let y := z * pow2 32
  change -(((13 * pow2 107) + pow2 96)) ≤ d64 * y - pow2 127 ∧ d64 * y - pow2 127 ≤ ((13 * pow2 107) + pow2 96)
  have hz := recipStage32_bounds d32
  have hE := recipStage32_residual_bound_13x43 hd32lo hd32hi
  have hE' : -((13 * pow2 43)) ≤ d32 * z - pow2 63 ∧
      d32 * z - pow2 63 ≤ (13 * pow2 43) := by
    dsimp [z]; exact hE
  let E := d32 * z - pow2 63
  have hE_mul_lo : -((13 * pow2 107)) ≤ E * pow2 64 := by
    have hm := Int.mul_le_mul_of_nonneg_right hE'.1 (by decide : (0:Int) ≤ pow2 64)
    have heq : (-((13 * pow2 43))) * pow2 64 = -(13 * pow2 107) := by decide
    rwa [heq] at hm
  have hE_mul_hi : E * pow2 64 ≤ (13 * pow2 107) := by
    have hm := Int.mul_le_mul_of_nonneg_right hE'.2 (by decide : (0:Int) ≤ pow2 64)
    have heq : (13 * pow2 43) * pow2 64 = (13 * pow2 107) := by decide
    rwa [heq] at hm
  have hz0 : 0 ≤ z := hz.1
  have hzP : z < pow2 32 := hz.2
  have hd1z0 : 0 ≤ d1 * z := Int.mul_nonneg hd1lo hz0
  have hd1zP : d1 * z < pow2 64 := by
    have h1 : d1 * z ≤ d1 * pow2 32 :=
      Int.mul_le_mul_of_nonneg_left (by omega) hd1lo
    have h2 : d1 * pow2 32 < pow2 32 * pow2 32 :=
      Int.mul_lt_mul_of_pos_right hd1hi (by decide : (0:Int) < pow2 32)
    have h3 := Int.lt_of_le_of_lt h1 h2
    have hq : pow2 32 * pow2 32 = pow2 64 := by decide
    rwa [hq] at h3
  have hd1z_mul_lo : 0 ≤ d1 * z * pow2 32 :=
    Int.mul_nonneg hd1z0 (by decide)
  have hd1z_mul_hi : d1 * z * pow2 32 ≤ pow2 96 := by
    have hm := Int.mul_le_mul_of_nonneg_right (by omega : d1 * z ≤ pow2 64)
      (by decide : (0:Int) ≤ pow2 32)
    have heq : pow2 64 * pow2 32 = pow2 96 := by decide
    rwa [heq] at hm
  have hid : d64 * y - pow2 127 = E * pow2 64 + d1 * z * pow2 32 := by
    have hPP : pow2 32 * pow2 32 = pow2 64 := by decide
    have h127 : pow2 63 * pow2 64 = pow2 127 := by decide
    have hd64y : d64 * y = (d32 * z) * pow2 64 + d1 * z * pow2 32 := by
      dsimp [d64, y]
      rw [Int.add_mul]
      have h1 : d32 * pow2 32 * (z * pow2 32) = d32 * z * pow2 64 := by
        calc
          d32 * pow2 32 * (z * pow2 32) = d32 * (pow2 32 * (z * pow2 32)) := by
            rw [Int.mul_assoc]
          _ = d32 * (z * (pow2 32 * pow2 32)) := by
            rw [Int.mul_left_comm (pow2 32) z (pow2 32)]
          _ = d32 * (z * pow2 64) := by rw [hPP]
          _ = d32 * z * pow2 64 := by rw [Int.mul_assoc]
      have h2 : d1 * (z * pow2 32) = d1 * z * pow2 32 := by
        rw [Int.mul_assoc]
      rw [h1, h2]
    have hEz : d32 * z = pow2 63 + E := by dsimp [E]; omega
    rw [hd64y, hEz, Int.add_mul, h127]
    omega
  rw [hid]
  constructor
  · have hc : -(((13 * pow2 107) + pow2 96)) ≤ -((13 * pow2 107)) := by decide
    omega
  · have hc : (13 * pow2 107) + pow2 96 ≤ ((13 * pow2 107) + pow2 96) := by decide
    omega


theorem recipStage64_output_residual_tight4 {d y : Int}
    (hd0 : 0 ≤ d) (hdP : d < pow2 64)
    (hy0 : 0 ≤ y) (hyP : y < pow2 64)
    (hR : -(((13 * pow2 107) + pow2 96)) ≤ d * y - pow2 127 ∧
      d * y - pow2 127 ≤ ((13 * pow2 107) + pow2 96)) :
    -((170 * pow2 86)) ≤ d * recipStage64 d y - pow2 126 ∧
      d * recipStage64 d y - pow2 126 ≤ (170 * pow2 86) := by
  let P := pow2 64
  let u := d * y
  let R := u - pow2 127
  let r := recipStage64 d y
  let X := d * r - pow2 126
  let remA := recip64RemA d y
  let remB := recip64RemB d y
  have hPpos : 0 < P := by decide
  have hP2 : P * P = pow2 128 := by dsimp [P]; decide
  have hR' : -(((13 * pow2 107) + pow2 96)) ≤ R ∧ R ≤ ((13 * pow2 107) + pow2 96) := by dsimp [R, u]; exact hR
  have hRsq : R * R ≤ 169 * pow2 214 + 26 * pow2 203 + pow2 192 := by
    have hB : (0:Int) ≤ 13 * pow2 107 + pow2 96 := by decide
    have h := sq_le_bound hR'.1 hR'.2 hB
    have hq : (13 * pow2 107 + pow2 96) * (13 * pow2 107 + pow2 96) =
        169 * pow2 214 + 26 * pow2 203 + pow2 192 := by decide
    rwa [hq] at h
  have hR0 : 0 ≤ R * R := by
    by_cases h : 0 ≤ R
    · exact Int.mul_nonneg h h
    · have hn : 0 ≤ -R := by omega
      have := Int.mul_nonneg hn hn
      rwa [Int.neg_mul_neg] at this
  have hu0 : 0 ≤ u := Int.mul_nonneg hd0 hy0
  have huP : u < pow2 128 := by
    have h1 : u ≤ d * P :=
      Int.mul_le_mul_of_nonneg_left (by omega) hd0
    have h2 : d * P < P * P := Int.mul_lt_mul_of_pos_right hdP hPpos
    have h3 := Int.lt_of_le_of_lt h1 h2
    rwa [hP2] at h3
  have hrA := recip64RemA_bounds d y
  have hrB := recip64RemB_bounds d y
  have hterm1_lo : 0 ≤ u * remA := Int.mul_nonneg hu0 hrA.1
  have hterm1_hi : u * remA < pow2 192 := by
    have h1 : u * remA ≤ u * P :=
      Int.mul_le_mul_of_nonneg_left (by omega) hu0
    have h2 : u * P < pow2 128 * P :=
      Int.mul_lt_mul_of_pos_right huP hPpos
    have hq : pow2 128 * P = pow2 192 := by dsimp [P]; decide
    have h3 := Int.lt_of_le_of_lt h1 h2
    rwa [hq] at h3
  have hdB_lo : 0 ≤ d * remB := Int.mul_nonneg hd0 hrB.1
  have hterm2_lo : 0 ≤ d * remB * P :=
    Int.mul_nonneg hdB_lo (Int.le_of_lt hPpos)
  have hterm2_hi : d * remB * P < pow2 192 := by
    have h1 : d * remB < P * P := by
      have ha : d * remB ≤ d * P :=
        Int.mul_le_mul_of_nonneg_left (by omega) hd0
      have hb : d * P < P * P := Int.mul_lt_mul_of_pos_right hdP hPpos
      exact Int.lt_of_le_of_lt ha hb
    have h2 := Int.mul_lt_mul_of_pos_right h1 hPpos
    have hq : P * P * P = pow2 192 := by dsimp [P]; decide
    rwa [hq] at h2
  have hdecomp := recipStage64_decomp d y
  have hu_eq : u = pow2 127 + R := by dsimp [R, u]; omega
  have htarget : pow2 128 = P * P := hP2.symm
  have h254 : pow2 126 * pow2 128 = pow2 254 := by decide
  have hTsq : pow2 127 * pow2 127 = pow2 254 := by decide
  have hprod : (pow2 127 + R) * (pow2 127 - R) = pow2 254 - R * R := by
    calc
      (pow2 127 + R) * (pow2 127 - R) =
          pow2 127 * (pow2 127 - R) + R * (pow2 127 - R) := by
        rw [Int.add_mul]
      _ = (pow2 127 * pow2 127 - pow2 127 * R) +
          (R * pow2 127 - R * R) := by
        simp only [Int.mul_sub]
      _ = pow2 254 - R * R := by
        rw [hTsq, Int.mul_comm R (pow2 127)]
        omega
  have hmul := congrArg (fun x => d * x) hdecomp
  have hright : d * (y * (pow2 128 - u) + y * remA - remB * P) =
      u * (pow2 128 - u) + u * remA - d * remB * P := by
    rw [Int.mul_sub, Int.mul_add]
    have h1 : d * (y * (pow2 128 - u)) = u * (pow2 128 - u) := by
      dsimp [u]; rw [← Int.mul_assoc, Int.mul_comm d y]
    have h2 : d * (y * remA) = u * remA := by
      dsimp [u]; rw [← Int.mul_assoc, Int.mul_comm d y]
    have h3 : d * (remB * P) = d * remB * P := by rw [Int.mul_assoc]
    rw [h1, h2, h3]
  have hleft : d * (r * pow2 128) = P * P * X + pow2 254 := by
    have hsplit : d * (r * pow2 128) =
        (d * r) * pow2 128 := by rw [Int.mul_assoc]
    rw [hsplit]
    have hsub : (d * r) * pow2 128 =
        (d * r - pow2 126) * pow2 128 + pow2 254 := by
      rw [Int.sub_mul]
      have hc : pow2 126 * pow2 128 = pow2 254 := h254
      rw [hc]
      omega
    rw [hsub, htarget]
    have hcomm : (d * r - pow2 126) * (P * P) =
        P * P * (d * r - pow2 126) := Int.mul_comm _ _
    rw [hcomm]
  have hid : P * P * X = -(R * R) + u * remA - d * remB * P := by
    have hmain : d * (r * pow2 128) =
        u * (pow2 128 - u) + u * remA - d * remB * P := by
      calc
        d * (r * pow2 128) = d * (y * (pow2 128 - u) + y * remA - remB * P) := hmul
        _ = u * (pow2 128 - u) + u * remA - d * remB * P := hright
    rw [hleft] at hmain
    have h128 : pow2 128 = pow2 127 + pow2 127 := by decide
    have hcomp : pow2 128 - u = pow2 127 - R := by dsimp [R, u]; omega
    have hroot : u * (pow2 128 - u) = pow2 254 - R * R := by
      rw [hcomp, hu_eq, hprod]
    rw [hroot] at hmain
    omega
  have hP2pos : 0 < P * P := Int.mul_pos hPpos hPpos
  have hRHS_low : -(170 * pow2 214) ≤
      -(R * R) + u * remA - d * remB * P := by
    have hc : 169 * pow2 214 + 26 * pow2 203 + pow2 192 + pow2 192 ≤
        170 * pow2 214 := by decide
    omega
  have hRHS_hi : -(R * R) + u * remA - d * remB * P ≤
      170 * pow2 214 := by
    have hc : pow2 192 ≤ 170 * pow2 214 := by decide
    omega
  have hPlow : -(170 * pow2 214) ≤ P * P * X := by
    rw [hid]; exact hRHS_low
  have hPhigh : P * P * X ≤ 170 * pow2 214 := by
    rw [hid]; exact hRHS_hi
  constructor
  · have hPB : P * P * (170 * pow2 86) =
        170 * pow2 214 := by
      rw [hP2]
      decide
    have hneg : P * P * (-(170 * pow2 86)) =
        -(170 * pow2 214) := by
      rw [Int.mul_neg, hPB]
    have hm : P * P * (-(170 * pow2 86)) ≤ P * P * X := by
      rw [hneg]; exact hPlow
    exact Int.le_of_mul_le_mul_left hm hP2pos
  · have hPB : P * P * (170 * pow2 86) =
        170 * pow2 214 := by
      rw [hP2]
      decide
    have hm : P * P * X ≤ P * P * (170 * pow2 86) := by
      rw [hPB]; exact hPhigh
    exact Int.le_of_mul_le_mul_left hm hP2pos

theorem recipStage64_after_stage32_residual_tight4 {d32 d1 : Int}
    (hd32lo : pow2 31 ≤ d32) (hd32hi : d32 < pow2 32)
    (hd1lo : 0 ≤ d1) (hd1hi : d1 < pow2 32) :
    -((170 * pow2 86)) ≤
      (d32 * pow2 32 + d1) *
        recipStage64 (d32 * pow2 32 + d1) (recipStage32 d32 * pow2 32) -
        pow2 126 ∧
      (d32 * pow2 32 + d1) *
        recipStage64 (d32 * pow2 32 + d1) (recipStage32 d32 * pow2 32) -
        pow2 126 ≤ (170 * pow2 86) := by
  let z := recipStage32 d32
  let d64 := d32 * pow2 32 + d1
  let y := z * pow2 32
  change -((170 * pow2 86)) ≤ d64 * recipStage64 d64 y - pow2 126 ∧
    d64 * recipStage64 d64 y - pow2 126 ≤ (170 * pow2 86)
  have hz := recipStage32_bounds d32
  have hR := recipStage64_input_residual_tight4 hd32lo hd32hi hd1lo hd1hi
  have hR' : -((13 * pow2 107 + pow2 96)) ≤ d64 * y - pow2 127 ∧
      d64 * y - pow2 127 ≤ (13 * pow2 107 + pow2 96) := by
    dsimp [z, d64, y] at hR ⊢
    exact hR
  have hd64_nonneg : 0 ≤ d64 := by
    dsimp [d64]
    exact Int.add_nonneg (Int.mul_nonneg (by
      have hp : (0:Int) ≤ pow2 31 := by decide
      omega) (by decide)) hd1lo
  have hd64_lt : d64 < pow2 64 := by
    dsimp [d64]
    have hd32le : d32 ≤ pow2 32 - 1 := by omega
    have hd1le : d1 ≤ pow2 32 - 1 := by omega
    have h1 : d32 * pow2 32 ≤ (pow2 32 - 1) * pow2 32 :=
      Int.mul_le_mul_of_nonneg_right hd32le (by decide : (0:Int) ≤ pow2 32)
    have hconst : (pow2 32 - 1) * pow2 32 + (pow2 32 - 1) = pow2 64 - 1 := by decide
    omega
  have hy_nonneg : 0 ≤ y := by
    dsimp [y]
    exact Int.mul_nonneg hz.1 (by decide)
  have hy_lt : y < pow2 64 := by
    dsimp [y]
    have h1 : z * pow2 32 ≤ (pow2 32 - 1) * pow2 32 :=
      Int.mul_le_mul_of_nonneg_right (by omega : z ≤ pow2 32 - 1)
        (by decide : (0:Int) ≤ pow2 32)
    have hconst : (pow2 32 - 1) * pow2 32 = pow2 64 - pow2 32 := by decide
    omega
  exact recipStage64_output_residual_tight4 hd64_nonneg hd64_lt hy_nonneg hy_lt hR'


/-- Lift of the 64-bit residual to the full 96-bit divisor.  With
    `d96 = d64 * 2^32 + dlow`, the residual entering `recipStageFinal`
    satisfies `|d96 * y3 - 2^158| <= 2^136`. -/
theorem recipStageFinal_input_residual_tight4 {d32 d1 dlow : Int}
    (hd32lo : pow2 31 ≤ d32) (hd32hi : d32 < pow2 32)
    (hd1lo : 0 ≤ d1) (hd1hi : d1 < pow2 32)
    (hdlowlo : 0 ≤ dlow) (hdlowhi : dlow < pow2 32) :
    -(171 * pow2 118) ≤
      (((d32 * pow2 32 + d1) * pow2 32 + dlow) *
        recipStage64 (d32 * pow2 32 + d1) (recipStage32 d32 * pow2 32) -
        pow2 158) ∧
      (((d32 * pow2 32 + d1) * pow2 32 + dlow) *
        recipStage64 (d32 * pow2 32 + d1) (recipStage32 d32 * pow2 32) -
        pow2 158) ≤ 171 * pow2 118 := by
  let z := recipStage32 d32
  let d64 := d32 * pow2 32 + d1
  let y := z * pow2 32
  let y3 := recipStage64 d64 y
  let d96 := d64 * pow2 32 + dlow
  let R3 := d64 * y3 - pow2 126
  let E96 := d96 * y3 - pow2 158
  change -(171 * pow2 118) ≤ E96 ∧ E96 ≤ 171 * pow2 118
  have hz := recipStage32_bounds d32
  have hR3 := recipStage64_after_stage32_residual_tight4 hd32lo hd32hi hd1lo hd1hi
  have hR3' : -((170 * pow2 86)) ≤ R3 ∧ R3 ≤ (170 * pow2 86) := by
    dsimp [R3, d64, y3, y, z] at hR3 ⊢
    exact hR3
  have hd64_nonneg : 0 ≤ d64 := by
    dsimp [d64]
    exact Int.add_nonneg (Int.mul_nonneg (by
      have hp : (0:Int) ≤ pow2 31 := by decide
      omega) (by decide)) hd1lo
  have hd64_lt : d64 < pow2 64 := by
    dsimp [d64]
    have hd32le : d32 ≤ pow2 32 - 1 := by omega
    have hd1le : d1 ≤ pow2 32 - 1 := by omega
    have h1 : d32 * pow2 32 ≤ (pow2 32 - 1) * pow2 32 :=
      Int.mul_le_mul_of_nonneg_right hd32le (by decide : (0:Int) ≤ pow2 32)
    have hconst : (pow2 32 - 1) * pow2 32 + (pow2 32 - 1) = pow2 64 - 1 := by decide
    omega
  have hy_nonneg : 0 ≤ y := by
    dsimp [y]
    exact Int.mul_nonneg hz.1 (by decide)
  have hy_lt : y < pow2 64 := by
    dsimp [y]
    have h1 : z * pow2 32 ≤ (pow2 32 - 1) * pow2 32 :=
      Int.mul_le_mul_of_nonneg_right (by omega : z ≤ pow2 32 - 1)
        (by decide : (0:Int) ≤ pow2 32)
    have hconst : (pow2 32 - 1) * pow2 32 = pow2 64 - pow2 32 := by decide
    omega
  have hy3 := recipStage64_bounds hd64_nonneg hd64_lt hy_nonneg hy_lt
  have hy3_nonneg : 0 ≤ y3 := hy3.1
  have hy3_lt : y3 < pow2 64 := hy3.2
  have hid : E96 = R3 * pow2 32 + dlow * y3 := by
    dsimp [E96, R3, d96]
    have hconst : pow2 126 * pow2 32 = pow2 158 := by decide
    have hterm : (d64 * pow2 32) * y3 = (d64 * y3) * pow2 32 := by
      simp [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    rw [Int.add_mul, hterm]
    rw [Int.sub_mul, Int.mul_comm dlow y3, ← hconst]
    omega
  have hRmul_lo : -((170 * pow2 118)) ≤ R3 * pow2 32 := by
    have hm := Int.mul_le_mul_of_nonneg_right hR3'.1 (by decide : (0:Int) ≤ pow2 32)
    have heq : (-(170 * pow2 86)) * pow2 32 = -(170 * pow2 118) := by decide
    rwa [heq] at hm
  have hRmul_hi : R3 * pow2 32 ≤ (170 * pow2 118) := by
    have hm := Int.mul_le_mul_of_nonneg_right hR3'.2 (by decide : (0:Int) ≤ pow2 32)
    have heq : (170 * pow2 86) * pow2 32 = (170 * pow2 118) := by decide
    rwa [heq] at hm
  have hlow_lo : 0 ≤ dlow * y3 := Int.mul_nonneg hdlowlo hy3_nonneg
  have hlow_hi : dlow * y3 ≤ pow2 96 := by
    have hdl_le : dlow ≤ pow2 32 := by omega
    have hy3_le : y3 ≤ pow2 64 := by omega
    have hm := Int.mul_le_mul hdl_le hy3_le hy3_nonneg
      (by decide : (0:Int) ≤ pow2 32)
    have heq : pow2 32 * pow2 64 = pow2 96 := by decide
    rwa [heq] at hm
  rw [hid]
  constructor
  · have hc : -(171 * pow2 118) ≤ -((170 * pow2 118)) := by decide
    omega
  · have hc : (170 * pow2 118) + pow2 96 ≤ 171 * pow2 118 := by decide
    omega


theorem recipStageFinal_residual_bound_closed {d y : Int}
    (hdlo : pow2 95 ≤ d) (hdhi : d < pow2 96)
    (hy0 : 0 ≤ y) (hy64 : y ≤ pow2 64)
    (hE : -(225 * pow2 118 + 32 * pow2 107) ≤ d * y - pow2 158 ∧
      d * y - pow2 158 ≤ 225 * pow2 118 + 32 * pow2 107) :
    -(50633 * pow2 236) ≤
      pow2 158 * pow2 158 - d * (recipStageFinal d y * pow2 94) ∧
      pow2 158 * pow2 158 - d * (recipStageFinal d y * pow2 94) ≤
        50633 * pow2 236 := by
  let T := pow2 158
  let Rmax := 50633 * pow2 236
  change -Rmax ≤ T * T - d * (recipStageFinal d y * pow2 94) ∧
    T * T - d * (recipStageFinal d y * pow2 94) ≤ Rmax
  let E := T - d * y
  let err := y * recipRem1 d y + recipRem2 d y * pow2 32
  have hT : T = pow2 158 := rfl
  have hE' : -(225 * pow2 118 + 32 * pow2 107) ≤ E ∧ E ≤ 225 * pow2 118 + 32 * pow2 107 := by
    dsimp [E, T]; omega
  have hBpos : (0:Int) ≤ 225 * pow2 118 + 32 * pow2 107 := by decide
  have hEsq : E * E ≤ 50632 * pow2 236 + pow2 235 := by
    have h := sq_le_bound hE'.1 hE'.2 hBpos
    have hq : (225 * pow2 118 + 32 * pow2 107) * (225 * pow2 118 + 32 * pow2 107) ≤
        50632 * pow2 236 + pow2 235 := by decide
    exact Int.le_trans h hq
  have hEsq0 : 0 ≤ E * E := by
    by_cases h : 0 ≤ E
    · exact Int.mul_nonneg h h
    · have hn : 0 ≤ -E := by omega
      have h := Int.mul_nonneg hn hn
      rwa [Int.neg_mul_neg] at h
  have herr := recipStageFinal_error_bounds64 (d := d) (y := y) hy0 hy64
  have herr' : 0 ≤ err ∧ err ≤ pow2 96 + pow2 94 := by
    dsimp [err]; exact herr
  have hd0 : 0 ≤ d := by
    have hp : (0:Int) ≤ pow2 95 := by decide
    omega
  have hd_le : d ≤ pow2 96 := by omega
  have hd_err0 : 0 ≤ d * err := Int.mul_nonneg hd0 herr'.1
  have hd_err : d * err ≤ pow2 192 + pow2 190 := by
    have h1 : d * err ≤ pow2 96 * err :=
      Int.mul_le_mul_of_nonneg_right hd_le herr'.1
    have h2 : pow2 96 * err ≤ pow2 96 * (pow2 96 + pow2 94) :=
      Int.mul_le_mul_of_nonneg_left herr'.2 (by decide : (0:Int) ≤ pow2 96)
    have h3 : pow2 96 * (pow2 96 + pow2 94) = pow2 192 + pow2 190 := by decide
    have := Int.le_trans h1 h2
    rwa [h3] at this
  have hid := recipStageFinal_residual d y
  have hid' : T * T - d * (recipStageFinal d y * pow2 94) =
      E * E + d * err := by
    dsimp [T, E, err] at hid ⊢
    exact hid
  rw [hid']
  constructor
  · have hc : -(50633 * pow2 236) ≤ 0 := by decide
    omega
  · have hc : 50632 * pow2 236 + pow2 235 + (pow2 192 + pow2 190) ≤
        50633 * pow2 236 := by decide
    omega


/-- Closed final-stage residual bound below the `2^252` threshold. -/
theorem recipStageFinal_residual_below_252 {d y : Int}
    (hdlo : pow2 95 ≤ d) (hdhi : d < pow2 96)
    (hy0 : 0 ≤ y) (hy64 : y ≤ pow2 64)
    (hE : -(225 * pow2 118 + 32 * pow2 107) ≤ d * y - pow2 158 ∧
      d * y - pow2 158 ≤ 225 * pow2 118 + 32 * pow2 107) :
    -(pow2 252) ≤ pow2 158 * pow2 158 -
        d * (recipStageFinal d y * pow2 94) ∧
      pow2 158 * pow2 158 - d * (recipStageFinal d y * pow2 94) ≤ pow2 252 := by
  have h := recipStageFinal_residual_bound_closed hdlo hdhi hy0 hy64 hE
  have hR : 50633 * pow2 236 ≤ pow2 252 := by decide
  constructor
  · omega
  · omega

theorem recipStageFinal_residual_below_251 {d32 d1 dlow : Int}
    (hd32lo : pow2 31 ≤ d32) (hd32hi : d32 < pow2 32)
    (hd1lo : 0 ≤ d1) (hd1hi : d1 < pow2 32)
    (hdlowlo : 0 ≤ dlow) (hdlowhi : dlow < pow2 32) :
    let d := (d32 * pow2 32 + d1) * pow2 32 + dlow;
    let y := recipStage64 (d32 * pow2 32 + d1) (recipStage32 d32 * pow2 32);
    -(pow2 251) ≤ pow2 158 * pow2 158 - d * (recipStageFinal d y * pow2 94) ∧
      pow2 158 * pow2 158 - d * (recipStageFinal d y * pow2 94) ≤ pow2 251 := by
  let d64 := d32 * pow2 32 + d1
  let y := recipStage64 d64 (recipStage32 d32 * pow2 32)
  let d := d64 * pow2 32 + dlow
  change -(pow2 251) ≤ pow2 158 * pow2 158 - d * (recipStageFinal d y * pow2 94) ∧
    pow2 158 * pow2 158 - d * (recipStageFinal d y * pow2 94) ≤ pow2 251
  have hz := recipStage32_bounds d32
  have hd64_nonneg : 0 ≤ d64 := by
    dsimp [d64]
    exact Int.add_nonneg (Int.mul_nonneg (by
      have hp : (0:Int) ≤ pow2 31 := by decide
      omega) (by decide)) hd1lo
  have hd64_lt : d64 < pow2 64 := by
    dsimp [d64]
    have hd32le : d32 ≤ pow2 32 - 1 := by omega
    have hd1le : d1 ≤ pow2 32 - 1 := by omega
    have h1 : d32 * pow2 32 ≤ (pow2 32 - 1) * pow2 32 :=
      Int.mul_le_mul_of_nonneg_right hd32le (by decide : (0:Int) ≤ pow2 32)
    have hconst : (pow2 32 - 1) * pow2 32 + (pow2 32 - 1) = pow2 64 - 1 := by decide
    omega
  have hyin_nonneg : 0 ≤ recipStage32 d32 * pow2 32 := by
    exact Int.mul_nonneg hz.1 (by decide)
  have hyin_lt : recipStage32 d32 * pow2 32 < pow2 64 := by
    have h1 : recipStage32 d32 * pow2 32 ≤ (pow2 32 - 1) * pow2 32 :=
      Int.mul_le_mul_of_nonneg_right (by omega : recipStage32 d32 ≤ pow2 32 - 1)
        (by decide : (0:Int) ≤ pow2 32)
    have hconst : (pow2 32 - 1) * pow2 32 = pow2 64 - pow2 32 := by decide
    omega
  have hyb := recipStage64_bounds hd64_nonneg hd64_lt hyin_nonneg hyin_lt
  have hy_nonneg : 0 ≤ y := hyb.1
  have hy_lt : y < pow2 64 := hyb.2
  have hd_nonneg : 0 ≤ d := by
    dsimp [d]
    exact Int.add_nonneg (Int.mul_nonneg hd64_nonneg (by decide)) hdlowlo
  have hd_lt : d < pow2 96 := by
    dsimp [d]
    have hd64le : d64 ≤ pow2 64 - 1 := by omega
    have hlowle : dlow ≤ pow2 32 - 1 := by omega
    have h1 : d64 * pow2 32 ≤ (pow2 64 - 1) * pow2 32 :=
      Int.mul_le_mul_of_nonneg_right hd64le (by decide : (0:Int) ≤ pow2 32)
    have hconst : (pow2 64 - 1) * pow2 32 + (pow2 32 - 1) = pow2 96 - 1 := by decide
    omega
  have hE := recipStageFinal_input_residual_tight4 hd32lo hd32hi hd1lo hd1hi
    hdlowlo hdlowhi
  have hE' : -(171 * pow2 118) ≤ d * y - pow2 158 ∧
      d * y - pow2 158 ≤ 171 * pow2 118 := by
    dsimp [d, y, d64] at hE ⊢
    exact hE
  let E := d * y - pow2 158
  have hEabs : -(171 * pow2 118) ≤ E ∧ E ≤ 171 * pow2 118 := by
    dsimp [E]; exact hE'
  have hEsq : E * E ≤ 29241 * pow2 236 := by
    have h := sq_le_bound hEabs.1 hEabs.2 (by decide : (0:Int) ≤ 171 * pow2 118)
    have hq : (171 * pow2 118) * (171 * pow2 118) = 29241 * pow2 236 := by decide
    rwa [hq] at h
  have hE2nonneg : 0 ≤ E * E := by
    by_cases h : 0 ≤ E
    · exact Int.mul_nonneg h h
    · have hn : 0 ≤ -E := by omega
      have := Int.mul_nonneg hn hn
      rwa [Int.neg_mul_neg] at this
  let err := y * recipRem1 d y + recipRem2 d y * pow2 32
  have herr := recipStageFinal_error_bounds64 (d := d) (y := y) hy_nonneg (by omega)
  have herr' : 0 ≤ err ∧ err ≤ pow2 96 + pow2 94 := by dsimp [err]; exact herr
  have hd_err : d * err ≤ pow2 192 + pow2 190 := by
    have h1 : d * err ≤ pow2 96 * err :=
      Int.mul_le_mul_of_nonneg_right (by omega) herr'.1
    have h2 : pow2 96 * err ≤ pow2 96 * (pow2 96 + pow2 94) :=
      Int.mul_le_mul_of_nonneg_left herr'.2 (by decide : (0:Int) ≤ pow2 96)
    have h3 : pow2 96 * (pow2 96 + pow2 94) = pow2 192 + pow2 190 := by decide
    exact Int.le_trans h1 (by rwa [h3] at h2)
  have hid := recipStageFinal_residual d y
  have hres_eq : pow2 158 * pow2 158 - d * (recipStageFinal d y * pow2 94) =
      E * E + d * err := by
    have hEneg : pow2 158 - d * y = -E := by dsimp [E]; omega
    dsimp [err] at *
    have hid' : pow2 158 * pow2 158 - d * (recipStageFinal d y * pow2 94) =
        (pow2 158 - d * y) * (pow2 158 - d * y) +
          d * (y * recipRem1 d y + recipRem2 d y * pow2 32) := by
      simpa using hid
    rw [hid', hEneg, Int.neg_mul_neg]
  rw [hres_eq]
  have hd_err_nonneg : 0 ≤ d * err := Int.mul_nonneg hd_nonneg herr'.1
  have hsmall : 29241 * pow2 236 + (pow2 192 + pow2 190) ≤ pow2 251 := by decide
  constructor <;> omega

end FixedPoint
