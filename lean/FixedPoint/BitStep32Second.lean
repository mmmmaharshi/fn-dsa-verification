/-
  FixedPoint/BitStep32Second.lean

  Second compiled 32-bit Newton update model:
      t2 = floor(d*w / 2^32)
      v  = floor(w*(2^31 - t2) / 2^32)
      z' = uint32 (v << 3)
  matching the second high-word update and final shift in `recipStage32`.
-/

import FixedPoint.BitStep32

namespace FixedPoint

def step32T2 (d w : Int) : Int := Int.fdiv (d * w) (pow2 32)

def step32R3 (d w : Int) : Int :=
  d * w - step32T2 d w * pow2 32

def step32V (d w : Int) : Int :=
  Int.fdiv (w * (pow2 31 - step32T2 d w)) (pow2 32)

def step32R4 (d w : Int) : Int :=
  w * (pow2 31 - step32T2 d w) - step32V d w * pow2 32

def step32Z (d w : Int) : Int := u32 (step32V d w * 8)

theorem step32R3_eq_fmod (d w : Int) :
    step32R3 d w = Int.fmod (d * w) (pow2 32) := by
  have h := Int.fdiv_mul_add_fmod (d * w) (pow2 32)
  dsimp [step32R3, step32T2]
  omega

theorem step32R4_eq_fmod (d w : Int) :
    step32R4 d w = Int.fmod (w * (pow2 31 - step32T2 d w)) (pow2 32) := by
  have h := Int.fdiv_mul_add_fmod (w * (pow2 31 - step32T2 d w)) (pow2 32)
  dsimp [step32R4, step32V]
  omega

theorem step32R3_bounds (d w : Int) :
    0 ≤ step32R3 d w ∧ step32R3 d w < pow2 32 := by
  rw [step32R3_eq_fmod]
  have hp : 0 < pow2 32 := by decide
  exact ⟨Int.fmod_nonneg_of_pos _ hp, Int.fmod_lt_of_pos _ hp⟩

theorem step32R4_bounds (d w : Int) :
    0 ≤ step32R4 d w ∧ step32R4 d w < pow2 32 := by
  rw [step32R4_eq_fmod]
  have hp : 0 < pow2 32 := by decide
  exact ⟨Int.fmod_nonneg_of_pos _ hp, Int.fmod_lt_of_pos _ hp⟩

theorem step32V_residual_decomp (d w : Int) :
    pow2 32 * pow2 32 * (d * step32V d w - pow2 60) =
      -(d * w - pow2 62) * (d * w - pow2 62) +
        d * w * step32R3 d w - d * step32R4 d w * pow2 32 := by
  let P := pow2 32
  let u := d * w
  let t := step32T2 d w
  let r3 := step32R3 d w
  let r4 := step32R4 d w
  let v := step32V d w
  let R := u - pow2 62
  have hT := Int.fdiv_mul_add_fmod (d * w) P
  have hV := Int.fdiv_mul_add_fmod (w * (pow2 31 - step32T2 d w)) P
  have ht : t * P = u - r3 := by dsimp [t, P, u, r3, step32R3]; omega
  have hv : v * P = w * (pow2 31 - t) - r4 := by
    dsimp [v, P, t, r4, step32R4]; omega
  have hdv : d * v * (P * P) =
      u * (pow2 63 - u) + u * r3 - d * r4 * P := by
    have hmul := congrArg (fun x => d * P * x) hv
    have hleft : d * P * (v * P) = d * v * (P * P) := by
      simp [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    rw [hleft] at hmul
    rw [hmul]
    have hsplit : d * P * (w * (pow2 31 - t) - r4) =
        d * P * (w * (pow2 31 - t)) - d * P * r4 := by rw [Int.mul_sub]
    rw [hsplit]
    have hwe : d * P * (w * (pow2 31 - t)) =
        u * (pow2 63) - u * (t * P) := by
      have hsub : w * (pow2 31 - t) = w * pow2 31 - w * t := by rw [Int.mul_sub]
      rw [hsub, Int.mul_sub]
      have h31 : d * P * (w * pow2 31) = u * pow2 63 := by
        have hpow : P * pow2 31 = pow2 63 := by dsimp [P]; decide
        dsimp [u]
        calc
          d * P * (w * pow2 31) = d * w * (P * pow2 31) := by
            simp [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
          _ = d * w * pow2 63 := by rw [hpow]
      have hwt : d * P * (w * t) = u * (t * P) := by
        dsimp [u]
        simp [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
      rw [h31, hwt]
    rw [hwe]
    have hPcomm : d * P * r4 = d * r4 * P := by
      rw [Int.mul_assoc d P r4, Int.mul_comm P r4, ← Int.mul_assoc d r4 P]
    rw [ht, hPcomm]
    rw [Int.mul_sub u u r3, Int.mul_sub u (pow2 63) u]
    omega
  have hL : P * P * (d * v - pow2 60) = d * v * (P * P) - P * P * pow2 60 := by
    rw [Int.mul_sub]
    rw [Int.mul_comm (P * P) (d * v)]
  have hc1 : 2 * pow2 62 = pow2 63 := by decide
  have hc2 : pow2 62 * pow2 62 = pow2 124 := by decide
  have hc3 : P * P * pow2 60 = pow2 124 := by dsimp [P]; decide
  have hsq := int_sq_sub_expand u (pow2 62)
  have hsq' : (u - pow2 62) * (u - pow2 62) =
      u * u - u * pow2 63 + pow2 62 * pow2 62 := by
    rw [hsq]
    have h2 : 2 * (u * pow2 62) = u * pow2 63 := by
      rw [← Int.mul_assoc 2 u (pow2 62), Int.mul_comm 2 u,
        Int.mul_assoc u 2 (pow2 62), hc1]
    rw [h2]
  rw [hL, hdv]
  change u * (pow2 63 - u) + u * r3 - d * r4 * P - P * P * pow2 60 =
    -(u - pow2 62) * (u - pow2 62) + u * r3 - d * r4 * P
  rw [Int.mul_sub u (pow2 63) u, hc3, Int.neg_mul, hsq', hc2]
  have hneg : -(u * u - u * pow2 63 + pow2 124) =
      -(u * u) + u * pow2 63 - pow2 124 := by omega
  rw [hneg]
  omega


/-- Second compiled 32-bit Newton update contracts the first-step residual:
    if `|d*w - 2^62| <= 2^55`, then `|d*step32V d w - 2^60| <= 2^47`. -/
theorem step32V_contract {d w : Int}
    (hd0 : 0 ≤ d) (hdP : d < pow2 32)
    (hw0 : 0 ≤ w) (hwP : w < pow2 32)
    (hR : -(pow2 55) ≤ d * w - pow2 62 ∧
      d * w - pow2 62 ≤ pow2 55) :
    -(pow2 47) ≤ d * step32V d w - pow2 60 ∧
      d * step32V d w - pow2 60 ≤ pow2 47 := by
  let P := pow2 32
  let u := d * w
  let r3 := step32R3 d w
  let r4 := step32R4 d w
  let v := step32V d w
  let R := u - pow2 62
  let X := d * v - pow2 60
  have hPpos : 0 < P := by decide
  have hP2 : P * P = pow2 64 := by dsimp [P]; decide
  have hR' : -pow2 55 ≤ R ∧ R ≤ pow2 55 := by dsimp [R, u]; exact hR
  have hR0 : 0 ≤ R * R := by
    by_cases h : 0 ≤ R
    · exact Int.mul_nonneg h h
    · have hn : 0 ≤ -R := by omega
      have := Int.mul_nonneg hn hn
      rwa [Int.neg_mul_neg] at this
  have hRsq : R * R ≤ pow2 110 := by
    have h := sq_le_bound hR'.1 hR'.2 (by decide : (0:Int) ≤ pow2 55)
    have hq : pow2 55 * pow2 55 = pow2 110 := by decide
    rwa [hq] at h
  have hu0 : 0 ≤ u := by
    have hc : (0:Int) ≤ pow2 62 - pow2 55 := by decide
    omega
  have huP : u < P * P := by
    rw [hP2]
    have hc : pow2 62 + pow2 55 < pow2 64 := by decide
    omega
  have hr3 := step32R3_bounds d w
  have hr4 := step32R4_bounds d w
  have hterm1_lo : 0 ≤ u * r3 := Int.mul_nonneg hu0 hr3.1
  have hterm1_hi : u * r3 < pow2 96 := by
    have h1 : u * r3 ≤ u * P :=
      Int.mul_le_mul_of_nonneg_left (by omega) hu0
    have h2 : u * P < P * P * P :=
      Int.mul_lt_mul_of_pos_right huP hPpos
    have h3 := Int.lt_of_le_of_lt h1 h2
    have hq : P * P * P = pow2 96 := by dsimp [P]; decide
    rwa [hq] at h3
  have hdr4_lo : 0 ≤ d * r4 := Int.mul_nonneg hd0 hr4.1
  have hterm2_lo : 0 ≤ d * r4 * P :=
    Int.mul_nonneg hdr4_lo (Int.le_of_lt hPpos)
  have hterm2_hi : d * r4 * P < pow2 96 := by
    have hdr : d * r4 < P * P := by
      have h1 : d * r4 ≤ d * P :=
        Int.mul_le_mul_of_nonneg_left (by omega) hd0
      have h2 : d * P < P * P := Int.mul_lt_mul_of_pos_right hdP hPpos
      exact Int.lt_of_le_of_lt h1 h2
    have h3 := Int.mul_lt_mul_of_pos_right hdr hPpos
    have hq : P * P * P = pow2 96 := by dsimp [P]; decide
    rwa [hq] at h3
  have hdec := step32V_residual_decomp d w
  have hdec' : P * P * X = -(R * R) + u * r3 - d * r4 * P := by
    dsimp [P, X, u, r3, r4, v, R] at hdec ⊢
    have hneg : -(d * w - pow2 62) * (d * w - pow2 62) =
        -((d * w - pow2 62) * (d * w - pow2 62)) := by
      rw [Int.neg_mul]
    rw [hneg] at hdec
    exact hdec
  have hP2pos : 0 < P * P := Int.mul_pos hPpos hPpos
  have hRHS_low : -pow2 111 ≤ -(R * R) + u * r3 - d * r4 * P := by
    have hc : pow2 110 + pow2 96 ≤ pow2 111 := by decide
    omega
  have hRHS_hi : -(R * R) + u * r3 - d * r4 * P ≤ pow2 111 := by
    have hc : pow2 96 ≤ pow2 111 := by decide
    omega
  have hPlow : -(pow2 111) ≤ P * P * X := by rw [hdec']; exact hRHS_low
  have hPhigh : P * P * X ≤ pow2 111 := by rw [hdec']; exact hRHS_hi
  constructor
  · have hP47 : P * P * (-(pow2 47)) = -pow2 111 := by
      dsimp [P]
      have hm : (pow2 32 * pow2 32) * (-(pow2 47)) =
          -((pow2 32 * pow2 32) * pow2 47) := by
        rw [Int.mul_neg]
      rw [hm]
      decide
    have hm : P * P * (-(pow2 47)) ≤ P * P * X := by
      rw [hP47]
      exact hPlow
    exact Int.le_of_mul_le_mul_left hm hP2pos
  · have hP47 : P * P * pow2 47 = pow2 111 := by dsimp [P]; decide
    have hm : P * P * X ≤ P * P * pow2 47 := by
      rw [hP47]
      exact hPhigh
    exact Int.le_of_mul_le_mul_left hm hP2pos


theorem step32W_bounds {d z : Int}
    (hd0 : 0 ≤ d) (hdP : d < pow2 32)
    (hz0 : 0 ≤ z) (hzP : z < pow2 32) :
    0 ≤ step32W d z ∧ step32W d z < pow2 32 := by
  let P := pow2 32
  have hPpos : 0 < P := by decide
  have hPP : P * P = pow2 64 := by dsimp [P]; decide
  have hdz0 : 0 ≤ d * z := Int.mul_nonneg hd0 hz0
  have hdzP : d * z < P * P := by
    have h1 : d * z ≤ d * P :=
      Int.mul_le_mul_of_nonneg_left (by omega) hd0
    have h2 : d * P < P * P := Int.mul_lt_mul_of_pos_right hdP hPpos
    exact Int.lt_of_le_of_lt h1 h2
  have ht := fdiv_bounds_aux (P := P) hPpos hdz0 hdzP
  have he0 : 0 ≤ P - step32T d z := by dsimp [step32T, P] at ht ⊢; omega
  have heP : P - step32T d z ≤ P := by dsimp [step32T, P] at ht ⊢; omega
  have hze0 : 0 ≤ z * (P - step32T d z) := Int.mul_nonneg hz0 he0
  have hzeP : z * (P - step32T d z) < P * P := by
    have h1 : z * (P - step32T d z) ≤ z * P :=
      Int.mul_le_mul_of_nonneg_left heP hz0
    have h2 : z * P < P * P := Int.mul_lt_mul_of_pos_right hzP hPpos
    exact Int.lt_of_le_of_lt h1 h2
  dsimp [step32W, P]
  exact fdiv_bounds_aux hPpos hze0 hzeP

theorem recipSeed31_gt_pow2_30 {d : Int}
    (hdlo : pow2 31 ≤ d) (hdhi : d < pow2 32) :
    pow2 30 < recipSeed31 d := by
  let P := pow2 32
  let h := Int.fdiv (seedC2 * d) P
  have hPpos : 0 < P := by decide
  have hd0 : 0 ≤ d := by
    have hp : (0:Int) ≤ pow2 31 := by decide
    omega
  have hdyP : seedC2 * d < P * P := by
    have h1 : seedC2 * d ≤ seedC2 * P :=
      Int.mul_le_mul_of_nonneg_left (by omega) (by decide : (0:Int) ≤ seedC2)
    have h2 : seedC2 * P < P * P :=
      Int.mul_lt_mul_of_pos_right (by decide : seedC2 < P) hPpos
    exact Int.lt_of_le_of_lt h1 h2
  have hb := fdiv_bounds_aux (P := P) hPpos
    (Int.mul_nonneg (by decide : (0:Int) ≤ seedC2) hd0) hdyP
  have hhP : h < P := hb.2
  have hseed := recipSeed31_eq_affine hdlo hdhi
  have hz : recipSeed31 d = seedC1 + P - h := by dsimp [P, h]; exact hseed
  have hc1 : pow2 30 < seedC1 := by decide
  omega

theorem mulhi32_eq_fdiv {a b : Int}
    (ha0 : 0 ≤ a) (haP : a < pow2 32)
    (hb0 : 0 ≤ b) (hbP : b < pow2 32) :
    mulhi32 a b = Int.fdiv (a * b) (pow2 32) := by
  have hPpos : 0 < pow2 32 := by decide
  have hP2 : pow2 32 * pow2 32 = pow2 64 := by decide
  have hab0 : 0 ≤ a * b := Int.mul_nonneg ha0 hb0
  have habP : a * b < pow2 32 * pow2 32 := by
    have h1 : a * b ≤ a * pow2 32 :=
      Int.mul_le_mul_of_nonneg_left (by omega) ha0
    have h2 : a * pow2 32 < pow2 32 * pow2 32 :=
      Int.mul_lt_mul_of_pos_right haP hPpos
    exact Int.lt_of_le_of_lt h1 h2
  have hbnd := fdiv_bounds_aux (P := pow2 32) hPpos hab0 habP
  dsimp [mulhi32, u32]
  exact emod_nonneg_eq_self hPpos hbnd.1 hbnd.2

theorem neg32_eq {t : Int} (ht0 : 0 < t) (htP : t < pow2 32) :
    neg32 t = pow2 32 - t := by
  have hPpos : 0 < pow2 32 := by decide
  dsimp [neg32, u32]
  have h := emod_neg_eq_add hPpos (a := -t) (by omega) (by omega)
  rw [h]
  omega

theorem bridge_mulhi32_fdiv {a b : Int}
    (ha0 : 0 ≤ a) (haP : a < pow2 32)
    (hb0 : 0 ≤ b) (hbP : b < pow2 32) :
    mulhi32 a b = Int.fdiv (a * b) (pow2 32) :=
  mulhi32_eq_fdiv ha0 haP hb0 hbP


/-- Word-level bridge: on normalized 32-bit inputs the exact uint32 stage
    `recipStage32` equals `step32Z d (step32W d (recipSeed31 d))`. -/
theorem recipStage32_eq_step32Z {d : Int}
    (hdlo : pow2 31 ≤ d) (hdhi : d < pow2 32) :
    recipStage32 d = step32Z d (step32W d (recipSeed31 d)) := by
  let P := pow2 32
  let z := recipSeed31 d
  let w := step32W d z
  have hPpos : 0 < P := by decide
  have hd0 : 0 ≤ d := by
    have hp : (0:Int) ≤ pow2 31 := by decide
    omega
  have hdP : d < P := by dsimp [P]; exact hdhi
  have hz := recipSeed31_bounds d
  have hz0 : 0 ≤ z := hz.1
  have hzP : z < P := by dsimp [P]; exact hz.2
  have hz30 : pow2 30 < z := by dsimp [z]; exact recipSeed31_gt_pow2_30 hdlo hdhi
  have hP2 : P * P = pow2 64 := by dsimp [P]; decide
  have hdz0 : 0 ≤ d * z := Int.mul_nonneg hd0 hz0
  have hdzP : d * z < P * P := by
    have h1 : d * z ≤ d * P :=
      Int.mul_le_mul_of_nonneg_left (by omega) hd0
    have h2 : d * P < P * P := Int.mul_lt_mul_of_pos_right hdP hPpos
    exact Int.lt_of_le_of_lt h1 h2
  let t := Int.fdiv (d * z) P
  have ht_b := fdiv_bounds_aux (P := P) hPpos hdz0 hdzP
  have hP32 : (0:Int) < pow2 32 := by decide
  have hzpos : 0 < z := by
    have hp : (0:Int) < pow2 30 := by decide
    omega
  have hdz_gt : P < d * z := by
    have h1' : pow2 31 * pow2 30 < pow2 31 * z :=
      Int.mul_lt_mul_of_pos_left hz30 (by decide : (0:Int) < pow2 31)
    have h1 : pow2 61 < pow2 31 * z := by
      have hq : pow2 31 * pow2 30 = pow2 61 := by decide
      rwa [hq] at h1'
    have h2 : pow2 31 * z ≤ d * z :=
      Int.mul_le_mul_of_nonneg_right hdlo (Int.le_of_lt hzpos)
    have h3 : P < pow2 61 := by dsimp [P]; decide
    exact Int.lt_of_lt_of_le (Int.lt_trans h3 h1) h2
  have ht0 : 0 < t := by
    by_cases hle : t ≤ 0
    · have ht_zero : t = 0 := by omega
      have hf0 := Int.fmod_nonneg_of_pos (d * z) hPpos
      have hfP := Int.fmod_lt_of_pos (d * z) hPpos
      have hT := Int.fdiv_mul_add_fmod (d * z) P
      have ht_zero' : Int.fdiv (d * z) P = 0 := by
        simpa [t] using ht_zero
      have hmod : Int.fmod (d * z) P = d * z := by
        dsimp [P] at hT ht_zero' ⊢
        rw [ht_zero', Int.zero_mul, Int.zero_add] at hT
        exact hT
      omega
    · omega
  have hmul_dz : mulhi32 d z = t := by
    have h := mulhi32_eq_fdiv hd0 hdP hz0 hzP
    simpa [t, step32T, P] using h
  have hneg : neg32 (mulhi32 d z) = P - t := by
    rw [hmul_dz]
    have htP : t < pow2 32 := by
      have h := ht_b.2
      dsimp [t, P] at h ⊢
      exact h
    exact neg32_eq ht0 htP
  have hw_eq : mulhi32 z (neg32 (mulhi32 d z)) = w := by
    rw [hneg]
    have he0 : 0 ≤ P - t := by omega
    have heP : P - t < P := by omega
    have h := mulhi32_eq_fdiv hz0 hzP he0 heP
    simpa [w, z, step32W, step32T, t, P] using h
  have hw := step32W_bounds hd0 hdP hz0 hzP
  have hw0 : 0 ≤ w := hw.1
  have hwP : w < P := by dsimp [P]; exact hw.2
  have hR := step32W_self_contract hdlo hdhi
  have hR_hi : d * w ≤ pow2 62 + pow2 55 := by
    have h := hR.2
    dsimp [w, z] at h ⊢
    omega
  have hdw0 : 0 ≤ d * w := Int.mul_nonneg hd0 hw0
  have hdwP : d * w < P * P := by
    have h1 : d * w ≤ d * P :=
      Int.mul_le_mul_of_nonneg_left (by omega) hd0
    have h2 : d * P < P * P := Int.mul_lt_mul_of_pos_right hdP hPpos
    exact Int.lt_of_le_of_lt h1 h2
  let t2 := step32T2 d w
  have ht2_b := fdiv_bounds_aux (P := P) hPpos hdw0 hdwP
  have ht2_0 : 0 ≤ t2 := ht2_b.1
  have ht2_P : t2 < P := ht2_b.2
  have ht2_le31 : t2 ≤ pow2 31 := by
    have hP_le : t2 * P ≤ d * w := by
      have h := Int.fdiv_mul_add_fmod (d * w) P
      have hf := Int.fmod_nonneg_of_pos (d * w) hPpos
      dsimp [t2, step32T2, P] at h hf ⊢
      omega
    by_cases h : t2 ≤ pow2 31
    · exact h
    · have hge : pow2 31 + 1 ≤ t2 := by omega
      have hm := Int.mul_le_mul_of_nonneg_right hge (Int.le_of_lt hPpos)
      have hnum : (pow2 31 + 1) * P > pow2 62 + pow2 55 := by dsimp [P]; decide
      omega
  have ht2_eq : mulhi32 d w = t2 := by
    rw [mulhi32_eq_fdiv hd0 hdP hw0 hwP]
    dsimp [t2, step32T2]
  have hsub : sub32 0x80000000 t2 = pow2 31 - t2 := by
    have hlit : (0x80000000 : Int) = pow2 31 := by decide
    dsimp [sub32, u32]
    rw [hlit]
    have h31P : pow2 31 < P := by dsimp [P]; decide
    have hn0 : 0 ≤ pow2 31 - t2 := by omega
    have hnP : pow2 31 - t2 < P := by omega
    exact emod_nonneg_eq_self hPpos hn0 hnP
  have he2_0 : 0 ≤ pow2 31 - t2 := by omega
  have he2_P : pow2 31 - t2 < P := by
    have h31P : pow2 31 < P := by dsimp [P]; decide
    omega
  have hv_eq : mulhi32 w (sub32 0x80000000 (mulhi32 d w)) = step32V d w := by
    rw [ht2_eq, hsub]
    have h := mulhi32_eq_fdiv hw0 hwP he2_0 he2_P
    simpa [step32V, step32T2, t2] using h
  dsimp [recipStage32, step32Z]
  rw [hw_eq]
  rw [hv_eq]


/-- Composed contraction from the seed through both 32-bit updates:
    the second update word satisfies `|d*v - 2^60| <= 2^47`. -/
theorem step32V_after_seed_contract {d : Int}
    (hdlo : pow2 31 ≤ d) (hdhi : d < pow2 32) :
    -(pow2 47) ≤ d * step32V d (step32W d (recipSeed31 d)) - pow2 60 ∧
      d * step32V d (step32W d (recipSeed31 d)) - pow2 60 ≤ pow2 47 := by
  have hd0 : 0 ≤ d := by
    have hp : (0:Int) ≤ pow2 31 := by decide
    omega
  have hdP : d < pow2 32 := hdhi
  have hz := recipSeed31_bounds d
  have hw := step32W_bounds hd0 hdP hz.1 hz.2
  have hR := step32W_self_contract hdlo hdhi
  exact step32V_contract hd0 hdP hw.1 hw.2 hR

/-- Conditional residual bound for the exact uint32 stage when the final
    left shift does not wrap the 32-bit word. -/
theorem recipStage32_residual_bound_of_nowrap {d : Int}
    (hdlo : pow2 31 ≤ d) (hdhi : d < pow2 32)
    (hNowrap : step32V d (step32W d (recipSeed31 d)) * 8 < pow2 32) :
    -(pow2 50) ≤ d * recipStage32 d - pow2 63 ∧
      d * recipStage32 d - pow2 63 ≤ pow2 50 := by
  let w := step32W d (recipSeed31 d)
  let v := step32V d w
  have hV' : -pow2 47 ≤ d * v - pow2 60 ∧
      d * v - pow2 60 ≤ pow2 47 := by
    dsimp [v, w]
    exact step32V_after_seed_contract hdlo hdhi
  have hbr := recipStage32_eq_step32Z hdlo hdhi
  have hz : recipStage32 d = 8 * v := by
    have hvdef : step32V d w = v := rfl
    have hprod : step32V d w * 8 = 8 * v := by
      rw [hvdef, Int.mul_comm]
    have h0 : 0 ≤ 8 * v := by
      have hvlo : -pow2 47 ≤ d * v - pow2 60 := hV'.1
      have hdpos : 0 < d := by
        have hp : (0:Int) < pow2 31 := by decide
        omega
      have hdvpos : 0 < d * v := by
        have hc : (0:Int) < pow2 60 - pow2 47 := by decide
        omega
      have hvpos : 0 < v := Int.pos_of_mul_pos_right hdvpos hdpos
      exact Int.mul_nonneg (by decide : (0:Int) ≤ 8) (Int.le_of_lt hvpos)
    have hlt : 8 * v < pow2 32 := by rw [Int.mul_comm]; exact hNowrap
    rw [hbr]
    change u32 (step32V d w * 8) = 8 * v
    rw [hprod]
    dsimp [u32]
    exact emod_nonneg_eq_self (by decide : (0:Int) < pow2 32) h0 hlt
  have hres : d * recipStage32 d - pow2 63 = 8 * (d * v - pow2 60) := by
    rw [hz, Int.mul_left_comm d 8 v]
    have hp : pow2 63 = 8 * pow2 60 := by decide
    rw [hp]
    exact (Int.mul_sub 8 (d * v) (pow2 60)).symm
  rw [hres]
  constructor
  · have hm := Int.mul_le_mul_of_nonneg_left hV'.1 (by decide : (0:Int) ≤ 8)
    have heq : 8 * (-pow2 47) = -pow2 50 := by decide
    rwa [heq] at hm
  · have hm := Int.mul_le_mul_of_nonneg_left hV'.2 (by decide : (0:Int) ≤ 8)
    have heq : 8 * pow2 47 = pow2 50 := by decide
    rwa [heq] at hm

theorem step32V_contract_tight {d w : Int}
    (hd0 : 0 ≤ d) (hdP : d < pow2 32)
    (hw0 : 0 ≤ w) (hwP : w < pow2 32)
    (hR : -(pow2 54) ≤ d * w - pow2 62 ∧
      d * w - pow2 62 ≤ pow2 54) :
    -(pow2 45) ≤ d * step32V d w - pow2 60 ∧
      d * step32V d w - pow2 60 ≤ pow2 45 := by
  let P := pow2 32
  let u := d * w
  let r3 := step32R3 d w
  let r4 := step32R4 d w
  let v := step32V d w
  let R := u - pow2 62
  let X := d * v - pow2 60
  have hPpos : 0 < P := by decide
  have hP2 : P * P = pow2 64 := by dsimp [P]; decide
  have hR' : -pow2 54 ≤ R ∧ R ≤ pow2 54 := by dsimp [R, u]; exact hR
  have hR0 : 0 ≤ R * R := by
    by_cases h : 0 ≤ R
    · exact Int.mul_nonneg h h
    · have hn : 0 ≤ -R := by omega
      have := Int.mul_nonneg hn hn
      rwa [Int.neg_mul_neg] at this
  have hRsq : R * R ≤ pow2 108 := by
    have h := sq_le_bound hR'.1 hR'.2 (by decide : (0:Int) ≤ pow2 54)
    have hq : pow2 54 * pow2 54 = pow2 108 := by decide
    rwa [hq] at h
  have hu0 : 0 ≤ u := by
    have hc : (0:Int) ≤ pow2 62 - pow2 54 := by decide
    omega
  have huP : u < P * P := by
    rw [hP2]
    have hc : pow2 62 + pow2 54 < pow2 64 := by decide
    omega
  have hr3 := step32R3_bounds d w
  have hr4 := step32R4_bounds d w
  have hterm1_lo : 0 ≤ u * r3 := Int.mul_nonneg hu0 hr3.1
  have hterm1_hi : u * r3 < pow2 96 := by
    have h1 : u * r3 ≤ u * P :=
      Int.mul_le_mul_of_nonneg_left (by omega) hu0
    have h2 : u * P < P * P * P :=
      Int.mul_lt_mul_of_pos_right huP hPpos
    have h3 := Int.lt_of_le_of_lt h1 h2
    have hq : P * P * P = pow2 96 := by dsimp [P]; decide
    rwa [hq] at h3
  have hdr4_lo : 0 ≤ d * r4 := Int.mul_nonneg hd0 hr4.1
  have hterm2_lo : 0 ≤ d * r4 * P :=
    Int.mul_nonneg hdr4_lo (Int.le_of_lt hPpos)
  have hterm2_hi : d * r4 * P < pow2 96 := by
    have hdr : d * r4 < P * P := by
      have h1 : d * r4 ≤ d * P :=
        Int.mul_le_mul_of_nonneg_left (by omega) hd0
      have h2 : d * P < P * P := Int.mul_lt_mul_of_pos_right hdP hPpos
      exact Int.lt_of_le_of_lt h1 h2
    have h3 := Int.mul_lt_mul_of_pos_right hdr hPpos
    have hq : P * P * P = pow2 96 := by dsimp [P]; decide
    rwa [hq] at h3
  have hdec := step32V_residual_decomp d w
  have hdec' : P * P * X = -(R * R) + u * r3 - d * r4 * P := by
    dsimp [P, X, u, r3, r4, v, R] at hdec ⊢
    have hneg : -(d * w - pow2 62) * (d * w - pow2 62) =
        -((d * w - pow2 62) * (d * w - pow2 62)) := by
      rw [Int.neg_mul]
    rw [hneg] at hdec
    exact hdec
  have hP2pos : 0 < P * P := Int.mul_pos hPpos hPpos
  have hRHS_low : -pow2 109 ≤ -(R * R) + u * r3 - d * r4 * P := by
    have hc : pow2 108 + pow2 96 ≤ pow2 109 := by decide
    omega
  have hRHS_hi : -(R * R) + u * r3 - d * r4 * P ≤ pow2 109 := by
    have hc : pow2 96 ≤ pow2 109 := by decide
    omega
  have hPlow : -(pow2 109) ≤ P * P * X := by rw [hdec']; exact hRHS_low
  have hPhigh : P * P * X ≤ pow2 109 := by rw [hdec']; exact hRHS_hi
  constructor
  · have hP47 : P * P * (-(pow2 45)) = -pow2 109 := by
      dsimp [P]
      have hm : (pow2 32 * pow2 32) * (-(pow2 45)) =
          -((pow2 32 * pow2 32) * pow2 45) := by
        rw [Int.mul_neg]
      rw [hm]
      decide
    have hm : P * P * (-(pow2 45)) ≤ P * P * X := by
      rw [hP47]
      exact hPlow
    exact Int.le_of_mul_le_mul_left hm hP2pos
  · have hP47 : P * P * pow2 45 = pow2 109 := by dsimp [P]; decide
    have hm : P * P * X ≤ P * P * pow2 45 := by
      rw [hP47]
      exact hPhigh
    exact Int.le_of_mul_le_mul_left hm hP2pos



theorem step32V_after_seed_contract_tight {d : Int}
    (hdlo : pow2 31 ≤ d) (hdhi : d < pow2 32) :
    -(pow2 45) ≤ d * step32V d (step32W d (recipSeed31 d)) - pow2 60 ∧
      d * step32V d (step32W d (recipSeed31 d)) - pow2 60 ≤ pow2 45 := by
  have hd0 : 0 ≤ d := by
    have hp : (0:Int) ≤ pow2 31 := by decide
    omega
  have hz := recipSeed31_bounds d
  have hw := step32W_bounds hd0 hdhi hz.1 hz.2
  have hR := step32W_self_contract_tight hdlo hdhi
  exact step32V_contract_tight hd0 hdhi hw.1 hw.2 hR

/-- Analytic no-wrap theorem away from the lower endpoint: for
    `d >= 2^31 + 2^17`, the final 8x shift in `recipStage32` stays below
    `2^32`. -/
theorem recipStage32_shift_no_wrap_high {d : Int}
    (hdlo : pow2 31 + pow2 17 ≤ d) (hdhi : d < pow2 32) :
    step32V d (step32W d (recipSeed31 d)) * 8 < pow2 32 := by
  have hp17 : (0:Int) ≤ pow2 17 := by decide
  have hdlo31 : pow2 31 ≤ d := by omega
  have hV := step32V_after_seed_contract_tight hdlo31 hdhi
  have hdv_hi : d * step32V d (step32W d (recipSeed31 d)) ≤
      pow2 60 + pow2 45 := by omega
  by_cases h : step32V d (step32W d (recipSeed31 d)) * 8 < pow2 32
  · exact h
  · have hge : pow2 32 ≤ step32V d (step32W d (recipSeed31 d)) * 8 := by omega
    have hpow : (8:Int) * pow2 29 = pow2 32 := by decide
    have hge8 : 8 * pow2 29 ≤ 8 * step32V d (step32W d (recipSeed31 d)) := by
      have hcomm : step32V d (step32W d (recipSeed31 d)) * 8 =
          8 * step32V d (step32W d (recipSeed31 d)) := by
        rw [Int.mul_comm]
      rw [hpow]
      rwa [hcomm] at hge
    have hvge : pow2 29 ≤ step32V d (step32W d (recipSeed31 d)) :=
      Int.le_of_mul_le_mul_left hge8 (by decide : (0:Int) < 8)
    have hdnonneg : 0 ≤ d := by
      have hp : (0:Int) ≤ pow2 31 + pow2 17 := by decide
      omega
    have hprod_lo : (pow2 31 + pow2 17) * pow2 29 ≤
        d * step32V d (step32W d (recipSeed31 d)) :=
      Int.mul_le_mul hdlo hvge (by decide : (0:Int) ≤ pow2 29) hdnonneg
    have hconst : (pow2 31 + pow2 17) * pow2 29 = pow2 60 + pow2 46 := by decide
    have hbig : pow2 60 + pow2 45 < pow2 60 + pow2 46 := by decide
    omega

theorem recipStage32_residual_bound_high {d : Int}
    (hdlo : pow2 31 + pow2 17 ≤ d) (hdhi : d < pow2 32) :
    -(pow2 50) ≤ d * recipStage32 d - pow2 63 ∧
      d * recipStage32 d - pow2 63 ≤ pow2 50 := by
  have hp17 : (0:Int) ≤ pow2 17 := by decide
  have hd31 : pow2 31 ≤ d := by omega
  exact recipStage32_residual_bound_of_nowrap hd31 hdhi
    (recipStage32_shift_no_wrap_high hdlo hdhi)


theorem recipSeed31_residual_lower_window {d : Int}
    (hdlo : pow2 31 ≤ d) (hdhi : d < pow2 31 + pow2 17) :
    d * recipSeed31 d - pow2 63 ≤ -pow2 58 := by
  let P := pow2 32
  let h := Int.fdiv (seedC2 * d) P
  let z := recipSeed31 d
  have hPpos : 0 < P := by decide
  have hd0 : 0 ≤ d := by
    have hp : (0:Int) ≤ pow2 31 := by decide
    omega
  have hb : pow2 31 + pow2 17 < pow2 32 := by decide
  have hdhi32 : d < pow2 32 := by omega
  have hseed := recipSeed31_eq_affine hdlo hdhi32
  have hz : z = seedC1 + P - h := by dsimp [z, P, h]; exact hseed
  have hT := Int.fdiv_mul_add_fmod (seedC2 * d) P
  have hT' : h * P + Int.fmod (seedC2 * d) P = seedC2 * d := by
    dsimp [h]; exact hT
  have hf0 := Int.fmod_nonneg_of_pos (seedC2 * d) hPpos
  have hfP := Int.fmod_lt_of_pos (seedC2 * d) hPpos
  have hC2d : (seedC2 / 2) * P ≤ seedC2 * d := by
    have h1 := Int.mul_le_mul_of_nonneg_left hdlo (by decide : (0:Int) ≤ seedC2)
    have h2 : seedC2 * pow2 31 = (seedC2 / 2) * P := by dsimp [P]; decide
    rwa [h2] at h1
  have hH : seedC2 / 2 ≤ h := by
    by_cases hle : seedC2 / 2 ≤ h
    · exact hle
    · have hlt : h ≤ seedC2 / 2 - 1 := by omega
      have hm := Int.mul_le_mul_of_nonneg_right hlt (Int.le_of_lt hPpos)
      have hHP : ((seedC2 / 2 - 1) * P) + P = (seedC2 / 2) * P := by
        dsimp [P]; decide
      omega
  have hz_hi : z ≤ seedC1 + P - seedC2 / 2 := by dsimp [z, h] at hH ⊢; omega
  have hz0 : 0 ≤ z := by dsimp [z]; exact (recipSeed31_bounds d).1
  let b := pow2 31 + pow2 17
  have hdle : d ≤ b := by dsimp [b]; omega
  have hb0 : 0 ≤ b := by dsimp [b]; decide
  have hprod : d * z ≤ b * (seedC1 + P - seedC2 / 2) :=
    Int.mul_le_mul hdle hz_hi hz0 hb0
  have hconst : b * (seedC1 + P - seedC2 / 2) - pow2 63 ≤ -pow2 58 := by
    dsimp [b, P]; decide
  dsimp [z] at hprod
  omega

theorem step32W_residual_lower_window {d : Int}
    (hdlo : pow2 31 ≤ d) (hdhi : d < pow2 31 + pow2 17) :
    d * step32W d (recipSeed31 d) - pow2 62 ≤ -pow2 51 := by
  let P := pow2 32
  let z := recipSeed31 d
  let u := d * z
  let r1 := step32R1 d z
  let r2 := step32R2 d z
  let w := step32W d z
  let E := u - pow2 63
  let X := d * w - pow2 62
  have hPpos : 0 < P := by decide
  have hd0 : 0 ≤ d := by
    have hp : (0:Int) ≤ pow2 31 := by decide
    omega
  have hb : pow2 31 + pow2 17 < pow2 32 := by decide
  have hdP : d < P := by dsimp [P]; omega
  have hz := recipSeed31_bounds d
  have hz0 : 0 ≤ z := hz.1
  have hzP : z < P := by dsimp [P]; exact hz.2
  have hElow : E ≤ -pow2 58 := by
    have h := recipSeed31_residual_lower_window hdlo hdhi
    dsimp [E, u, z]; exact h
  have hEneg : E ≤ 0 := by
    have hc : (-pow2 58 : Int) ≤ 0 := by decide
    omega
  have hEsq : pow2 116 ≤ E * E := by
    have hle : pow2 58 ≤ -E := by omega
    have h := Int.mul_le_mul hle hle (by decide : (0:Int) ≤ pow2 58) (by omega : 0 ≤ -E)
    have hneg : (-E) * (-E) = E * E := by rw [Int.neg_mul_neg]
    rw [hneg] at h
    have hq : pow2 58 * pow2 58 = pow2 116 := by decide
    rwa [hq] at h
  have hr1 := step32R1_bounds d z
  have hr2 := step32R2_bounds d z
  have hu0 : 0 ≤ u := Int.mul_nonneg hd0 hz0
  have huP : u < P * P := by
    have h1 : u ≤ d * P := Int.mul_le_mul_of_nonneg_left (by omega) hd0
    have h2 : d * P < P * P := Int.mul_lt_mul_of_pos_right hdP hPpos
    exact Int.lt_of_le_of_lt h1 h2
  have hterm1_hi : u * r1 < pow2 96 := by
    have h1 : u * r1 ≤ u * P :=
      Int.mul_le_mul_of_nonneg_left (by omega) hu0
    have h2 : u * P < P * P * P := Int.mul_lt_mul_of_pos_right huP hPpos
    have h3 := Int.lt_of_le_of_lt h1 h2
    have hq : P * P * P = pow2 96 := by dsimp [P]; decide
    rwa [hq] at h3
  have hterm2_nonneg : 0 ≤ d * r2 * P :=
    Int.mul_nonneg (Int.mul_nonneg hd0 hr2.1) (Int.le_of_lt hPpos)
  have hdec := step32W_residual_decomp d z
  have hdec' : P * P * X = -(E * E) + u * r1 - d * r2 * P := by
    dsimp [P, X, E, u, r1, r2, z, w] at hdec ⊢
    have hneg : -(d * z - pow2 63) * (d * z - pow2 63) =
        -((d * z - pow2 63) * (d * z - pow2 63)) := by rw [Int.neg_mul]
    rw [hneg] at hdec
    exact hdec
  have hRHS_le : P * P * X ≤ -pow2 115 := by
    have hc : pow2 116 - pow2 96 ≥ pow2 115 := by decide
    rw [hdec']
    omega
  have hP2pos : 0 < P * P := Int.mul_pos hPpos hPpos
  have hshift : P * P * X ≤ P * P * (-pow2 51) := by
    have hP2eq : P * P * (-pow2 51) = -pow2 115 := by
      dsimp [P]
      have hm : (pow2 32 * pow2 32) * (-pow2 51) =
          -((pow2 32 * pow2 32) * pow2 51) := by rw [Int.mul_neg]
      rw [hm]
      decide
    rw [hP2eq]
    exact hRHS_le
  exact Int.le_of_mul_le_mul_left hshift hP2pos


theorem step32V_residual_lower_window {d : Int}
    (hdlo : pow2 31 ≤ d) (hdhi : d < pow2 31 + pow2 17) :
    d * step32V d (step32W d (recipSeed31 d)) - pow2 60 ≤ -pow2 37 := by
  let P := pow2 32
  let z := recipSeed31 d
  let w := step32W d z
  let u := d * w
  let r3 := step32R3 d w
  let r4 := step32R4 d w
  let v := step32V d w
  let R := u - pow2 62
  let X := d * v - pow2 60
  have hPpos : 0 < P := by decide
  have hd0 : 0 ≤ d := by
    have hp : (0:Int) ≤ pow2 31 := by decide
    omega
  have hb : pow2 31 + pow2 17 < pow2 32 := by decide
  have hdP : d < P := by dsimp [P]; omega
  have hz := recipSeed31_bounds d
  have hw := step32W_bounds hd0 hdP hz.1 hz.2
  have hw0 : 0 ≤ w := hw.1
  have hwP : w < P := by dsimp [P]; exact hw.2
  have hRlow : R ≤ -pow2 51 := by
    have h := step32W_residual_lower_window hdlo hdhi
    dsimp [R, u, w, z, P] at h ⊢
    exact h
  have hRsq : pow2 102 ≤ R * R := by
    have hpos51 : (0:Int) ≤ pow2 51 := by decide
    have hle : pow2 51 ≤ -R := by omega
    have hnegR : 0 ≤ -R := by omega
    have h := Int.mul_le_mul hle hle hpos51 hnegR
    have hneg : (-R) * (-R) = R * R := by rw [Int.neg_mul_neg]
    rw [hneg] at h
    have hq : pow2 51 * pow2 51 = pow2 102 := by decide
    rwa [hq] at h
  have hu0 : 0 ≤ u := Int.mul_nonneg hd0 hw0
  have huP : u < P * P := by
    have h1 : u ≤ d * P := Int.mul_le_mul_of_nonneg_left (by omega) hd0
    have h2 : d * P < P * P := Int.mul_lt_mul_of_pos_right hdP hPpos
    exact Int.lt_of_le_of_lt h1 h2
  have hr3 := step32R3_bounds d w
  have hr4 := step32R4_bounds d w
  have hterm1_hi : u * r3 < pow2 96 := by
    have h1 : u * r3 ≤ u * P :=
      Int.mul_le_mul_of_nonneg_left (by omega) hu0
    have h2 : u * P < P * P * P := Int.mul_lt_mul_of_pos_right huP hPpos
    have h3 := Int.lt_of_le_of_lt h1 h2
    have hq : P * P * P = pow2 96 := by dsimp [P]; decide
    rwa [hq] at h3
  have hterm2_nonneg : 0 ≤ d * r4 * P :=
    Int.mul_nonneg (Int.mul_nonneg hd0 hr4.1) (Int.le_of_lt hPpos)
  have hdec := step32V_residual_decomp d w
  have hdec' : P * P * X = -(R * R) + u * r3 - d * r4 * P := by
    dsimp [P, X, u, r3, r4, v, R, w, z] at hdec ⊢
    have hneg : -(d * w - pow2 62) * (d * w - pow2 62) =
        -((d * w - pow2 62) * (d * w - pow2 62)) := by rw [Int.neg_mul]
    rw [hneg] at hdec
    exact hdec
  have hRHS_le : P * P * X ≤ -pow2 101 := by
    have hc : pow2 102 - pow2 96 ≥ pow2 101 := by decide
    rw [hdec']
    omega
  have hP2pos : 0 < P * P := Int.mul_pos hPpos hPpos
  have hshift : P * P * X ≤ P * P * (-pow2 37) := by
    have hP2eq : P * P * (-pow2 37) = -pow2 101 := by
      dsimp [P]
      have hm : (pow2 32 * pow2 32) * (-pow2 37) =
          -((pow2 32 * pow2 32) * pow2 37) := by rw [Int.mul_neg]
      rw [hm]
      decide
    rw [hP2eq]
    exact hRHS_le
  exact Int.le_of_mul_le_mul_left hshift hP2pos

theorem recipStage32_shift_no_wrap_low {d : Int}
    (hdlo : pow2 31 ≤ d) (hdhi : d < pow2 31 + pow2 17) :
    step32V d (step32W d (recipSeed31 d)) * 8 < pow2 32 := by
  have hX : d * step32V d (step32W d (recipSeed31 d)) - pow2 60 ≤ -pow2 37 :=
    step32V_residual_lower_window hdlo hdhi
  have hdv_hi : d * step32V d (step32W d (recipSeed31 d)) ≤
      pow2 60 - pow2 37 := by omega
  by_cases h : step32V d (step32W d (recipSeed31 d)) * 8 < pow2 32
  · exact h
  · have hge : pow2 32 ≤ step32V d (step32W d (recipSeed31 d)) * 8 := by omega
    have hpow : (8:Int) * pow2 29 = pow2 32 := by decide
    have hge8 : 8 * pow2 29 ≤ 8 * step32V d (step32W d (recipSeed31 d)) := by
      have hcomm : step32V d (step32W d (recipSeed31 d)) * 8 =
          8 * step32V d (step32W d (recipSeed31 d)) := by rw [Int.mul_comm]
      rw [hpow]
      rwa [hcomm] at hge
    have hvge : pow2 29 ≤ step32V d (step32W d (recipSeed31 d)) :=
      Int.le_of_mul_le_mul_left hge8 (by decide : (0:Int) < 8)
    have hprod_lo : pow2 31 * pow2 29 ≤
        d * step32V d (step32W d (recipSeed31 d)) :=
      Int.mul_le_mul hdlo hvge (by decide : (0:Int) ≤ pow2 29) (by
        have hp : (0:Int) ≤ pow2 31 := by decide
        omega)
    have hconst : pow2 31 * pow2 29 = pow2 60 := by decide
    have hpos37 : (0:Int) < pow2 37 := by decide
    omega

theorem recipStage32_shift_no_wrap {d : Int}
    (hdlo : pow2 31 ≤ d) (hdhi : d < pow2 32) :
    step32V d (step32W d (recipSeed31 d)) * 8 < pow2 32 := by
  by_cases h : d < pow2 31 + pow2 17
  · exact recipStage32_shift_no_wrap_low hdlo h
  · have hge : pow2 31 + pow2 17 ≤ d := by omega
    exact recipStage32_shift_no_wrap_high hge hdhi

/-- Exact residual bound for `recipStage32` on every normalized 32-bit
    divisor: `|d * recipStage32 d - 2^63| <= 2^50`. -/
theorem recipStage32_residual_bound_exact {d : Int}
    (hdlo : pow2 31 ≤ d) (hdhi : d < pow2 32) :
    -(pow2 50) ≤ d * recipStage32 d - pow2 63 ∧
      d * recipStage32 d - pow2 63 ≤ pow2 50 :=
  recipStage32_residual_bound_of_nowrap hdlo hdhi
    (recipStage32_shift_no_wrap hdlo hdhi)

theorem recipStage32_residual_bound_48 {d : Int}
    (hdlo : pow2 31 ≤ d) (hdhi : d < pow2 32) :
    -(pow2 48) ≤ d * recipStage32 d - pow2 63 ∧
      d * recipStage32 d - pow2 63 ≤ pow2 48 := by
  let w := step32W d (recipSeed31 d)
  let v := step32V d w
  have hV' : -pow2 45 ≤ d * v - pow2 60 ∧
      d * v - pow2 60 ≤ pow2 45 := by
    dsimp [v, w]
    exact step32V_after_seed_contract_tight hdlo hdhi
  have hbr := recipStage32_eq_step32Z hdlo hdhi
  have hz : recipStage32 d = 8 * v := by
    have hvdef : step32V d w = v := rfl
    have hprod : step32V d w * 8 = 8 * v := by
      rw [hvdef, Int.mul_comm]
    have h0 : 0 ≤ 8 * v := by
      have hvlo : -pow2 45 ≤ d * v - pow2 60 := hV'.1
      have hdpos : 0 < d := by
        have hp : (0:Int) < pow2 31 := by decide
        omega
      have hdvpos : 0 < d * v := by
        have hc : (0:Int) < pow2 60 - pow2 45 := by decide
        omega
      have hvpos : 0 < v := Int.pos_of_mul_pos_right hdvpos hdpos
      exact Int.mul_nonneg (by decide : (0:Int) ≤ 8) (Int.le_of_lt hvpos)
    have hlt : 8 * v < pow2 32 := by
      rw [Int.mul_comm]
      exact recipStage32_shift_no_wrap hdlo hdhi
    rw [hbr]
    change u32 (step32V d w * 8) = 8 * v
    rw [hprod]
    dsimp [u32]
    exact emod_nonneg_eq_self (by decide : (0:Int) < pow2 32) h0 hlt
  have hres : d * recipStage32 d - pow2 63 = 8 * (d * v - pow2 60) := by
    rw [hz, Int.mul_left_comm d 8 v]
    have hp : pow2 63 = 8 * pow2 60 := by decide
    rw [hp]
    exact (Int.mul_sub 8 (d * v) (pow2 60)).symm
  rw [hres]
  constructor
  · have hm := Int.mul_le_mul_of_nonneg_left hV'.1 (by decide : (0:Int) ≤ 8)
    have heq : 8 * (-pow2 45) = -pow2 48 := by decide
    rwa [heq] at hm
  · have hm := Int.mul_le_mul_of_nonneg_left hV'.2 (by decide : (0:Int) ≤ 8)
    have heq : 8 * pow2 45 = pow2 48 := by decide
    rwa [heq] at hm


theorem step32V_contract_1000 {d w : Int}
    (hd0 : 0 ≤ d) (hdP : d < pow2 32)
    (hw0 : 0 ≤ w) (hwP : w < pow2 32)
    (hR : -((1000 * pow2 44)) ≤ d * w - pow2 62 ∧
      d * w - pow2 62 ≤ (1000 * pow2 44)) :
    -(pow2 44) ≤ d * step32V d w - pow2 60 ∧
      d * step32V d w - pow2 60 ≤ pow2 44 := by
  let P := pow2 32
  let u := d * w
  let r3 := step32R3 d w
  let r4 := step32R4 d w
  let v := step32V d w
  let R := u - pow2 62
  let X := d * v - pow2 60
  have hPpos : 0 < P := by decide
  have hP2 : P * P = pow2 64 := by dsimp [P]; decide
  have hR' : -(1000 * pow2 44) ≤ R ∧ R ≤ (1000 * pow2 44) := by dsimp [R, u]; exact hR
  have hR0 : 0 ≤ R * R := by
    by_cases h : 0 ≤ R
    · exact Int.mul_nonneg h h
    · have hn : 0 ≤ -R := by omega
      have := Int.mul_nonneg hn hn
      rwa [Int.neg_mul_neg] at this
  have hRsq : R * R ≤ 1000000 * pow2 88 := by
    have h := sq_le_bound hR'.1 hR'.2 (by decide : (0:Int) ≤ 1000 * pow2 44)
    have hq : (1000 * pow2 44) * (1000 * pow2 44) = 1000000 * pow2 88 := by decide
    rwa [hq] at h
  have hu0 : 0 ≤ u := by
    have hc : (0:Int) ≤ pow2 62 - (1000 * pow2 44) := by decide
    omega
  have huP : u < P * P := by
    rw [hP2]
    have hc : pow2 62 + (1000 * pow2 44) < pow2 64 := by decide
    omega
  have hr3 := step32R3_bounds d w
  have hr4 := step32R4_bounds d w
  have hterm1_lo : 0 ≤ u * r3 := Int.mul_nonneg hu0 hr3.1
  have hterm1_hi : u * r3 < pow2 96 := by
    have h1 : u * r3 ≤ u * P :=
      Int.mul_le_mul_of_nonneg_left (by omega) hu0
    have h2 : u * P < P * P * P :=
      Int.mul_lt_mul_of_pos_right huP hPpos
    have h3 := Int.lt_of_le_of_lt h1 h2
    have hq : P * P * P = pow2 96 := by dsimp [P]; decide
    rwa [hq] at h3
  have hdr4_lo : 0 ≤ d * r4 := Int.mul_nonneg hd0 hr4.1
  have hterm2_lo : 0 ≤ d * r4 * P :=
    Int.mul_nonneg hdr4_lo (Int.le_of_lt hPpos)
  have hterm2_hi : d * r4 * P < pow2 96 := by
    have hdr : d * r4 < P * P := by
      have h1 : d * r4 ≤ d * P :=
        Int.mul_le_mul_of_nonneg_left (by omega) hd0
      have h2 : d * P < P * P := Int.mul_lt_mul_of_pos_right hdP hPpos
      exact Int.lt_of_le_of_lt h1 h2
    have h3 := Int.mul_lt_mul_of_pos_right hdr hPpos
    have hq : P * P * P = pow2 96 := by dsimp [P]; decide
    rwa [hq] at h3
  have hdec := step32V_residual_decomp d w
  have hdec' : P * P * X = -(R * R) + u * r3 - d * r4 * P := by
    dsimp [P, X, u, r3, r4, v, R] at hdec ⊢
    have hneg : -(d * w - pow2 62) * (d * w - pow2 62) =
        -((d * w - pow2 62) * (d * w - pow2 62)) := by
      rw [Int.neg_mul]
    rw [hneg] at hdec
    exact hdec
  have hP2pos : 0 < P * P := Int.mul_pos hPpos hPpos
  have hRHS_low : -(pow2 108) ≤ -(R * R) + u * r3 - d * r4 * P := by
    have hc : 1000000 * pow2 88 + pow2 96 ≤ pow2 108 := by decide
    omega
  have hRHS_hi : -(R * R) + u * r3 - d * r4 * P ≤ pow2 108 := by
    have hc : pow2 96 ≤ pow2 108 := by decide
    omega
  have hPlow : -(pow2 108) ≤ P * P * X := by rw [hdec']; exact hRHS_low
  have hPhigh : P * P * X ≤ pow2 108 := by rw [hdec']; exact hRHS_hi
  constructor
  · have hP44 : P * P * (-pow2 44) = -pow2 108 := by
      dsimp [P]
      have hm : (pow2 32 * pow2 32) * (-pow2 44) =
          -((pow2 32 * pow2 32) * pow2 44) := by
        rw [Int.mul_neg]
      rw [hm]
      decide
    have hm : P * P * (-pow2 44) ≤ P * P * X := by
      rw [hP44]
      exact hPlow
    exact Int.le_of_mul_le_mul_left hm hP2pos
  · have hP44 : P * P * pow2 44 = pow2 108 := by dsimp [P]; decide
    have hm : P * P * X ≤ P * P * pow2 44 := by
      rw [hP44]
      exact hPhigh
    exact Int.le_of_mul_le_mul_left hm hP2pos

theorem step32V_after_seed_contract_1000 {d : Int}
    (hdlo : pow2 31 ≤ d) (hdhi : d < pow2 32) :
    -(pow2 44) ≤ d * step32V d (step32W d (recipSeed31 d)) - pow2 60 ∧
      d * step32V d (step32W d (recipSeed31 d)) - pow2 60 ≤ pow2 44 := by
  have hd0 : 0 ≤ d := by
    have hp : (0:Int) ≤ pow2 31 := by decide
    omega
  have hz := recipSeed31_bounds d
  have hw := step32W_bounds hd0 hdhi hz.1 hz.2
  have hR := step32W_self_contract_1000 hdlo hdhi
  exact step32V_contract_1000 hd0 hdhi hw.1 hw.2 hR

/-- Analytic no-wrap theorem away from the lower endpoint: for
    `d >= 2^31 + 2^17`, the final 8x shift in `recipStage32` stays below
    `2^32`. -/
theorem recipStage32_residual_bound_47 {d : Int}
    (hdlo : pow2 31 ≤ d) (hdhi : d < pow2 32) :
    -(pow2 47) ≤ d * recipStage32 d - pow2 63 ∧
      d * recipStage32 d - pow2 63 ≤ pow2 47 := by
  let w := step32W d (recipSeed31 d)
  let v := step32V d w
  have hV' : -pow2 44 ≤ d * v - pow2 60 ∧
      d * v - pow2 60 ≤ pow2 44 := by
    dsimp [v, w]
    exact step32V_after_seed_contract_1000 hdlo hdhi
  have hbr := recipStage32_eq_step32Z hdlo hdhi
  have hz : recipStage32 d = 8 * v := by
    have hvdef : step32V d w = v := rfl
    have hprod : step32V d w * 8 = 8 * v := by
      rw [hvdef, Int.mul_comm]
    have h0 : 0 ≤ 8 * v := by
      have hvlo : -pow2 44 ≤ d * v - pow2 60 := hV'.1
      have hdpos : 0 < d := by
        have hp : (0:Int) < pow2 31 := by decide
        omega
      have hdvpos : 0 < d * v := by
        have hc : (0:Int) < pow2 60 - pow2 44 := by decide
        omega
      have hvpos : 0 < v := Int.pos_of_mul_pos_right hdvpos hdpos
      exact Int.mul_nonneg (by decide : (0:Int) ≤ 8) (Int.le_of_lt hvpos)
    have hlt : 8 * v < pow2 32 := by
      rw [Int.mul_comm]
      exact recipStage32_shift_no_wrap hdlo hdhi
    rw [hbr]
    change u32 (step32V d w * 8) = 8 * v
    rw [hprod]
    dsimp [u32]
    exact emod_nonneg_eq_self (by decide : (0:Int) < pow2 32) h0 hlt
  have hres : d * recipStage32 d - pow2 63 = 8 * (d * v - pow2 60) := by
    rw [hz, Int.mul_left_comm d 8 v]
    have hp : pow2 63 = 8 * pow2 60 := by decide
    rw [hp]
    exact (Int.mul_sub 8 (d * v) (pow2 60)).symm
  rw [hres]
  constructor
  · have hm := Int.mul_le_mul_of_nonneg_left hV'.1 (by decide : (0:Int) ≤ 8)
    have heq : 8 * (-pow2 44) = -pow2 47 := by decide
    rwa [heq] at hm
  · have hm := Int.mul_le_mul_of_nonneg_left hV'.2 (by decide : (0:Int) ≤ 8)
    have heq : 8 * pow2 44 = pow2 47 := by decide
    rwa [heq] at hm

theorem step32V_contract_15x40 {d w : Int}
    (hd0 : 0 ≤ d) (hdP : d < pow2 32)
    (hw0 : 0 ≤ w) (hwP : w < pow2 32)
    (hR : -((970 * pow2 44)) ≤ d * w - pow2 62 ∧
      d * w - pow2 62 ≤ (970 * pow2 44)) :
    -(15 * pow2 40) ≤ d * step32V d w - pow2 60 ∧
      d * step32V d w - pow2 60 ≤ 15 * pow2 40 := by
  let P := pow2 32
  let u := d * w
  let r3 := step32R3 d w
  let r4 := step32R4 d w
  let v := step32V d w
  let R := u - pow2 62
  let X := d * v - pow2 60
  have hPpos : 0 < P := by decide
  have hP2 : P * P = pow2 64 := by dsimp [P]; decide
  have hR' : -(970 * pow2 44) ≤ R ∧ R ≤ (970 * pow2 44) := by dsimp [R, u]; exact hR
  have hR0 : 0 ≤ R * R := by
    by_cases h : 0 ≤ R
    · exact Int.mul_nonneg h h
    · have hn : 0 ≤ -R := by omega
      have := Int.mul_nonneg hn hn
      rwa [Int.neg_mul_neg] at this
  have hRsq : R * R ≤ 940900 * pow2 88 := by
    have h := sq_le_bound hR'.1 hR'.2 (by decide : (0:Int) ≤ 970 * pow2 44)
    have hq : (970 * pow2 44) * (970 * pow2 44) = 940900 * pow2 88 := by decide
    rwa [hq] at h
  have hu0 : 0 ≤ u := by
    have hc : (0:Int) ≤ pow2 62 - (970 * pow2 44) := by decide
    omega
  have huP : u < P * P := by
    rw [hP2]
    have hc : pow2 62 + (970 * pow2 44) < pow2 64 := by decide
    omega
  have hr3 := step32R3_bounds d w
  have hr4 := step32R4_bounds d w
  have hterm1_lo : 0 ≤ u * r3 := Int.mul_nonneg hu0 hr3.1
  have hterm1_hi : u * r3 < pow2 96 := by
    have h1 : u * r3 ≤ u * P :=
      Int.mul_le_mul_of_nonneg_left (by omega) hu0
    have h2 : u * P < P * P * P :=
      Int.mul_lt_mul_of_pos_right huP hPpos
    have h3 := Int.lt_of_le_of_lt h1 h2
    have hq : P * P * P = pow2 96 := by dsimp [P]; decide
    rwa [hq] at h3
  have hdr4_lo : 0 ≤ d * r4 := Int.mul_nonneg hd0 hr4.1
  have hterm2_lo : 0 ≤ d * r4 * P :=
    Int.mul_nonneg hdr4_lo (Int.le_of_lt hPpos)
  have hterm2_hi : d * r4 * P < pow2 96 := by
    have hdr : d * r4 < P * P := by
      have h1 : d * r4 ≤ d * P :=
        Int.mul_le_mul_of_nonneg_left (by omega) hd0
      have h2 : d * P < P * P := Int.mul_lt_mul_of_pos_right hdP hPpos
      exact Int.lt_of_le_of_lt h1 h2
    have h3 := Int.mul_lt_mul_of_pos_right hdr hPpos
    have hq : P * P * P = pow2 96 := by dsimp [P]; decide
    rwa [hq] at h3
  have hdec := step32V_residual_decomp d w
  have hdec' : P * P * X = -(R * R) + u * r3 - d * r4 * P := by
    dsimp [P, X, u, r3, r4, v, R] at hdec ⊢
    have hneg : -(d * w - pow2 62) * (d * w - pow2 62) =
        -((d * w - pow2 62) * (d * w - pow2 62)) := by
      rw [Int.neg_mul]
    rw [hneg] at hdec
    exact hdec
  have hP2pos : 0 < P * P := Int.mul_pos hPpos hPpos
  have hRHS_low : -(15 * pow2 104) ≤ -(R * R) + u * r3 - d * r4 * P := by
    have hc : 940900 * pow2 88 + pow2 96 ≤ 15 * pow2 104 := by decide
    omega
  have hRHS_hi : -(R * R) + u * r3 - d * r4 * P ≤ 15 * pow2 104 := by
    have hc : pow2 96 ≤ 15 * pow2 104 := by decide
    omega
  have hPlow : -(15 * pow2 104) ≤ P * P * X := by rw [hdec']; exact hRHS_low
  have hPhigh : P * P * X ≤ 15 * pow2 104 := by rw [hdec']; exact hRHS_hi
  constructor
  · have hP44 : P * P * (-(15 * pow2 40)) = -(15 * pow2 104) := by
      dsimp [P]
      have hm : (pow2 32 * pow2 32) * (-(15 * pow2 40)) =
          -((pow2 32 * pow2 32) * (15 * pow2 40)) := by
        rw [Int.mul_neg]
      rw [hm]
      decide
    have hm : P * P * (-(15 * pow2 40)) ≤ P * P * X := by
      rw [hP44]
      exact hPlow
    exact Int.le_of_mul_le_mul_left hm hP2pos
  · have hP44 : P * P * (15 * pow2 40) = 15 * pow2 104 := by dsimp [P]; decide
    have hm : P * P * X ≤ P * P * (15 * pow2 40) := by
      rw [hP44]
      exact hPhigh
    exact Int.le_of_mul_le_mul_left hm hP2pos

theorem step32V_after_seed_contract_15x40 {d : Int}
    (hdlo : pow2 31 ≤ d) (hdhi : d < pow2 32) :
    -(15 * pow2 40) ≤ d * step32V d (step32W d (recipSeed31 d)) - pow2 60 ∧
      d * step32V d (step32W d (recipSeed31 d)) - pow2 60 ≤ 15 * pow2 40 := by
  have hd0 : 0 ≤ d := by
    have hp : (0:Int) ≤ pow2 31 := by decide
    omega
  have hz := recipSeed31_bounds d
  have hw := step32W_bounds hd0 hdhi hz.1 hz.2
  have hR := step32W_self_contract_970 hdlo hdhi
  exact step32V_contract_15x40 hd0 hdhi hw.1 hw.2 hR

/-- Analytic no-wrap theorem away from the lower endpoint: for
    `d >= 2^31 + 2^17`, the final 8x shift in `recipStage32` stays below
    `2^32`. -/
theorem recipStage32_residual_bound_15x43 {d : Int}
    (hdlo : pow2 31 ≤ d) (hdhi : d < pow2 32) :
    -(15 * pow2 43) ≤ d * recipStage32 d - pow2 63 ∧
      d * recipStage32 d - pow2 63 ≤ 15 * pow2 43 := by
  let w := step32W d (recipSeed31 d)
  let v := step32V d w
  have hV' : -15 * pow2 40 ≤ d * v - pow2 60 ∧
      d * v - pow2 60 ≤ 15 * pow2 40 := by
    dsimp [v, w]
    exact step32V_after_seed_contract_15x40 hdlo hdhi
  have hbr := recipStage32_eq_step32Z hdlo hdhi
  have hz : recipStage32 d = 8 * v := by
    have hvdef : step32V d w = v := rfl
    have hprod : step32V d w * 8 = 8 * v := by
      rw [hvdef, Int.mul_comm]
    have h0 : 0 ≤ 8 * v := by
      have hvlo : -15 * pow2 40 ≤ d * v - pow2 60 := hV'.1
      have hdpos : 0 < d := by
        have hp : (0:Int) < pow2 31 := by decide
        omega
      have hdvpos : 0 < d * v := by
        have hc : (0:Int) < pow2 60 - 15 * pow2 40 := by decide
        omega
      have hvpos : 0 < v := Int.pos_of_mul_pos_right hdvpos hdpos
      exact Int.mul_nonneg (by decide : (0:Int) ≤ 8) (Int.le_of_lt hvpos)
    have hlt : 8 * v < pow2 32 := by
      rw [Int.mul_comm]
      exact recipStage32_shift_no_wrap hdlo hdhi
    rw [hbr]
    change u32 (step32V d w * 8) = 8 * v
    rw [hprod]
    dsimp [u32]
    exact emod_nonneg_eq_self (by decide : (0:Int) < pow2 32) h0 hlt
  have hres : d * recipStage32 d - pow2 63 = 8 * (d * v - pow2 60) := by
    rw [hz, Int.mul_left_comm d 8 v]
    have hp : pow2 63 = 8 * pow2 60 := by decide
    rw [hp]
    exact (Int.mul_sub 8 (d * v) (pow2 60)).symm
  rw [hres]
  constructor
  · have hm := Int.mul_le_mul_of_nonneg_left hV'.1 (by decide : (0:Int) ≤ 8)
    have heq : 8 * (-15 * pow2 40) = -15 * pow2 43 := by decide
    rwa [heq] at hm
  · have hm := Int.mul_le_mul_of_nonneg_left hV'.2 (by decide : (0:Int) ≤ 8)
    have heq : 8 * (15 * pow2 40) = 15 * pow2 43 := by decide
    rwa [heq] at hm

theorem step32V_contract_13x40 {d w : Int}
    (hd0 : 0 ≤ d) (hdP : d < pow2 32)
    (hw0 : 0 ≤ w) (hwP : w < pow2 32)
    (hR : -((908 * pow2 44)) ≤ d * w - pow2 62 ∧
      d * w - pow2 62 ≤ (908 * pow2 44)) :
    -(13 * pow2 40) ≤ d * step32V d w - pow2 60 ∧
      d * step32V d w - pow2 60 ≤ 13 * pow2 40 := by
  let P := pow2 32
  let u := d * w
  let r3 := step32R3 d w
  let r4 := step32R4 d w
  let v := step32V d w
  let R := u - pow2 62
  let X := d * v - pow2 60
  have hPpos : 0 < P := by decide
  have hP2 : P * P = pow2 64 := by dsimp [P]; decide
  have hR' : -(908 * pow2 44) ≤ R ∧ R ≤ (908 * pow2 44) := by dsimp [R, u]; exact hR
  have hR0 : 0 ≤ R * R := by
    by_cases h : 0 ≤ R
    · exact Int.mul_nonneg h h
    · have hn : 0 ≤ -R := by omega
      have := Int.mul_nonneg hn hn
      rwa [Int.neg_mul_neg] at this
  have hRsq : R * R ≤ 824464 * pow2 88 := by
    have h := sq_le_bound hR'.1 hR'.2 (by decide : (0:Int) ≤ 908 * pow2 44)
    have hq : (908 * pow2 44) * (908 * pow2 44) = 824464 * pow2 88 := by decide
    rwa [hq] at h
  have hu0 : 0 ≤ u := by
    have hc : (0:Int) ≤ pow2 62 - (908 * pow2 44) := by decide
    omega
  have huP : u < P * P := by
    rw [hP2]
    have hc : pow2 62 + (908 * pow2 44) < pow2 64 := by decide
    omega
  have hr3 := step32R3_bounds d w
  have hr4 := step32R4_bounds d w
  have hterm1_lo : 0 ≤ u * r3 := Int.mul_nonneg hu0 hr3.1
  have hterm1_hi : u * r3 < pow2 96 := by
    have h1 : u * r3 ≤ u * P :=
      Int.mul_le_mul_of_nonneg_left (by omega) hu0
    have h2 : u * P < P * P * P :=
      Int.mul_lt_mul_of_pos_right huP hPpos
    have h3 := Int.lt_of_le_of_lt h1 h2
    have hq : P * P * P = pow2 96 := by dsimp [P]; decide
    rwa [hq] at h3
  have hdr4_lo : 0 ≤ d * r4 := Int.mul_nonneg hd0 hr4.1
  have hterm2_lo : 0 ≤ d * r4 * P :=
    Int.mul_nonneg hdr4_lo (Int.le_of_lt hPpos)
  have hterm2_hi : d * r4 * P < pow2 96 := by
    have hdr : d * r4 < P * P := by
      have h1 : d * r4 ≤ d * P :=
        Int.mul_le_mul_of_nonneg_left (by omega) hd0
      have h2 : d * P < P * P := Int.mul_lt_mul_of_pos_right hdP hPpos
      exact Int.lt_of_le_of_lt h1 h2
    have h3 := Int.mul_lt_mul_of_pos_right hdr hPpos
    have hq : P * P * P = pow2 96 := by dsimp [P]; decide
    rwa [hq] at h3
  have hdec := step32V_residual_decomp d w
  have hdec' : P * P * X = -(R * R) + u * r3 - d * r4 * P := by
    dsimp [P, X, u, r3, r4, v, R] at hdec ⊢
    have hneg : -(d * w - pow2 62) * (d * w - pow2 62) =
        -((d * w - pow2 62) * (d * w - pow2 62)) := by
      rw [Int.neg_mul]
    rw [hneg] at hdec
    exact hdec
  have hP2pos : 0 < P * P := Int.mul_pos hPpos hPpos
  have hRHS_low : -(13 * pow2 104) ≤ -(R * R) + u * r3 - d * r4 * P := by
    have hc : 824464 * pow2 88 + pow2 96 ≤ 13 * pow2 104 := by decide
    omega
  have hRHS_hi : -(R * R) + u * r3 - d * r4 * P ≤ 13 * pow2 104 := by
    have hc : pow2 96 ≤ 13 * pow2 104 := by decide
    omega
  have hPlow : -(13 * pow2 104) ≤ P * P * X := by rw [hdec']; exact hRHS_low
  have hPhigh : P * P * X ≤ 13 * pow2 104 := by rw [hdec']; exact hRHS_hi
  constructor
  · have hP44 : P * P * (-(13 * pow2 40)) = -(13 * pow2 104) := by
      dsimp [P]
      have hm : (pow2 32 * pow2 32) * (-(13 * pow2 40)) =
          -((pow2 32 * pow2 32) * (13 * pow2 40)) := by
        rw [Int.mul_neg]
      rw [hm]
      decide
    have hm : P * P * (-(13 * pow2 40)) ≤ P * P * X := by
      rw [hP44]
      exact hPlow
    exact Int.le_of_mul_le_mul_left hm hP2pos
  · have hP44 : P * P * (13 * pow2 40) = 13 * pow2 104 := by dsimp [P]; decide
    have hm : P * P * X ≤ P * P * (13 * pow2 40) := by
      rw [hP44]
      exact hPhigh
    exact Int.le_of_mul_le_mul_left hm hP2pos

theorem step32V_after_seed_contract_13x40 {d : Int}
    (hdlo : pow2 31 ≤ d) (hdhi : d < pow2 32) :
    -(13 * pow2 40) ≤ d * step32V d (step32W d (recipSeed31 d)) - pow2 60 ∧
      d * step32V d (step32W d (recipSeed31 d)) - pow2 60 ≤ 13 * pow2 40 := by
  have hd0 : 0 ≤ d := by
    have hp : (0:Int) ≤ pow2 31 := by decide
    omega
  have hz := recipSeed31_bounds d
  have hw := step32W_bounds hd0 hdhi hz.1 hz.2
  have hR := step32W_self_contract_908 hdlo hdhi
  exact step32V_contract_13x40 hd0 hdhi hw.1 hw.2 hR

/-- Analytic no-wrap theorem away from the lower endpoint: for
    `d >= 2^31 + 2^17`, the final 8x shift in `recipStage32` stays below
    `2^32`. -/
theorem recipStage32_residual_bound_13x43 {d : Int}
    (hdlo : pow2 31 ≤ d) (hdhi : d < pow2 32) :
    -(13 * pow2 43) ≤ d * recipStage32 d - pow2 63 ∧
      d * recipStage32 d - pow2 63 ≤ 13 * pow2 43 := by
  let w := step32W d (recipSeed31 d)
  let v := step32V d w
  have hV' : -13 * pow2 40 ≤ d * v - pow2 60 ∧
      d * v - pow2 60 ≤ 13 * pow2 40 := by
    dsimp [v, w]
    exact step32V_after_seed_contract_13x40 hdlo hdhi
  have hbr := recipStage32_eq_step32Z hdlo hdhi
  have hz : recipStage32 d = 8 * v := by
    have hvdef : step32V d w = v := rfl
    have hprod : step32V d w * 8 = 8 * v := by
      rw [hvdef, Int.mul_comm]
    have h0 : 0 ≤ 8 * v := by
      have hvlo : -13 * pow2 40 ≤ d * v - pow2 60 := hV'.1
      have hdpos : 0 < d := by
        have hp : (0:Int) < pow2 31 := by decide
        omega
      have hdvpos : 0 < d * v := by
        have hc : (0:Int) < pow2 60 - 13 * pow2 40 := by decide
        omega
      have hvpos : 0 < v := Int.pos_of_mul_pos_right hdvpos hdpos
      exact Int.mul_nonneg (by decide : (0:Int) ≤ 8) (Int.le_of_lt hvpos)
    have hlt : 8 * v < pow2 32 := by
      rw [Int.mul_comm]
      exact recipStage32_shift_no_wrap hdlo hdhi
    rw [hbr]
    change u32 (step32V d w * 8) = 8 * v
    rw [hprod]
    dsimp [u32]
    exact emod_nonneg_eq_self (by decide : (0:Int) < pow2 32) h0 hlt
  have hres : d * recipStage32 d - pow2 63 = 8 * (d * v - pow2 60) := by
    rw [hz, Int.mul_left_comm d 8 v]
    have hp : pow2 63 = 8 * pow2 60 := by decide
    rw [hp]
    exact (Int.mul_sub 8 (d * v) (pow2 60)).symm
  rw [hres]
  constructor
  · have hm := Int.mul_le_mul_of_nonneg_left hV'.1 (by decide : (0:Int) ≤ 8)
    have heq : 8 * (-13 * pow2 40) = -13 * pow2 43 := by decide
    rwa [heq] at hm
  · have hm := Int.mul_le_mul_of_nonneg_left hV'.2 (by decide : (0:Int) ≤ 8)
    have heq : 8 * (13 * pow2 40) = 13 * pow2 43 := by decide
    rwa [heq] at hm

end FixedPoint
