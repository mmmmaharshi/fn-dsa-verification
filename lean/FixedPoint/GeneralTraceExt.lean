/-
  FixedPoint/GeneralTraceExt.lean

  Extends the parameterized Safe5 frontier slightly past
  `mulQ64 Xmax Ymax <= twoRaw` to
  `mulQ64 Xmax Ymax <= twoRaw + 2^19`.
  The Newton step may then be negative by at most 2^20.  The concrete
  eight-step square-root model still maps [-2^20, 2^69] into [0, 2^70],
  and the remaining inverse-sigma and sampler stages only need that
  nonnegative input bound.
-/

import FixedPoint.GeneralTraceFrontier

namespace FixedPoint

theorem fdiv_ge_of_mul_le {z y K : Int} (hy : 0 < y)
    (h : K * y ≤ z) : K ≤ Int.fdiv z y := by
  let q := Int.fdiv z y
  let r := Int.fmod z y
  have hdec : q * y + r = z := Int.fdiv_mul_add_fmod z y
  have hr0 : 0 ≤ r := Int.fmod_nonneg_of_pos z hy
  have hrlt : r < y := Int.fmod_lt_of_pos z hy
  by_cases hq : K ≤ q
  · exact hq
  · have hqle : q ≤ K - 1 := by omega
    have h1 : q * y ≤ (K - 1) * y :=
      Int.mul_le_mul_of_nonneg_right hqle (Int.le_of_lt hy)
    have h2 : (K - 1) * y + r < K * y := by
      have he : (K - 1) * y = K * y - y := by
        rw [Int.sub_mul, Int.one_mul]
      omega
    omega

theorem mulQ64_round_ge_of_num {y r D : Int}
    (hy0 : 0 ≤ y) (hyU : y ≤ twoRaw + D)
    (hr : -D ≤ r) (hD0 : 0 ≤ D) (hD2 : D * D ≤ pow2 63) :
    -(2 * D) ≤ mulQ64 y r := by
  let N := y * r + pow2 63
  have hN : -(2 * D) * pow2 64 ≤ N := by
    have hyr : (twoRaw + D) * (-D) ≤ y * r := by
      by_cases hrn : r < 0
      · have h2 : y * r ≥ (twoRaw + D) * r := by
          have hneg : 0 ≤ -r := by omega
          have h1 : y * (-r) ≤ (twoRaw + D) * (-r) :=
            Int.mul_le_mul_of_nonneg_right hyU hneg
          have e1 : y * (-r) = -(y * r) := by grind
          have e2 : (twoRaw + D) * (-r) = -((twoRaw + D) * r) := by grind
          omega
        have hpos : 0 ≤ twoRaw + D := by
          dsimp [twoRaw]
          have hp := pow2_pos 64
          omega
        have h3 : (twoRaw + D) * r ≥ (twoRaw + D) * (-D) := by
          have := Int.mul_le_mul_of_nonneg_left hr hpos
          -- this is (twoRaw+D)*r? careful orientation
          have h' : (twoRaw + D) * (-D) ≤ (twoRaw + D) * r := this
          exact h'
        exact Int.le_trans h3 h2
      · have hr0 : 0 ≤ r := by omega
        have hprod : 0 ≤ y * r := Int.mul_nonneg hy0 hr0
        have hpos : 0 ≤ twoRaw + D := by
          dsimp [twoRaw]
          have hp := pow2_pos 64
          omega
        have hnegD : -D ≤ 0 := by omega
        have hleft : (twoRaw + D) * (-D) ≤ (twoRaw + D) * 0 :=
          Int.mul_le_mul_of_nonneg_left hnegD hpos
        rw [Int.mul_zero] at hleft
        exact Int.le_trans hleft hprod
    have hexp : (twoRaw + D) * (-D) = -(2 * D) * pow2 64 - D * D := by
      dsimp [twoRaw]
      grind
    dsimp [N]
    omega
  let q := Int.fdiv N (pow2 64)
  let rem := Int.fmod N (pow2 64)
  have hdec : q * pow2 64 + rem = N := Int.fdiv_mul_add_fmod N (pow2 64)
  have hr0 : 0 ≤ rem := Int.fmod_nonneg_of_pos N (pow2_pos 64)
  have hrlt : rem < pow2 64 := Int.fmod_lt_of_pos N (pow2_pos 64)
  have hq : -(2 * D) ≤ q := by
    by_cases hle : -(2 * D) ≤ q
    · exact hle
    · have hqle : q ≤ -(2 * D) - 1 := by omega
      have hmul : q * pow2 64 ≤ (-(2 * D) - 1) * pow2 64 :=
        Int.mul_le_mul_of_nonneg_right hqle (Int.le_of_lt (pow2_pos 64))
      have hstep : (-(2 * D) - 1) * pow2 64 + rem <
          -(2 * D) * pow2 64 := by
        have he : (-(2 * D) - 1) * pow2 64 = -(2 * D) * pow2 64 - pow2 64 := by
          rw [Int.sub_mul, Int.one_mul]
        omega
      omega
  simpa [mulQ64, mulQ, roundTiesUp, N, q] using hq


theorem fdiv_le_zero_of_nonpos {z y : Int} (hz : z ≤ 0) (hy : 0 < y) :
    Int.fdiv z y ≤ 0 := by
  let q := Int.fdiv z y
  let r := Int.fmod z y
  have hdec : q * y + r = z := Int.fdiv_mul_add_fmod z y
  have hr0 : 0 ≤ r := Int.fmod_nonneg_of_pos z hy
  have hrlt : r < y := Int.fmod_lt_of_pos z hy
  by_cases hq : q ≤ 0
  · exact hq
  · have hq1 : 1 ≤ q := by omega
    have h1 : y ≤ q * y := by
      have := Int.mul_le_mul_of_nonneg_right hq1 (Int.le_of_lt hy)
      simpa using this
    omega

theorem newtonRecipStep_bounds_ext {x y Xmax Ymax : Int}
    (hxge : pow2 64 ≤ x) (hxhi : x ≤ Xmax)
    (hy0 : 0 ≤ y) (hyhi : y ≤ Ymax) (hY0 : 0 ≤ Ymax)
    (hres : mulQ64 Xmax Ymax ≤ twoRaw + pow2 19) :
    -(pow2 20) ≤ newtonRecipStep x y ∧
      newtonRecipStep x y ≤ pow2 64 := by
  let D := pow2 19
  have hD0 : 0 ≤ D := Int.le_of_lt (pow2_pos 19)
  have hD2 : D * D ≤ pow2 63 := by
    dsimp [D]
    decide
  have hXmax0 : 0 ≤ Xmax := by
    have hp := pow2_pos 64
    omega
  have hXge64 : pow2 64 ≤ Xmax := Int.le_trans hxge hxhi
  have hYmax_le : Ymax ≤ twoRaw + D := by
    have hm := mulQ64_mono_const hY0 hXge64
    rw [mulQ64_pow2_64 Ymax] at hm
    exact Int.le_trans hm hres
  have hy_le : y ≤ twoRaw + D := Int.le_trans hyhi hYmax_le
  have hu1 : mulQ64 x y ≤ mulQ64 Xmax y := mulQ64_mono_const hy0 hxhi
  have hu2 : mulQ64 Xmax y ≤ mulQ64 Xmax Ymax :=
    mulQ64_mono_right hXmax0 hyhi
  have hu_ub : mulQ64 x y ≤ twoRaw + D :=
    Int.le_trans hu1 (Int.le_trans hu2 hres)
  have hu_lb : y ≤ mulQ64 x y := by
    have h := mulQ64_mono_const hy0 hxge
    have hx : mulQ64 (pow2 64) y = y := mulQ64_pow2_64 y
    rwa [hx] at h
  have hstep : newtonRecipStep x y = mulQ64 y (twoRaw - mulQ64 x y) := rfl
  have hr_low : -D ≤ twoRaw - mulQ64 x y := by omega
  have hlower : -(2 * D) ≤ newtonRecipStep x y := by
    rw [hstep]
    exact mulQ64_round_ge_of_num hy0 hy_le hr_low hD0 hD2
  have hupper : newtonRecipStep x y ≤ pow2 64 := by
    rw [hstep]
    by_cases hrnonneg : 0 ≤ twoRaw - mulQ64 x y
    · have hy_twoRaw : y ≤ twoRaw := by omega
      have htwoRaw65 : twoRaw = pow2 65 := by
        dsimp [twoRaw]
        rw [pow2_succ_eq 65 (by decide)]
      have hy_two : y ≤ pow2 65 := by omega
      have hrle : twoRaw - mulQ64 x y ≤ twoRaw - y := by omega
      have hmono := mulQ64_mono_right hy0 hrle
      have hbase : mulQ64 y (twoRaw - y) =
          newtonRecipStep (pow2 64) y := by
        change mulQ64 y (twoRaw - y) =
          mulQ64 y (twoRaw - mulQ64 (pow2 64) y)
        rw [mulQ64_pow2_64 y]
      have hb := newtonRecipStep_bounds_65 hy0 hy_two
      rw [hbase] at hmono
      exact Int.le_trans hmono hb.2
    · have hrle0 : twoRaw - mulQ64 x y ≤ 0 := by omega
      have hmono := mulQ64_mono_right hy0 hrle0
      have hzero : mulQ64 y 0 = 0 := mulQ64_zero_right y
      rw [hzero] at hmono
      have hp := pow2_pos 64
      omega
  have hD20 : 2 * D = pow2 20 := by
    dsimp [D]
    exact (pow2_succ_eq 20 (by decide)).symm
  constructor
  · rwa [← hD20]
  · exact hupper

theorem sqrtNewtonIter_neg_bounds (x : Int)
    (hxlo : -(pow2 20) ≤ x) (hxnp : x ≤ 0) :
    ∀ k j : Nat, k ≤ 8 → 62 + k ≤ j → j ≤ 70 →
      ∀ y : Int,
        pow2 j - (pow2 22 + 1) ≤ y → y ≤ pow2 70 →
        pow2 (j - k) - (pow2 22 + 1) ≤ sqrtNewtonIter k x y ∧
          sqrtNewtonIter k x y ≤ pow2 70 := by
  intro k
  induction k with
  | zero =>
      intro j _ _ _ y hlo hhi
      dsimp [sqrtNewtonIter]
      constructor
      · simpa using hlo
      · exact hhi
  | succ k ih =>
      intro j hk hj1 hj2 y hlo hhi
      have hk8 : k ≤ 8 := by omega
      have hj63 : 63 ≤ j := by omega
      have hBpos : 0 ≤ pow2 22 + 1 := by
        have := pow2_pos 22
        omega
      have hpowj63 : pow2 63 ≤ pow2 j := pow2_le_pow2 (by omega)
      have hpow62gtB : pow2 22 + 1 ≤ pow2 62 := by
        have hlt := pow2_lt_pow2 (by decide : 22 < 62)
        omega
      have h63 : pow2 63 = 2 * pow2 62 := pow2_succ_eq 63 (by decide)
      have hylow_pos : pow2 62 ≤ y := by omega
      have hypos : 0 < y := by
        have hp := pow2_pos 62
        omega
      have hx_nonpos : x * pow2 64 ≤ 0 := by
        have hp := pow2_pos 64
        exact Int.mul_nonpos_of_nonpos_of_nonneg hxnp (Int.le_of_lt hp)
      have hq_low : -(pow2 22) ≤ Int.fdiv (x * pow2 64) y := by
        have hmul : (-(pow2 22)) * y ≤ x * pow2 64 := by
          have hpow84 : pow2 20 * pow2 64 = pow2 84 := by
            rw [← pow2_mul_pow2 20 64]
          have hpow84' : pow2 22 * pow2 62 = pow2 84 := by
            rw [← pow2_mul_pow2 22 62]
          have hxmul : (-(pow2 20)) * pow2 64 ≤ x * pow2 64 :=
            Int.mul_le_mul_of_nonneg_right hxlo (Int.le_of_lt (pow2_pos 64))
          have hypow : pow2 84 ≤ pow2 22 * y := by
            have h := Int.mul_le_mul_of_nonneg_left hylow_pos
              (Int.le_of_lt (pow2_pos 22))
            rw [hpow84'] at h
            exact h
          have hleft : (-(pow2 20)) * pow2 64 = -(pow2 84) := by
            rw [← hpow84]
            grind
          have hright : (-(pow2 22)) * y ≤ -(pow2 84) := by
            have hn := Int.neg_le_neg hypow
            have he : (-(pow2 22)) * y = -(pow2 22 * y) := by grind
            rw [he]
            exact hn
          have hxge : -(pow2 84) ≤ x * pow2 64 := by
            rw [← hleft]
            exact hxmul
          exact Int.le_trans hright hxge
        exact fdiv_ge_of_mul_le hypos hmul
      have hq_nonpos : Int.fdiv (x * pow2 64) y ≤ 0 :=
        fdiv_le_zero_of_nonpos hx_nonpos hypos
      let C := pow2 22
      let B := pow2 22 + 1
      let y1 := sqrtNewtonStep x y
      have hy1_step : y1 = (y + Int.fdiv (x * pow2 64) y).fdiv 2 := rfl
      have hsum_low : 2 * (pow2 (j - 1) - B) ≤
          y + Int.fdiv (x * pow2 64) y := by
        have hpowj : pow2 j = 2 * pow2 (j - 1) :=
          pow2_succ_eq j (by omega)
        have hsumineq : (pow2 j - B) + (-C) ≤
            y + Int.fdiv (x * pow2 64) y :=
          Int.add_le_add hlo hq_low
        have htarget : pow2 j - (B + C) =
            2 * (pow2 (j - 1) - B) + 1 := by
          rw [hpowj]
          dsimp [B, C]
          omega
        omega
      have hsum_nonneg : 0 ≤ y + Int.fdiv (x * pow2 64) y := by
        have := hsum_low
        have hLpos : 0 ≤ pow2 (j - 1) - (pow2 22 + 1) := by
          have hpow2 : pow2 62 ≤ pow2 (j - 1) := pow2_le_pow2 (by omega)
          have hBgt := hpow62gtB
          omega
        omega
      have hy1_low : pow2 (j - 1) - (pow2 22 + 1) ≤ y1 := by
        rw [hy1_step]
        have htwo : (0 : Int) < 2 := by decide
        have hge_aux : (pow2 (j - 1) - B) * 2 ≤
            y + Int.fdiv (x * pow2 64) y := by
          simpa [Int.mul_comm] using hsum_low
        have hf := fdiv_ge_of_mul_le (z := y + Int.fdiv (x * pow2 64) y)
          (y := 2) (K := pow2 (j - 1) - B) htwo hge_aux
        simpa [y1, sqrtNewtonStep, B] using hf
      have hy1_hi : y1 ≤ pow2 70 := by
        rw [hy1_step]
        have hle_sum : y + Int.fdiv (x * pow2 64) y ≤ y := by omega
        have hmono := fdiv_le_fdiv (by decide : (0 : Int) < 2) hle_sum
        have hy1_le_y : (y + Int.fdiv (x * pow2 64) y).fdiv 2 ≤ y := by
          have hy_nonneg : 0 ≤ y := Int.le_of_lt hypos
          have hself : y.fdiv 2 ≤ y := Int.fdiv_le_self 2 hy_nonneg
          exact Int.le_trans hmono hself
        exact Int.le_trans hy1_le_y hhi
      have hstep_bounds := ih (j - 1) hk8 (by omega) (by omega) y1 hy1_low hy1_hi
      have hsubeq : j - 1 - k = j - (k + 1) := by omega
      dsimp [sqrtNewtonIter]
      constructor
      · rw [← hsubeq]
        exact hstep_bounds.1
      · exact hstep_bounds.2

theorem sqrtNewtonModel_bounds_ext {x : Int}
    (hxlo : -(pow2 20) ≤ x) (hxU : x ≤ pow2 69) :
    0 ≤ sqrtNewtonModel x ∧ sqrtNewtonModel x ≤ pow2 70 := by
  by_cases hx0 : 0 ≤ x
  · have h := sqrtNewtonModel_bounds hx0 hxU
    constructor
    · have hp := pow2_pos 62
      omega
    · exact h.2
  · have hxnp : x ≤ 0 := by omega
    have hlohi : pow2 70 - (pow2 22 + 1) ≤ pow2 70 := by
      have hp := pow2_pos 22
      omega
    have h := sqrtNewtonIter_neg_bounds x hxlo hxnp 8 70
      (by decide) (by decide) (by decide) (pow2 70) hlohi (Int.le_refl _)
    constructor
    · have hB : pow2 22 + 1 ≤ pow2 62 := by
        have hlt := pow2_lt_pow2 (by decide : 22 < 62)
        omega
      have h' : pow2 (70 - 8) - (pow2 22 + 1) ≤ sqrtNewtonModel x := by
        simpa [sqrtNewtonModel] using h.1
      have h70 : 70 - 8 = 62 := by decide
      rw [h70] at h'
      have h62 : 0 ≤ pow2 62 - (pow2 22 + 1) := by
        have hp := pow2_pos 62
        omega
      exact Int.le_trans h62 h' 
    · simpa [sqrtNewtonModel] using h.2


def n4ExtLo (F : Int) : State5 :=
  { c0 := -(pow2 20), c1 := 0, c2 := -mulQ64 3 F, c3 := -mulQ64 3 F, c4 := 0 }

def m5ExtLo (F : Int) : State5 :=
  { c0 := 0, c1 := 0, c2 := -mulQ64 3 F, c3 := -mulQ64 3 F, c4 := 0 }

theorem ext_newton_transition {F x Xmax Ymax : Int}
    (hlo : 0 ≤ mulQ64 2 F) (hhi : mulQ64 3 F ≤ Ymax)
    (hY0 : 0 ≤ Ymax)
    (hxge : pow2 64 ≤ x) (hxhi : x ≤ Xmax)
    (hres : mulQ64 Xmax Ymax ≤ twoRaw + pow2 19) :
    BoxStep (m3Lo F) (m3Hi F)
      (liftScalar (newtonRecipStep x)) (n4ExtLo F) (n4Hi F) := by
  apply BoxStep_liftScalar
  · intro y h0 h1
    have h0' : 0 ≤ y := by
      change mulQ64 2 F ≤ y at h0
      omega
    have hY : y ≤ Ymax := by
      change y ≤ mulQ64 3 F at h1
      omega
    exact newtonRecipStep_bounds_ext hxge hxhi h0' hY hY0 hres
  all_goals rfl

theorem ext_sqrt_transition (F : Int) :
    BoxStep (n4ExtLo F) (n4Hi F) (liftScalar sqrtNewtonModel)
      (m5ExtLo F) (m5Hi F) := by
  apply BoxStep_liftScalar
  · intro x h0 h1
    have hxlo : -(pow2 20) ≤ x := by
      change -(pow2 20) ≤ x at h0
      exact h0
    have hxU : x ≤ pow2 69 := by
      change x ≤ pow2 64 at h1
      have hle : pow2 64 ≤ pow2 69 := pow2_le_pow2 (by decide)
      omega
    exact sqrtNewtonModel_bounds_ext hxlo hxU
  all_goals rfl

theorem ext_invSigma_transition {F invSigma : Int}
    (hInv0 : 0 ≤ invSigma) (hInvLe : invSigma ≤ pow2 58) :
    BoxStep (m5ExtLo F) (m5Hi F)
      (liftScalar (fun v => mulQ64 v invSigma)) (m6Lo F) (m6Hi F) := by
  apply BoxStep_liftScalar
  · intro x h0 h1
    have hx0 : 0 ≤ x := by
      change 0 ≤ x at h0
      exact h0
    have hxhi : x ≤ pow2 70 := by
      change x ≤ pow2 70 at h1
      exact h1
    dsimp [m6Lo, m6Hi]
    constructor
    · exact mulQ64_nonneg hx0 hInv0
    · have h1' : mulQ64 x invSigma ≤ mulQ64 (pow2 70) invSigma :=
        mulQ64_mono_const hInv0 hxhi
      have h2' : mulQ64 (pow2 70) invSigma ≤ mulQ64 (pow2 70) (pow2 58) :=
        mulQ64_mono_right (Int.le_of_lt (pow2_pos 70)) hInvLe
      rw [mulQ64_pow2_70_58] at h2'
      exact Int.le_trans h1' h2'
  all_goals rfl

theorem ext_boxWithin (w : Nat) (hw : 96 ≤ w) {F Ymax : Int}
    (hF0 : 0 ≤ F) (hhi : mulQ64 3 F ≤ Ymax)
    (hY0 : 0 ≤ Ymax) (hYlt : Ymax < pow2 95) :
    BoxWithin w g1Lo g1Hi ∧ BoxWithin w (h2Lo F) (h2Hi F) ∧
      BoxWithin w (m3Lo F) (m3Hi F) ∧
      BoxWithin w (n4ExtLo F) (n4Hi F) ∧
      BoxWithin w (m5ExtLo F) (m5Hi F) ∧
      BoxWithin w (m6Lo F) (m6Hi F) ∧
      BoxWithin w (m7Lo F) (m7Hi F) := by
  have hlo : 0 ≤ mulQ64 2 F := mulQ64_nonneg (by decide) hF0
  have hle : mulQ64 2 F ≤ mulQ64 3 F := mulQ64_mono_const hF0 (by decide)
  have hhi0 : 0 ≤ mulQ64 3 F := by omega
  have hp20 : pow2 20 ≤ pow2 95 := pow2_le_pow2 (by decide)
  have hp56 : (0 : Int) ≤ pow2 56 := Int.le_of_lt (pow2_pos 56)
  have hp62 : (0 : Int) ≤ pow2 62 := Int.le_of_lt (pow2_pos 62)
  have hp63 : (0 : Int) ≤ pow2 63 := Int.le_of_lt (pow2_pos 63)
  have hp64 : (0 : Int) ≤ pow2 64 := Int.le_of_lt (pow2_pos 64)
  have hp70 : (0 : Int) ≤ pow2 70 := Int.le_of_lt (pow2_pos 70)
  have hp95 : (0 : Int) ≤ pow2 95 := Int.le_of_lt (pow2_pos 95)
  have h62 : pow2 62 < pow2 95 := pow2_lt_pow2 (by decide)
  have h63 : pow2 63 < pow2 95 := pow2_lt_pow2 (by decide)
  have h64 : pow2 64 + 19 < pow2 95 := by
    have h65 : pow2 64 + 19 < pow2 65 := by
      have hpow : pow2 65 = 2 * pow2 64 := pow2_succ_eq 65 (by decide)
      have hbig : (19 : Int) < pow2 64 := by decide
      omega
    have h65le : pow2 65 ≤ pow2 95 := pow2_le_pow2 (by decide)
    omega
  have h70 : pow2 70 < pow2 95 := pow2_lt_pow2 (by decide)
  have hW : pow2 95 ≤ pow2 (w - 1) := pow2_le_pow2 (by omega)
  have hWpos : 0 < pow2 (w - 1) := pow2_pos (w - 1)
  unfold BoxWithin
  dsimp [g1Lo, g1Hi, h2Lo, h2Hi, m3Lo, m3Hi, n4ExtLo, n4Hi,
    m5ExtLo, m5Hi, m6Lo, m6Hi, m7Lo, m7Hi]
  have hd0 : divQRaw 20000 = 2 := by decide
  have hd1 : divQRaw 40000 = 3 := by decide
  rw [hd0, hd1]
  omega

theorem ext_trace_safe5 {w : Nat} {F x Xmax Ymax invSigma wr wi z0 : Int}
    {s0 : State5} {b : Bool}
    (hs0 : InBox g0Lo g0Hi s0)
    (hF0 : 0 ≤ F) (hhi : mulQ64 3 F ≤ Ymax)
    (hxge : pow2 64 ≤ x) (hxhi : x ≤ Xmax)
    (hres : mulQ64 Xmax Ymax ≤ twoRaw + pow2 19)
    (hY0 : 0 ≤ Ymax) (hYlt : Ymax < pow2 95)
    (hInv0 : 0 ≤ invSigma) (hInvLe : invSigma ≤ pow2 58)
    (hwrlo : -pow2 64 ≤ wr) (hwrhi : wr ≤ pow2 64)
    (hwilo : -pow2 64 ≤ wi) (hwihi : wi ≤ pow2 64)
    (hz0lo : 0 ≤ z0) (hz0hi : z0 ≤ 18)
    (hb1 : BoxWithin w g1Lo g1Hi)
    (hb2 : BoxWithin w (h2Lo F) (h2Hi F))
    (hb3 : BoxWithin w (m3Lo F) (m3Hi F))
    (hb4 : BoxWithin w (n4ExtLo F) (n4Hi F))
    (hb5 : BoxWithin w (m5ExtLo F) (m5Hi F))
    (hb6 : BoxWithin w (m6Lo F) (m6Hi F))
    (hb7 : BoxWithin w (m7Lo F) (m7Hi F)) :
    Safe5 w s0
      (completePinnedChainSteps F x invSigma wr wi z0 b) := by
  have hs1 : InBox g1Lo g1Hi (liftScalar divQRaw s0) := g_divQ_transition s0 hs0
  have hs2 : InBox (h2Lo F) (h2Hi F)
      (liftScalar (fun v => mulQ64 v F) (liftScalar divQRaw s0)) :=
    h_mulF_transition hF0 _ hs1
  have hlo : 0 ≤ mulQ64 2 F := mulQ64_nonneg (by decide) hF0
  have hs3 : InBox (m3Lo F) (m3Hi F)
      (butterflyStep wr wi
        (liftScalar (fun v => mulQ64 v F) (liftScalar divQRaw s0))) :=
    m_butterfly_transition_any hF0 hlo hwrlo hwrhi hwilo hwihi _ hs2
  have hs4 : InBox (n4ExtLo F) (n4Hi F)
      (liftScalar (newtonRecipStep x)
        (butterflyStep wr wi
          (liftScalar (fun v => mulQ64 v F) (liftScalar divQRaw s0)))) :=
    ext_newton_transition hlo hhi hY0 hxge hxhi hres _ hs3
  have hs5 : InBox (m5ExtLo F) (m5Hi F)
      (liftScalar sqrtNewtonModel
        (liftScalar (newtonRecipStep x)
          (butterflyStep wr wi
            (liftScalar (fun v => mulQ64 v F) (liftScalar divQRaw s0))))) :=
    ext_sqrt_transition F _ hs4
  have hs6 : InBox (m6Lo F) (m6Hi F)
      (liftScalar (fun v => mulQ64 v invSigma)
        (liftScalar sqrtNewtonModel
          (liftScalar (newtonRecipStep x)
            (butterflyStep wr wi
              (liftScalar (fun v => mulQ64 v F) (liftScalar divQRaw s0)))))) :=
    ext_invSigma_transition hInv0 hInvLe _ hs5
  have hs7 : InBox (m7Lo F) (m7Hi F)
      (samplerStep z0 b
        (liftScalar (fun v => mulQ64 v invSigma)
          (liftScalar sqrtNewtonModel
            (liftScalar (newtonRecipStep x)
              (butterflyStep wr wi
                (liftScalar (fun v => mulQ64 v F) (liftScalar divQRaw s0))))))) :=
    m_sampler_transition F z0 b hz0lo hz0hi _ hs6
  let x1 := liftScalar divQRaw s0
  let x2 := liftScalar (fun v => mulQ64 v F) x1
  let x3 := butterflyStep wr wi x2
  let x4 := liftScalar (newtonRecipStep x) x3
  let x5 := liftScalar sqrtNewtonModel x4
  let x6 := liftScalar (fun v => mulQ64 v invSigma) x5
  let x7 := samplerStep z0 b x6
  have h1 : Rep5 w x1 := rep5_of_inBox hs1 hb1
  have h2 : Rep5 w x2 := rep5_of_inBox hs2 hb2
  have h3 : Rep5 w x3 := rep5_of_inBox hs3 hb3
  have h4 : Rep5 w x4 := rep5_of_inBox hs4 hb4
  have h5 : Rep5 w x5 := rep5_of_inBox hs5 hb5
  have h6 : Rep5 w x6 := rep5_of_inBox hs6 hb6
  have h7 : Rep5 w x7 := rep5_of_inBox hs7 hb7
  have H7 : Safe5 w x7 [] := Safe5.nil h7
  have H6 : Safe5 w x6 [samplerStep z0 b] := Safe5.cons h7 H7
  have H5 : Safe5 w x5 [liftScalar (fun v => mulQ64 v invSigma),
      samplerStep z0 b] := Safe5.cons h6 H6
  have H4 : Safe5 w x4 [liftScalar sqrtNewtonModel,
      liftScalar (fun v => mulQ64 v invSigma),
      samplerStep z0 b] := Safe5.cons h5 H5
  have H3 : Safe5 w x3 [liftScalar (newtonRecipStep x),
      liftScalar sqrtNewtonModel,
      liftScalar (fun v => mulQ64 v invSigma),
      samplerStep z0 b] := Safe5.cons h4 H4
  have H2 : Safe5 w x2 [butterflyStep wr wi,
      liftScalar (newtonRecipStep x),
      liftScalar sqrtNewtonModel,
      liftScalar (fun v => mulQ64 v invSigma),
      samplerStep z0 b] := Safe5.cons h3 H3
  have H1 : Safe5 w x1 [liftScalar (fun v => mulQ64 v F),
      butterflyStep wr wi,
      liftScalar (newtonRecipStep x),
      liftScalar sqrtNewtonModel,
      liftScalar (fun v => mulQ64 v invSigma),
      samplerStep z0 b] := Safe5.cons h2 H2
  exact Safe5.cons h1 H1

theorem ext_trace_safe5_96 {F x Xmax Ymax invSigma wr wi z0 : Int}
    {s0 : State5} {b : Bool}
    (hs0 : InBox g0Lo g0Hi s0)
    (hF0 : 0 ≤ F) (hhi : mulQ64 3 F ≤ Ymax)
    (hxge : pow2 64 ≤ x) (hxhi : x ≤ Xmax)
    (hres : mulQ64 Xmax Ymax ≤ twoRaw + pow2 19)
    (hY0 : 0 ≤ Ymax) (hYlt : Ymax < pow2 95)
    (hInv0 : 0 ≤ invSigma) (hInvLe : invSigma ≤ pow2 58)
    (hwrlo : -pow2 64 ≤ wr) (hwrhi : wr ≤ pow2 64)
    (hwilo : -pow2 64 ≤ wi) (hwihi : wi ≤ pow2 64)
    (hz0lo : 0 ≤ z0) (hz0hi : z0 ≤ 18) :
    Safe5 96 s0
      (completePinnedChainSteps F x invSigma wr wi z0 b) := by
  have hb := ext_boxWithin 96 (by decide) hF0 hhi hY0 hYlt
  exact ext_trace_safe5 hs0 hF0 hhi hxge hxhi hres hY0 hYlt
    hInv0 hInvLe hwrlo hwrhi hwilo hwihi hz0lo hz0hi
    hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1 hb.2.2.2.2.1 hb.2.2.2.2.2.1 hb.2.2.2.2.2.2

theorem ext_trace_safe5_128 {F x Xmax Ymax invSigma wr wi z0 : Int}
    {s0 : State5} {b : Bool}
    (hs0 : InBox g0Lo g0Hi s0)
    (hF0 : 0 ≤ F) (hhi : mulQ64 3 F ≤ Ymax)
    (hxge : pow2 64 ≤ x) (hxhi : x ≤ Xmax)
    (hres : mulQ64 Xmax Ymax ≤ twoRaw + pow2 19)
    (hY0 : 0 ≤ Ymax) (hYlt : Ymax < pow2 95)
    (hInv0 : 0 ≤ invSigma) (hInvLe : invSigma ≤ pow2 58)
    (hwrlo : -pow2 64 ≤ wr) (hwrhi : wr ≤ pow2 64)
    (hwilo : -pow2 64 ≤ wi) (hwihi : wi ≤ pow2 64)
    (hz0lo : 0 ≤ z0) (hz0hi : z0 ≤ 18) :
    Safe5 128 s0
      (completePinnedChainSteps F x invSigma wr wi z0 b) := by
  have hb := ext_boxWithin 128 (by decide) hF0 hhi hY0 hYlt
  exact ext_trace_safe5 hs0 hF0 hhi hxge hxhi hres hY0 hYlt
    hInv0 hInvLe hwrlo hwrhi hwilo hwihi hz0lo hz0hi
    hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1 hb.2.2.2.2.1 hb.2.2.2.2.2.1 hb.2.2.2.2.2.2

theorem ext_trace_width_independent {F x Xmax Ymax invSigma wr wi z0 : Int}
    {s0 : State5} {b : Bool}
    (hs0 : InBox g0Lo g0Hi s0)
    (hF0 : 0 ≤ F) (hhi : mulQ64 3 F ≤ Ymax)
    (hxge : pow2 64 ≤ x) (hxhi : x ≤ Xmax)
    (hres : mulQ64 Xmax Ymax ≤ twoRaw + pow2 19)
    (hY0 : 0 ≤ Ymax) (hYlt : Ymax < pow2 95)
    (hInv0 : 0 ≤ invSigma) (hInvLe : invSigma ≤ pow2 58)
    (hwrlo : -pow2 64 ≤ wr) (hwrhi : wr ≤ pow2 64)
    (hwilo : -pow2 64 ≤ wi) (hwihi : wi ≤ pow2 64)
    (hz0lo : 0 ≤ z0) (hz0hi : z0 ≤ 18) :
    runWrapped5 96
        (completePinnedChainSteps F x invSigma wr wi z0 b) s0 =
      runWrapped5 128
        (completePinnedChainSteps F x invSigma wr wi z0 b) s0 :=
  completePinnedChain_width_independent
    (ext_trace_safe5_96 hs0 hF0 hhi hxge hxhi hres hY0 hYlt
      hInv0 hInvLe hwrlo hwrhi hwilo hwihi hz0lo hz0hi)
    (ext_trace_safe5_128 hs0 hF0 hhi hxge hxhi hres hY0 hYlt
      hInv0 hInvLe hwrlo hwrhi hwilo hwihi hz0lo hz0hi)

theorem ext_frontier_strict_example :
    ¬ mulQ64 (pow2 64 + 1) (pow2 65) ≤ twoRaw ∧
      mulQ64 (pow2 64 + 1) (pow2 65) ≤ twoRaw + pow2 19 := by
  have h65 : pow2 65 = 2 * pow2 64 := pow2_succ_eq 65 (by decide)
  have hmul : mulQ64 (pow2 64 + 1) (pow2 65) = twoRaw + 2 := by
    rw [h65, mulQ64_mul_pow2_64 (pow2 64 + 1) 2]
    dsimp [twoRaw]
    omega
  rw [hmul]
  constructor
  · have hp := pow2_pos 64
    omega
  · have hle : (2 : Int) ≤ pow2 19 := by decide
    omega

end FixedPoint
