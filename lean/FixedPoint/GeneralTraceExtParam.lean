/-
  FixedPoint/GeneralTraceExtParam.lean

  Parameterized Safe5 extension beyond
  `mulQ64 Xmax Ymax <= twoRaw + 2^31`.
  For any D with 0 <= D <= 2^64 and 12*D + 1 <= 2^62, the Newton
  negative output is bounded below by -3*D, and the eight-step square-root
  model maps [-3*D, 2^69] into [0, 2^70].  This yields Safe5 for
  `mulQ64 Xmax Ymax <= twoRaw + D`; the concrete instance D = 2^58
  reaches `twoRaw + 2^58`.
-/

import FixedPoint.GeneralTraceExtWide

namespace FixedPoint

theorem mulQ64_round_ge_of_num_hi {y r D : Int}
    (hy0 : 0 ≤ y) (hyU : y ≤ twoRaw + D)
    (hr : -D ≤ r) (hD0 : 0 ≤ D) (hDle : D ≤ pow2 64) :
    -(3 * D) ≤ mulQ64 y r := by
  let N := y * r + pow2 63
  have hD2 : D * D ≤ D * pow2 64 := by
    have := Int.mul_le_mul_of_nonneg_left hDle hD0
    simpa [Int.mul_comm] using this
  have hN : -(3 * D) * pow2 64 ≤ N := by
    have hyr : (twoRaw + D) * (-D) ≤ y * r := by
      by_cases hrn : r < 0
      · have hneg : 0 ≤ -r := by omega
        have h1 : y * (-r) ≤ (twoRaw + D) * (-r) :=
          Int.mul_le_mul_of_nonneg_right hyU hneg
        have e1 : y * (-r) = -(y * r) := by grind
        have e2 : (twoRaw + D) * (-r) = -((twoRaw + D) * r) := by grind
        have h2 : (twoRaw + D) * r ≥ (twoRaw + D) * (-D) := by
          have hpos : 0 ≤ twoRaw + D := by
            dsimp [twoRaw]
            have hp := pow2_pos 64
            omega
          have h3 := Int.mul_le_mul_of_nonneg_left hr hpos
          exact h3
        omega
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
    have hNge : -(3 * D) * pow2 64 ≤
        -(2 * D) * pow2 64 - D * D + pow2 63 := by
      have h1 : -(2 * D) * pow2 64 - D * pow2 64 = -(3 * D) * pow2 64 := by
        grind
      have hp63 : 0 < pow2 63 := pow2_pos 63
      have h2 : -(2 * D) * pow2 64 - D * pow2 64 + pow2 63 ≤
          -(2 * D) * pow2 64 - D * D + pow2 63 := by omega
      have h3 : -(3 * D) * pow2 64 ≤
          -(2 * D) * pow2 64 - D * pow2 64 + pow2 63 := by
        rw [← h1]
        omega
      exact Int.le_trans h3 h2
    dsimp [N]
    omega
  let q := Int.fdiv N (pow2 64)
  let rem := Int.fmod N (pow2 64)
  have hdec : q * pow2 64 + rem = N := Int.fdiv_mul_add_fmod N (pow2 64)
  have hr0 : 0 ≤ rem := Int.fmod_nonneg_of_pos N (pow2_pos 64)
  have hrlt : rem < pow2 64 := Int.fmod_lt_of_pos N (pow2_pos 64)
  have hq : -(3 * D) ≤ q := by
    by_cases hle : -(3 * D) ≤ q
    · exact hle
    · have hqle : q ≤ -(3 * D) - 1 := by omega
      have hmul : q * pow2 64 ≤ (-(3 * D) - 1) * pow2 64 :=
        Int.mul_le_mul_of_nonneg_right hqle (Int.le_of_lt (pow2_pos 64))
      have hstep : (-(3 * D) - 1) * pow2 64 + rem <
          -(3 * D) * pow2 64 := by
        have he : (-(3 * D) - 1) * pow2 64 = -(3 * D) * pow2 64 - pow2 64 := by
          rw [Int.sub_mul, Int.one_mul]
        omega
      omega
  simpa [mulQ64, mulQ, roundTiesUp, N, q] using hq

theorem newtonRecipStep_bounds_param {x y Xmax Ymax D : Int}
    (hxge : pow2 64 ≤ x) (hxhi : x ≤ Xmax)
    (hy0 : 0 ≤ y) (hyhi : y ≤ Ymax) (hY0 : 0 ≤ Ymax)
    (hD0 : 0 ≤ D) (hDle : D ≤ pow2 64)
    (hres : mulQ64 Xmax Ymax ≤ twoRaw + D) :
    -(3 * D) ≤ newtonRecipStep x y ∧
      newtonRecipStep x y ≤ pow2 64 := by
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
  have hlower : -(3 * D) ≤ newtonRecipStep x y := by
    rw [hstep]
    exact mulQ64_round_ge_of_num_hi hy0 hy_le hr_low hD0 hDle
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
  exact ⟨hlower, hupper⟩


theorem sqrtNewtonIter_neg_bounds_param (x N : Int)
    (hN0 : 0 ≤ N) (hB_le : 4 * N + 1 ≤ pow2 62)
    (hxlo : -N ≤ x) (hxnp : x ≤ 0) :
    ∀ k j : Nat, k ≤ 8 → 62 + k ≤ j → j ≤ 70 →
      ∀ y : Int,
        pow2 j - (4 * N + 1) ≤ y → y ≤ pow2 70 →
        pow2 (j - k) - (4 * N + 1) ≤ sqrtNewtonIter k x y ∧
          sqrtNewtonIter k x y ≤ pow2 70 := by
  intro k
  induction k with
  | zero =>
      intro j _ _ _ y hlo hhi
      dsimp [sqrtNewtonIter]
      exact ⟨by simpa using hlo, hhi⟩
  | succ k ih =>
      intro j hk hj1 hj2 y hlo hhi
      have hk8 : k ≤ 8 := by omega
      have hj63 : 63 ≤ j := by omega
      have hBpos : 0 ≤ 4 * N + 1 := by omega
      have hpowj63 : pow2 63 ≤ pow2 j := pow2_le_pow2 (by omega)
      have hpow62gtB : 4 * N + 1 ≤ pow2 62 := hB_le
      have h63 : pow2 63 = 2 * pow2 62 := pow2_succ_eq 63 (by decide)
      have hylow_pos : pow2 62 ≤ y := by omega
      have hypos : 0 < y := by
        have hp := pow2_pos 62
        omega
      have hx_nonpos : x * pow2 64 ≤ 0 := by
        have hp := pow2_pos 64
        exact Int.mul_nonpos_of_nonpos_of_nonneg hxnp (Int.le_of_lt hp)
      have hq_low : -(4 * N) ≤ Int.fdiv (x * pow2 64) y := by
        have hmul : (-(4 * N)) * y ≤ x * pow2 64 := by
          have hpow64 : pow2 64 = 4 * pow2 62 := by
            have h63' := pow2_succ_eq 63 (by decide)
            have h64' := pow2_succ_eq 64 (by decide)
            rw [h64', h63']
            grind
          have hprod : N * pow2 64 = (4 * N) * pow2 62 := by
            rw [hpow64]
            grind
          have hypow : N * pow2 64 ≤ (4 * N) * y := by
            rw [hprod]
            exact Int.mul_le_mul_of_nonneg_left hylow_pos
              (by omega : (0 : Int) ≤ 4 * N)
          have hright : (-(4 * N)) * y ≤ -(N * pow2 64) := by
            have hn := Int.neg_le_neg hypow
            have heq : (-(4 * N)) * y = -((4 * N) * y) := by grind
            rw [heq]
            exact hn
          have hxge : -(N * pow2 64) ≤ x * pow2 64 := by
            have hx := Int.mul_le_mul_of_nonneg_right hxlo
              (Int.le_of_lt (pow2_pos 64))
            have hleft : (-N) * pow2 64 = -(N * pow2 64) := by grind
            rwa [hleft] at hx
          exact Int.le_trans hright hxge
        exact fdiv_ge_of_mul_le hypos hmul
      have hq_nonpos : Int.fdiv (x * pow2 64) y ≤ 0 :=
        fdiv_le_zero_of_nonpos hx_nonpos hypos
      let B := 4 * N + 1
      let y1 := sqrtNewtonStep x y
      have hy1_step : y1 = (y + Int.fdiv (x * pow2 64) y).fdiv 2 := rfl
      have hsum_low : 2 * (pow2 (j - 1) - B) ≤
          y + Int.fdiv (x * pow2 64) y := by
        have hpowj : pow2 j = 2 * pow2 (j - 1) :=
          pow2_succ_eq j (by omega)
        have hsumineq : (pow2 j - B) + (-(4 * N)) ≤
            y + Int.fdiv (x * pow2 64) y :=
          Int.add_le_add hlo hq_low
        have htarget : pow2 j - (B + 4 * N) =
            2 * (pow2 (j - 1) - B) + 1 := by
          rw [hpowj]
          dsimp [B]
          omega
        dsimp [B] at hsumineq htarget ⊢
        omega
      have hsum_nonneg : 0 ≤ y + Int.fdiv (x * pow2 64) y := by
        have := hsum_low
        have hLpos : 0 ≤ pow2 (j - 1) - (4 * N + 1) := by
          have hpow2 : pow2 62 ≤ pow2 (j - 1) := pow2_le_pow2 (by omega)
          omega
        omega
      have hy1_low : pow2 (j - 1) - (4 * N + 1) ≤ y1 := by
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
        have hy_nonneg : 0 ≤ y := Int.le_of_lt hypos
        have hself : y.fdiv 2 ≤ y := Int.fdiv_le_self 2 hy_nonneg
        exact Int.le_trans (Int.le_trans hmono hself) hhi
      have hstep_bounds := ih (j - 1) hk8 (by omega) (by omega) y1 hy1_low hy1_hi
      have hsubeq : j - 1 - k = j - (k + 1) := by omega
      dsimp [sqrtNewtonIter]
      constructor
      · rw [← hsubeq]
        exact hstep_bounds.1
      · exact hstep_bounds.2

theorem sqrtNewtonModel_bounds_param {x N : Int}
    (hN0 : 0 ≤ N) (hB_le : 4 * N + 1 ≤ pow2 62)
    (hxlo : -N ≤ x) (hxU : x ≤ pow2 69) :
    0 ≤ sqrtNewtonModel x ∧ sqrtNewtonModel x ≤ pow2 70 := by
  by_cases hx0 : 0 ≤ x
  · have h := sqrtNewtonModel_bounds hx0 hxU
    constructor
    · have hp := pow2_pos 62
      omega
    · exact h.2
  · have hxnp : x ≤ 0 := by omega
    have hlohi : pow2 70 - (4 * N + 1) ≤ pow2 70 := by omega
    have h := sqrtNewtonIter_neg_bounds_param x N hN0 hB_le hxlo hxnp 8 70
      (by decide) (by decide) (by decide) (pow2 70) hlohi (Int.le_refl _)
    constructor
    · have h' : pow2 (70 - 8) - (4 * N + 1) ≤ sqrtNewtonModel x := by
        simpa [sqrtNewtonModel] using h.1
      have h70 : 70 - 8 = 62 := by decide
      rw [h70] at h'
      have h62 : 0 ≤ pow2 62 - (4 * N + 1) := by omega
      exact Int.le_trans h62 h'
    · simpa [sqrtNewtonModel] using h.2


def n4ParamLo (D F : Int) : State5 :=
  { c0 := -(3 * D), c1 := 0, c2 := -mulQ64 3 F, c3 := -mulQ64 3 F, c4 := 0 }

theorem param_newton_transition {F x Xmax Ymax D : Int}
    (hlo : 0 ≤ mulQ64 2 F) (hhi : mulQ64 3 F ≤ Ymax)
    (hY0 : 0 ≤ Ymax)
    (hxge : pow2 64 ≤ x) (hxhi : x ≤ Xmax)
    (hD0 : 0 ≤ D) (hDle : D ≤ pow2 64)
    (hres : mulQ64 Xmax Ymax ≤ twoRaw + D) :
    BoxStep (m3Lo F) (m3Hi F)
      (liftScalar (newtonRecipStep x)) (n4ParamLo D F) (n4Hi F) := by
  apply BoxStep_liftScalar
  · intro y h0 h1
    have h0' : 0 ≤ y := by
      change mulQ64 2 F ≤ y at h0
      omega
    have hY : y ≤ Ymax := by
      change y ≤ mulQ64 3 F at h1
      omega
    exact newtonRecipStep_bounds_param hxge hxhi h0' hY hY0 hD0 hDle hres
  all_goals rfl

theorem param_sqrt_transition {F D : Int}
    (hD0 : 0 ≤ D) (hB_le : 4 * (3 * D) + 1 ≤ pow2 62) :
    BoxStep (n4ParamLo D F) (n4Hi F) (liftScalar sqrtNewtonModel)
      (m5ExtLo F) (m5Hi F) := by
  apply BoxStep_liftScalar
  · intro x h0 h1
    have hxlo : -(3 * D) ≤ x := by
      change -(3 * D) ≤ x at h0
      exact h0
    have hxU : x ≤ pow2 69 := by
      change x ≤ pow2 64 at h1
      have hle : pow2 64 ≤ pow2 69 := pow2_le_pow2 (by decide)
      omega
    have hN0 : 0 ≤ 3 * D := by omega
    exact sqrtNewtonModel_bounds_param hN0 hB_le hxlo hxU
  all_goals rfl

theorem param_boxWithin (w : Nat) (hw : 96 ≤ w) {F D Ymax : Int}
    (hF0 : 0 ≤ F) (hhi : mulQ64 3 F ≤ Ymax)
    (hY0 : 0 ≤ Ymax) (hYlt : Ymax < pow2 95)
    (hDle : D ≤ pow2 64) :
    BoxWithin w g1Lo g1Hi ∧ BoxWithin w (h2Lo F) (h2Hi F) ∧
      BoxWithin w (m3Lo F) (m3Hi F) ∧
      BoxWithin w (n4ParamLo D F) (n4Hi F) ∧
      BoxWithin w (m5ExtLo F) (m5Hi F) ∧
      BoxWithin w (m6Lo F) (m6Hi F) ∧
      BoxWithin w (m7Lo F) (m7Hi F) := by
  have hlo : 0 ≤ mulQ64 2 F := mulQ64_nonneg (by decide) hF0
  have hle : mulQ64 2 F ≤ mulQ64 3 F := mulQ64_mono_const hF0 (by decide)
  have hhi0 : 0 ≤ mulQ64 3 F := by omega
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
  have h3D : 3 * D ≤ pow2 95 := by
    have h3_64 : 3 * pow2 64 < pow2 95 := by decide
    have := Int.mul_le_mul_of_nonneg_left hDle (by decide : (0 : Int) ≤ 3)
    omega
  unfold BoxWithin
  dsimp [g1Lo, g1Hi, h2Lo, h2Hi, m3Lo, m3Hi, n4ParamLo, n4Hi,
    m5ExtLo, m5Hi, m6Lo, m6Hi, m7Lo, m7Hi]
  have hd0 : divQRaw 20000 = 2 := by decide
  have hd1 : divQRaw 40000 = 3 := by decide
  rw [hd0, hd1]
  omega

theorem trace_paramD_safe5 {w : Nat}
    {F x Xmax Ymax D invSigma wr wi z0 : Int}
    {s0 : State5} {b : Bool}
    (hs0 : InBox g0Lo g0Hi s0)
    (hF0 : 0 ≤ F) (hhi : mulQ64 3 F ≤ Ymax)
    (hxge : pow2 64 ≤ x) (hxhi : x ≤ Xmax)
    (hD0 : 0 ≤ D) (hDle : D ≤ pow2 64)
    (hB_le : 4 * (3 * D) + 1 ≤ pow2 62)
    (hres : mulQ64 Xmax Ymax ≤ twoRaw + D)
    (hY0 : 0 ≤ Ymax) (hYlt : Ymax < pow2 95)
    (hInv0 : 0 ≤ invSigma) (hInvLe : invSigma ≤ pow2 58)
    (hwrlo : -pow2 64 ≤ wr) (hwrhi : wr ≤ pow2 64)
    (hwilo : -pow2 64 ≤ wi) (hwihi : wi ≤ pow2 64)
    (hz0lo : 0 ≤ z0) (hz0hi : z0 ≤ 18)
    (hb1 : BoxWithin w g1Lo g1Hi)
    (hb2 : BoxWithin w (h2Lo F) (h2Hi F))
    (hb3 : BoxWithin w (m3Lo F) (m3Hi F))
    (hb4 : BoxWithin w (n4ParamLo D F) (n4Hi F))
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
  have hs4 : InBox (n4ParamLo D F) (n4Hi F)
      (liftScalar (newtonRecipStep x)
        (butterflyStep wr wi
          (liftScalar (fun v => mulQ64 v F) (liftScalar divQRaw s0)))) :=
    param_newton_transition hlo hhi hY0 hxge hxhi hD0 hDle hres _ hs3
  have hs5 : InBox (m5ExtLo F) (m5Hi F)
      (liftScalar sqrtNewtonModel
        (liftScalar (newtonRecipStep x)
          (butterflyStep wr wi
            (liftScalar (fun v => mulQ64 v F) (liftScalar divQRaw s0))))) :=
    param_sqrt_transition (F := F) (D := D) hD0 hB_le _ hs4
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

theorem D58_nonneg : (0 : Int) ≤ pow2 58 := Int.le_of_lt (pow2_pos 58)
theorem D58_le : pow2 58 ≤ pow2 64 := pow2_le_pow2 (by decide)
theorem D58_B : 4 * (3 * pow2 58) + 1 ≤ pow2 62 := by decide

theorem param58_trace_safe5 {w : Nat}
    {F x Xmax Ymax invSigma wr wi z0 : Int}
    {s0 : State5} {b : Bool}
    (hs0 : InBox g0Lo g0Hi s0)
    (hF0 : 0 ≤ F) (hhi : mulQ64 3 F ≤ Ymax)
    (hxge : pow2 64 ≤ x) (hxhi : x ≤ Xmax)
    (hres : mulQ64 Xmax Ymax ≤ twoRaw + pow2 58)
    (hY0 : 0 ≤ Ymax) (hYlt : Ymax < pow2 95)
    (hInv0 : 0 ≤ invSigma) (hInvLe : invSigma ≤ pow2 58)
    (hwrlo : -pow2 64 ≤ wr) (hwrhi : wr ≤ pow2 64)
    (hwilo : -pow2 64 ≤ wi) (hwihi : wi ≤ pow2 64)
    (hz0lo : 0 ≤ z0) (hz0hi : z0 ≤ 18)
    (hb1 : BoxWithin w g1Lo g1Hi)
    (hb2 : BoxWithin w (h2Lo F) (h2Hi F))
    (hb3 : BoxWithin w (m3Lo F) (m3Hi F))
    (hb4 : BoxWithin w (n4ParamLo (pow2 58) F) (n4Hi F))
    (hb5 : BoxWithin w (m5ExtLo F) (m5Hi F))
    (hb6 : BoxWithin w (m6Lo F) (m6Hi F))
    (hb7 : BoxWithin w (m7Lo F) (m7Hi F)) :
    Safe5 w s0
      (completePinnedChainSteps F x invSigma wr wi z0 b) :=
  trace_paramD_safe5 hs0 hF0 hhi hxge hxhi D58_nonneg D58_le D58_B hres
    hY0 hYlt hInv0 hInvLe hwrlo hwrhi hwilo hwihi hz0lo hz0hi
    hb1 hb2 hb3 hb4 hb5 hb6 hb7

theorem param58_trace_safe5_96 {F x Xmax Ymax invSigma wr wi z0 : Int}
    {s0 : State5} {b : Bool}
    (hs0 : InBox g0Lo g0Hi s0)
    (hF0 : 0 ≤ F) (hhi : mulQ64 3 F ≤ Ymax)
    (hxge : pow2 64 ≤ x) (hxhi : x ≤ Xmax)
    (hres : mulQ64 Xmax Ymax ≤ twoRaw + pow2 58)
    (hY0 : 0 ≤ Ymax) (hYlt : Ymax < pow2 95)
    (hInv0 : 0 ≤ invSigma) (hInvLe : invSigma ≤ pow2 58)
    (hwrlo : -pow2 64 ≤ wr) (hwrhi : wr ≤ pow2 64)
    (hwilo : -pow2 64 ≤ wi) (hwihi : wi ≤ pow2 64)
    (hz0lo : 0 ≤ z0) (hz0hi : z0 ≤ 18) :
    Safe5 96 s0
      (completePinnedChainSteps F x invSigma wr wi z0 b) := by
  have hb := param_boxWithin 96 (by decide) hF0 hhi hY0 hYlt D58_le
  exact param58_trace_safe5 hs0 hF0 hhi hxge hxhi hres hY0 hYlt
    hInv0 hInvLe hwrlo hwrhi hwilo hwihi hz0lo hz0hi
    hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1 hb.2.2.2.2.1 hb.2.2.2.2.2.1 hb.2.2.2.2.2.2

theorem param58_trace_safe5_128 {F x Xmax Ymax invSigma wr wi z0 : Int}
    {s0 : State5} {b : Bool}
    (hs0 : InBox g0Lo g0Hi s0)
    (hF0 : 0 ≤ F) (hhi : mulQ64 3 F ≤ Ymax)
    (hxge : pow2 64 ≤ x) (hxhi : x ≤ Xmax)
    (hres : mulQ64 Xmax Ymax ≤ twoRaw + pow2 58)
    (hY0 : 0 ≤ Ymax) (hYlt : Ymax < pow2 95)
    (hInv0 : 0 ≤ invSigma) (hInvLe : invSigma ≤ pow2 58)
    (hwrlo : -pow2 64 ≤ wr) (hwrhi : wr ≤ pow2 64)
    (hwilo : -pow2 64 ≤ wi) (hwihi : wi ≤ pow2 64)
    (hz0lo : 0 ≤ z0) (hz0hi : z0 ≤ 18) :
    Safe5 128 s0
      (completePinnedChainSteps F x invSigma wr wi z0 b) := by
  have hb := param_boxWithin 128 (by decide) hF0 hhi hY0 hYlt D58_le
  exact param58_trace_safe5 hs0 hF0 hhi hxge hxhi hres hY0 hYlt
    hInv0 hInvLe hwrlo hwrhi hwilo hwihi hz0lo hz0hi
    hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1 hb.2.2.2.2.1 hb.2.2.2.2.2.1 hb.2.2.2.2.2.2

theorem param58_trace_width_independent
    {F x Xmax Ymax invSigma wr wi z0 : Int} {s0 : State5} {b : Bool}
    (hs0 : InBox g0Lo g0Hi s0)
    (hF0 : 0 ≤ F) (hhi : mulQ64 3 F ≤ Ymax)
    (hxge : pow2 64 ≤ x) (hxhi : x ≤ Xmax)
    (hres : mulQ64 Xmax Ymax ≤ twoRaw + pow2 58)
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
    (param58_trace_safe5_96 hs0 hF0 hhi hxge hxhi hres hY0 hYlt
      hInv0 hInvLe hwrlo hwrhi hwilo hwihi hz0lo hz0hi)
    (param58_trace_safe5_128 hs0 hF0 hhi hxge hxhi hres hY0 hYlt
      hInv0 hInvLe hwrlo hwrhi hwilo hwihi hz0lo hz0hi)

theorem extParam58_strict_example :
    ¬ mulQ64 (pow2 64 + pow2 55) (pow2 65) ≤ twoRaw + pow2 31 ∧
      mulQ64 (pow2 64 + pow2 55) (pow2 65) ≤ twoRaw + pow2 58 := by
  have h65 : pow2 65 = 2 * pow2 64 := pow2_succ_eq 65 (by decide)
  have hmul : mulQ64 (pow2 64 + pow2 55) (pow2 65) =
      twoRaw + pow2 56 := by
    rw [h65, mulQ64_mul_pow2_64 (pow2 64 + pow2 55) 2]
    dsimp [twoRaw]
    have h56 : pow2 56 = 2 * pow2 55 := pow2_succ_eq 56 (by decide)
    rw [h56]
    omega
  rw [hmul]
  constructor
  · have hlt : pow2 31 < pow2 56 := pow2_lt_pow2 (by decide)
    omega
  · have hle : pow2 56 ≤ pow2 58 := pow2_le_pow2 (by decide)
    omega


-- Safe5 extension with D = 2^58 + 2^56 (beyond the D = 2^58 instance).
def Dtest : Int := pow2 58 + pow2 56
theorem Dtest_nonneg : (0 : Int) ≤ Dtest := by native_decide
theorem Dtest_le : Dtest ≤ pow2 64 := by native_decide
theorem Dtest_B : 4 * (3 * Dtest) + 1 ≤ pow2 62 := by native_decide

theorem paramDtest_trace_safe5 {w : Nat}
    {F x Xmax Ymax invSigma wr wi z0 : Int}
    {s0 : State5} {b : Bool}
    (hs0 : InBox g0Lo g0Hi s0)
    (hF0 : 0 ≤ F) (hhi : mulQ64 3 F ≤ Ymax)
    (hxge : pow2 64 ≤ x) (hxhi : x ≤ Xmax)
    (hres : mulQ64 Xmax Ymax ≤ twoRaw + Dtest)
    (hY0 : 0 ≤ Ymax) (hYlt : Ymax < pow2 95)
    (hInv0 : 0 ≤ invSigma) (hInvLe : invSigma ≤ pow2 58)
    (hwrlo : -pow2 64 ≤ wr) (hwrhi : wr ≤ pow2 64)
    (hwilo : -pow2 64 ≤ wi) (hwihi : wi ≤ pow2 64)
    (hz0lo : 0 ≤ z0) (hz0hi : z0 ≤ 18)
    (hb1 : BoxWithin w g1Lo g1Hi)
    (hb2 : BoxWithin w (h2Lo F) (h2Hi F))
    (hb3 : BoxWithin w (m3Lo F) (m3Hi F))
    (hb4 : BoxWithin w (n4ParamLo Dtest F) (n4Hi F))
    (hb5 : BoxWithin w (m5ExtLo F) (m5Hi F))
    (hb6 : BoxWithin w (m6Lo F) (m6Hi F))
    (hb7 : BoxWithin w (m7Lo F) (m7Hi F)) :
    Safe5 w s0
      (completePinnedChainSteps F x invSigma wr wi z0 b) :=
  trace_paramD_safe5 hs0 hF0 hhi hxge hxhi Dtest_nonneg Dtest_le Dtest_B hres
    hY0 hYlt hInv0 hInvLe hwrlo hwrhi hwilo hwihi hz0lo hz0hi
    hb1 hb2 hb3 hb4 hb5 hb6 hb7



end FixedPoint


namespace FixedPoint

theorem paramDtest_trace_safe5_96 {F x Xmax Ymax invSigma wr wi z0 : Int}
    {s0 : State5} {b : Bool}
    (hs0 : InBox g0Lo g0Hi s0)
    (hF0 : 0 ≤ F) (hhi : mulQ64 3 F ≤ Ymax)
    (hxge : pow2 64 ≤ x) (hxhi : x ≤ Xmax)
    (hres : mulQ64 Xmax Ymax ≤ twoRaw + Dtest)
    (hY0 : 0 ≤ Ymax) (hYlt : Ymax < pow2 95)
    (hInv0 : 0 ≤ invSigma) (hInvLe : invSigma ≤ pow2 58)
    (hwrlo : -pow2 64 ≤ wr) (hwrhi : wr ≤ pow2 64)
    (hwilo : -pow2 64 ≤ wi) (hwihi : wi ≤ pow2 64)
    (hz0lo : 0 ≤ z0) (hz0hi : z0 ≤ 18) :
    Safe5 96 s0
      (completePinnedChainSteps F x invSigma wr wi z0 b) := by
  have hb := param_boxWithin 96 (by decide) hF0 hhi hY0 hYlt Dtest_le
  exact paramDtest_trace_safe5 hs0 hF0 hhi hxge hxhi hres hY0 hYlt
    hInv0 hInvLe hwrlo hwrhi hwilo hwihi hz0lo hz0hi
    hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1 hb.2.2.2.2.1 hb.2.2.2.2.2.1 hb.2.2.2.2.2.2

theorem paramDtest_trace_safe5_128 {F x Xmax Ymax invSigma wr wi z0 : Int}
    {s0 : State5} {b : Bool}
    (hs0 : InBox g0Lo g0Hi s0)
    (hF0 : 0 ≤ F) (hhi : mulQ64 3 F ≤ Ymax)
    (hxge : pow2 64 ≤ x) (hxhi : x ≤ Xmax)
    (hres : mulQ64 Xmax Ymax ≤ twoRaw + Dtest)
    (hY0 : 0 ≤ Ymax) (hYlt : Ymax < pow2 95)
    (hInv0 : 0 ≤ invSigma) (hInvLe : invSigma ≤ pow2 58)
    (hwrlo : -pow2 64 ≤ wr) (hwrhi : wr ≤ pow2 64)
    (hwilo : -pow2 64 ≤ wi) (hwihi : wi ≤ pow2 64)
    (hz0lo : 0 ≤ z0) (hz0hi : z0 ≤ 18) :
    Safe5 128 s0
      (completePinnedChainSteps F x invSigma wr wi z0 b) := by
  have hb := param_boxWithin 128 (by decide) hF0 hhi hY0 hYlt Dtest_le
  exact paramDtest_trace_safe5 hs0 hF0 hhi hxge hxhi hres hY0 hYlt
    hInv0 hInvLe hwrlo hwrhi hwilo hwihi hz0lo hz0hi
    hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1 hb.2.2.2.2.1 hb.2.2.2.2.2.1 hb.2.2.2.2.2.2

theorem paramDtest_trace_width_independent
    {F x Xmax Ymax invSigma wr wi z0 : Int} {s0 : State5} {b : Bool}
    (hs0 : InBox g0Lo g0Hi s0)
    (hF0 : 0 ≤ F) (hhi : mulQ64 3 F ≤ Ymax)
    (hxge : pow2 64 ≤ x) (hxhi : x ≤ Xmax)
    (hres : mulQ64 Xmax Ymax ≤ twoRaw + Dtest)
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
    (paramDtest_trace_safe5_96 hs0 hF0 hhi hxge hxhi hres hY0 hYlt
      hInv0 hInvLe hwrlo hwrhi hwilo hwihi hz0lo hz0hi)
    (paramDtest_trace_safe5_128 hs0 hF0 hhi hxge hxhi hres hY0 hYlt
      hInv0 hInvLe hwrlo hwrhi hwilo hwihi hz0lo hz0hi)


-- Maximal integer D for the parameterized Safe5 window:
-- 4 * (3 * D) + 1 <= 2^62.
def Dmax : Int := 384307168202282325
theorem Dmax_nonneg : (0 : Int) ≤ Dmax := by native_decide
theorem Dmax_le : Dmax ≤ pow2 64 := by native_decide
theorem Dmax_B : 4 * (3 * Dmax) + 1 ≤ pow2 62 := by native_decide

theorem D_le_Dmax_of_bound {D : Int}
    (hB : 4 * (3 * D) + 1 ≤ pow2 62) : D ≤ Dmax := by
  have h62 : pow2 62 = 4611686018427387904 := by decide
  dsimp [Dmax]
  omega

theorem paramDmax_trace_safe5 {w : Nat}
    {F x Xmax Ymax invSigma wr wi z0 : Int}
    {s0 : State5} {b : Bool}
    (hs0 : InBox g0Lo g0Hi s0)
    (hF0 : 0 ≤ F) (hhi : mulQ64 3 F ≤ Ymax)
    (hxge : pow2 64 ≤ x) (hxhi : x ≤ Xmax)
    (hres : mulQ64 Xmax Ymax ≤ twoRaw + Dmax)
    (hY0 : 0 ≤ Ymax) (hYlt : Ymax < pow2 95)
    (hInv0 : 0 ≤ invSigma) (hInvLe : invSigma ≤ pow2 58)
    (hwrlo : -pow2 64 ≤ wr) (hwrhi : wr ≤ pow2 64)
    (hwilo : -pow2 64 ≤ wi) (hwihi : wi ≤ pow2 64)
    (hz0lo : 0 ≤ z0) (hz0hi : z0 ≤ 18)
    (hb1 : BoxWithin w g1Lo g1Hi)
    (hb2 : BoxWithin w (h2Lo F) (h2Hi F))
    (hb3 : BoxWithin w (m3Lo F) (m3Hi F))
    (hb4 : BoxWithin w (n4ParamLo Dmax F) (n4Hi F))
    (hb5 : BoxWithin w (m5ExtLo F) (m5Hi F))
    (hb6 : BoxWithin w (m6Lo F) (m6Hi F))
    (hb7 : BoxWithin w (m7Lo F) (m7Hi F)) :
    Safe5 w s0
      (completePinnedChainSteps F x invSigma wr wi z0 b) :=
  trace_paramD_safe5 hs0 hF0 hhi hxge hxhi Dmax_nonneg Dmax_le Dmax_B hres
    hY0 hYlt hInv0 hInvLe hwrlo hwrhi hwilo hwihi hz0lo hz0hi
    hb1 hb2 hb3 hb4 hb5 hb6 hb7

theorem paramDmax_trace_safe5_96 {F x Xmax Ymax invSigma wr wi z0 : Int}
    {s0 : State5} {b : Bool}
    (hs0 : InBox g0Lo g0Hi s0)
    (hF0 : 0 ≤ F) (hhi : mulQ64 3 F ≤ Ymax)
    (hxge : pow2 64 ≤ x) (hxhi : x ≤ Xmax)
    (hres : mulQ64 Xmax Ymax ≤ twoRaw + Dmax)
    (hY0 : 0 ≤ Ymax) (hYlt : Ymax < pow2 95)
    (hInv0 : 0 ≤ invSigma) (hInvLe : invSigma ≤ pow2 58)
    (hwrlo : -pow2 64 ≤ wr) (hwrhi : wr ≤ pow2 64)
    (hwilo : -pow2 64 ≤ wi) (hwihi : wi ≤ pow2 64)
    (hz0lo : 0 ≤ z0) (hz0hi : z0 ≤ 18) :
    Safe5 96 s0
      (completePinnedChainSteps F x invSigma wr wi z0 b) := by
  have hb := param_boxWithin 96 (by decide) hF0 hhi hY0 hYlt Dmax_le
  exact paramDmax_trace_safe5 hs0 hF0 hhi hxge hxhi hres hY0 hYlt
    hInv0 hInvLe hwrlo hwrhi hwilo hwihi hz0lo hz0hi
    hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1 hb.2.2.2.2.1 hb.2.2.2.2.2.1 hb.2.2.2.2.2.2

theorem paramDmax_trace_safe5_128 {F x Xmax Ymax invSigma wr wi z0 : Int}
    {s0 : State5} {b : Bool}
    (hs0 : InBox g0Lo g0Hi s0)
    (hF0 : 0 ≤ F) (hhi : mulQ64 3 F ≤ Ymax)
    (hxge : pow2 64 ≤ x) (hxhi : x ≤ Xmax)
    (hres : mulQ64 Xmax Ymax ≤ twoRaw + Dmax)
    (hY0 : 0 ≤ Ymax) (hYlt : Ymax < pow2 95)
    (hInv0 : 0 ≤ invSigma) (hInvLe : invSigma ≤ pow2 58)
    (hwrlo : -pow2 64 ≤ wr) (hwrhi : wr ≤ pow2 64)
    (hwilo : -pow2 64 ≤ wi) (hwihi : wi ≤ pow2 64)
    (hz0lo : 0 ≤ z0) (hz0hi : z0 ≤ 18) :
    Safe5 128 s0
      (completePinnedChainSteps F x invSigma wr wi z0 b) := by
  have hb := param_boxWithin 128 (by decide) hF0 hhi hY0 hYlt Dmax_le
  exact paramDmax_trace_safe5 hs0 hF0 hhi hxge hxhi hres hY0 hYlt
    hInv0 hInvLe hwrlo hwrhi hwilo hwihi hz0lo hz0hi
    hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1 hb.2.2.2.2.1 hb.2.2.2.2.2.1 hb.2.2.2.2.2.2

theorem paramDmax_trace_width_independent
    {F x Xmax Ymax invSigma wr wi z0 : Int} {s0 : State5} {b : Bool}
    (hs0 : InBox g0Lo g0Hi s0)
    (hF0 : 0 ≤ F) (hhi : mulQ64 3 F ≤ Ymax)
    (hxge : pow2 64 ≤ x) (hxhi : x ≤ Xmax)
    (hres : mulQ64 Xmax Ymax ≤ twoRaw + Dmax)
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
    (paramDmax_trace_safe5_96 hs0 hF0 hhi hxge hxhi hres hY0 hYlt
      hInv0 hInvLe hwrlo hwrhi hwilo hwihi hz0lo hz0hi)
    (paramDmax_trace_safe5_128 hs0 hF0 hhi hxge hxhi hres hY0 hYlt
      hInv0 hInvLe hwrlo hwrhi hwilo hwihi hz0lo hz0hi)

end FixedPoint
