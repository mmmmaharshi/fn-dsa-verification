/-
  FixedPoint/GeneralTraceExtParamWide.lean

  Sharper negative square-root Newton invariant: the accumulated drift is
  3*N = 9*D instead of 4*N = 12*D, extending the Safe5 parameter window to
  9*D <= 2^62.
-/

import FixedPoint.GeneralTraceExtParam

namespace FixedPoint


theorem sqrtStep_bounds_wide {x N y : Int} (hN0 : 0 ≤ N)
    (hxlo : -N ≤ x) (hxnp : x ≤ 0)
    {j : Nat} (hj : 1 ≤ j) {a b : Int}
    (ha0 : 0 ≤ a) (hab : a ≤ b) (hb0 : 0 ≤ b)
    (hypos : 0 < y) (hylo : pow2 j - a * N ≤ y) (hyhi : y ≤ pow2 j)
    (hneed : b * (pow2 j - a * N) ≥ pow2 64)
    (hpos : 0 ≤ pow2 (j - 1) - b * N) :
    pow2 (j - 1) - b * N ≤ sqrtNewtonStep x y ∧
      sqrtNewtonStep x y ≤ pow2 (j - 1) ∧
      0 ≤ sqrtNewtonStep x y := by
  have hjpos : pow2 j = 2 * pow2 (j - 1) := pow2_succ_eq j (by omega)
  let q := Int.fdiv (x * (2 ^ 64 : Nat)) y
  have hq_low : -(b * N) ≤ q := by
    apply fdiv_ge_of_mul_le hypos
    have hxy : (-N) * (2 ^ 64 : Nat) ≤ x * (2 ^ 64 : Nat) := by
      have h2 : (0 : Int) ≤ ((2 ^ 64 : Nat) : Int) := by decide
      exact Int.mul_le_mul_of_nonneg_right hxlo h2
    have hpow64 : pow2 64 = ((2 ^ 64 : Nat) : Int) := by decide
    have hby64 : ((2 ^ 64 : Nat) : Int) ≤ b * y := by
      rw [← hpow64]
      have hby' : b * (pow2 j - a * N) ≤ b * y :=
        Int.mul_le_mul_of_nonneg_left hylo hb0
      exact Int.le_trans hneed hby'
    have hmulN : ((2 ^ 64 : Nat) : Int) * N ≤ b * y * N :=
      Int.mul_le_mul_of_nonneg_right hby64 hN0
    have h1 : (-(b * N)) * y = -(b * y * N) := by
      rw [Int.neg_mul]
      congr 1
      ac_rfl
    have h2 : -(b * y * N) ≤ -(((2 ^ 64 : Nat) : Int) * N) := by omega
    have h3 : -(((2 ^ 64 : Nat) : Int) * N) = (-N) * (2 ^ 64 : Nat) := by
      rw [Int.neg_mul, Int.mul_comm N ((2 ^ 64 : Nat) : Int)]
    rw [h1]
    omega
  have hq_nonpos : q ≤ 0 := by
    have hxmul : x * (2 ^ 64 : Nat) ≤ 0 := by
      have h2 : (0 : Int) ≤ ((2 ^ 64 : Nat) : Int) := by decide
      exact Int.mul_nonpos_of_nonpos_of_nonneg hxnp h2
    exact fdiv_le_zero_of_nonpos hxmul hypos
  have hsum_lo : 2 * (pow2 (j - 1) - b * N) ≤ y + q := by
    have hyq := Int.add_le_add hylo hq_low
    have hsub : (2 : Int) * (pow2 (j - 1) - b * N) =
        pow2 j - b * N - b * N := by
      rw [Int.mul_sub, hjpos]
      have h2b : (2 : Int) * (b * N) = b * N + b * N := by omega
      rw [h2b]
      omega
    rw [hsub]
    have hle : pow2 j - (b * N) - (b * N) ≤ pow2 j - a * N + (-(b * N)) := by
      have : a * N ≤ b * N := Int.mul_le_mul_of_nonneg_right hab hN0
      omega
    exact Int.le_trans hle hyq
  have hy1_lo : pow2 (j - 1) - b * N ≤ sqrtNewtonStep x y := by
    unfold sqrtNewtonStep
    have htwo : (0 : Int) < 2 := by decide
    have h := fdiv_ge_of_mul_le (z := y + q) (y := 2)
      (K := pow2 (j - 1) - b * N) htwo ?_
    · exact h
    · have hcomm : (pow2 (j - 1) - b * N) * 2 =
          2 * (pow2 (j - 1) - b * N) := Int.mul_comm _ _
      rw [hcomm]
      exact hsum_lo
  have hy1_hi : sqrtNewtonStep x y ≤ pow2 (j - 1) := by
    unfold sqrtNewtonStep
    have hsumhi : y + q ≤ pow2 j := by omega
    have hmono := fdiv_le_fdiv (by decide : (0 : Int) < 2) hsumhi
    have hf : (pow2 j).fdiv 2 = pow2 (j - 1) := by
      rw [hjpos]
      exact Int.mul_fdiv_cancel_left (b := pow2 (j - 1)) (by decide : (2 : Int) ≠ 0)
    rw [hf] at hmono
    exact hmono
  exact ⟨hy1_lo, hy1_hi, Int.le_trans hpos hy1_lo⟩


theorem sqrtNewtonIter_wide_bounds (x N : Int) (hN0 : 0 ≤ N)
    (hNmax : 3 * N ≤ pow2 62) (hxlo : -N ≤ x) (hxnp : x ≤ 0) :
    pow2 62 - 3 * N ≤ sqrtNewtonModel x ∧
      sqrtNewtonModel x ≤ pow2 62 ∧ 0 ≤ sqrtNewtonModel x := by
  have hp62 : pow2 62 = 4611686018427387904 := by decide
  have hp63 : pow2 63 = 9223372036854775808 := by decide
  have hp64 : pow2 64 = 18446744073709551616 := by decide
  have hp65 : pow2 65 = 36893488147419103232 := by decide
  have hp66 : pow2 66 = 73786976294838206464 := by decide
  have hp67 : pow2 67 = 147573952589676412928 := by decide
  have hp68 : pow2 68 = 295147905179352825856 := by decide
  have hp69 : pow2 69 = 590295810358705651712 := by decide
  have hp70 : pow2 70 = 1180591620717411303424 := by decide
  let y0 : Int := pow2 70
  let y1 : Int := sqrtNewtonStep x y0
  let y2 : Int := sqrtNewtonStep x y1
  let y3 : Int := sqrtNewtonStep x y2
  let y4 : Int := sqrtNewtonStep x y3
  let y5 : Int := sqrtNewtonStep x y4
  let y6 : Int := sqrtNewtonStep x y5
  let y7 : Int := sqrtNewtonStep x y6
  let y8 : Int := sqrtNewtonStep x y7
  have h0pos : 0 < y0 := by dsimp [y0]; rw [hp70]; omega
  have h0lo : pow2 70 - (0 : Int) * N ≤ y0 := by dsimp [y0]; omega
  have h0hi : y0 ≤ pow2 70 := by dsimp [y0]; omega
  have s1 := sqrtStep_bounds_wide (x := x) (N := N) (y := y0) (j := 70) (a := 0) (b := 1)
    hN0 hxlo hxnp (by decide) (by decide) (by decide) (by decide) h0pos h0lo h0hi
    (by rw [hp70, hp64]; omega) (by rw [hp69]; omega)
  have h1lo : pow2 69 - 1 * N ≤ y1 := by simpa [y1] using s1.1
  have h1hi : y1 ≤ pow2 69 := by simpa [y1] using s1.2.1
  have h1pos : 0 < y1 := by rw [hp69] at h1lo; omega
  have hneed2 : 1 * (pow2 69 - 1 * N) ≥ pow2 64 := by rw [hp69, hp64]; omega
  have s2 := sqrtStep_bounds_wide (x := x) (N := N) (y := y1) (j := 69) (a := 1) (b := 1)
    hN0 hxlo hxnp (by decide) (by decide) (by decide) (by decide) h1pos h1lo h1hi
    hneed2 (by rw [hp68]; omega)
  have h2lo : pow2 68 - 1 * N ≤ y2 := by simpa [y2] using s2.1
  have h2hi : y2 ≤ pow2 68 := by simpa [y2] using s2.2.1
  have h2pos : 0 < y2 := by rw [hp68] at h2lo; omega
  have hneed3 : 1 * (pow2 68 - 1 * N) ≥ pow2 64 := by rw [hp68, hp64]; omega
  have s3 := sqrtStep_bounds_wide (x := x) (N := N) (y := y2) (j := 68) (a := 1) (b := 1)
    hN0 hxlo hxnp (by decide) (by decide) (by decide) (by decide) h2pos h2lo h2hi
    hneed3 (by rw [hp67]; omega)
  have h3lo : pow2 67 - 1 * N ≤ y3 := by simpa [y3] using s3.1
  have h3hi : y3 ≤ pow2 67 := by simpa [y3] using s3.2.1
  have h3pos : 0 < y3 := by rw [hp67] at h3lo; omega
  have hneed4 : 1 * (pow2 67 - 1 * N) ≥ pow2 64 := by rw [hp67, hp64]; omega
  have s4 := sqrtStep_bounds_wide (x := x) (N := N) (y := y3) (j := 67) (a := 1) (b := 1)
    hN0 hxlo hxnp (by decide) (by decide) (by decide) (by decide) h3pos h3lo h3hi
    hneed4 (by rw [hp66]; omega)
  have h4lo : pow2 66 - 1 * N ≤ y4 := by simpa [y4] using s4.1
  have h4hi : y4 ≤ pow2 66 := by simpa [y4] using s4.2.1
  have h4pos : 0 < y4 := by rw [hp66] at h4lo; omega
  have hneed5 : 1 * (pow2 66 - 1 * N) ≥ pow2 64 := by rw [hp66, hp64]; omega
  have s5 := sqrtStep_bounds_wide (x := x) (N := N) (y := y4) (j := 66) (a := 1) (b := 1)
    hN0 hxlo hxnp (by decide) (by decide) (by decide) (by decide) h4pos h4lo h4hi
    hneed5 (by rw [hp65]; omega)
  have h5lo : pow2 65 - 1 * N ≤ y5 := by simpa [y5] using s5.1
  have h5hi : y5 ≤ pow2 65 := by simpa [y5] using s5.2.1
  have h5pos : 0 < y5 := by rw [hp65] at h5lo; omega
  have hneed6 : 1 * (pow2 65 - 1 * N) ≥ pow2 64 := by rw [hp65, hp64]; omega
  have s6 := sqrtStep_bounds_wide (x := x) (N := N) (y := y5) (j := 65) (a := 1) (b := 1)
    hN0 hxlo hxnp (by decide) (by decide) (by decide) (by decide) h5pos h5lo h5hi
    hneed6 (by rw [hp64]; omega)
  have h6lo : pow2 64 - 1 * N ≤ y6 := by simpa [y6] using s6.1
  have h6hi : y6 ≤ pow2 64 := by simpa [y6] using s6.2.1
  have h6pos : 0 < y6 := by rw [hp64] at h6lo; omega
  have hneed7 : 2 * (pow2 64 - 1 * N) ≥ pow2 64 := by rw [hp64]; omega
  have s7 := sqrtStep_bounds_wide (x := x) (N := N) (y := y6) (j := 64) (a := 1) (b := 2)
    hN0 hxlo hxnp (by decide) (by decide) (by decide) (by decide) h6pos h6lo h6hi
    hneed7 (by rw [hp63]; omega)
  have h7lo : pow2 63 - 2 * N ≤ y7 := by simpa [y7] using s7.1
  have h7hi : y7 ≤ pow2 63 := by simpa [y7] using s7.2.1
  have h7pos : 0 < y7 := by rw [hp63] at h7lo; omega
  have hneed8 : 3 * (pow2 63 - 2 * N) ≥ pow2 64 := by rw [hp63, hp64]; omega
  have s8 := sqrtStep_bounds_wide (x := x) (N := N) (y := y7) (j := 63) (a := 2) (b := 3)
    hN0 hxlo hxnp (by decide) (by decide) (by decide) (by decide) h7pos h7lo h7hi
    hneed8 (by rw [hp62]; omega)
  have h8lo : pow2 62 - 3 * N ≤ y8 := by simpa [y8] using s8.1
  have h8hi : y8 ≤ pow2 62 := by simpa [y8] using s8.2.1
  have h8pos : 0 ≤ y8 := by simpa [y8] using s8.2.2
  have hmodel : sqrtNewtonModel x = y8 := by
    dsimp [sqrtNewtonModel, sqrtNewtonIter, y0, y1, y2, y3, y4, y5, y6, y7, y8]
  rw [hmodel]
  exact ⟨h8lo, h8hi, h8pos⟩


theorem sqrtNewtonModel_bounds_param_wide {x N : Int}
    (hN0 : 0 ≤ N) (hNmax : 3 * N ≤ pow2 62)
    (hxlo : -N ≤ x) (hxU : x ≤ pow2 69) :
    0 ≤ sqrtNewtonModel x ∧ sqrtNewtonModel x ≤ pow2 70 := by
  by_cases hx0 : 0 ≤ x
  · have h := sqrtNewtonModel_bounds hx0 hxU
    constructor
    · have hp := pow2_pos 62
      omega
    · exact h.2
  · have hxnp : x ≤ 0 := by omega
    have h := sqrtNewtonIter_wide_bounds x N hN0 hNmax hxlo hxnp
    constructor
    · exact h.2.2
    · have hle : pow2 62 ≤ pow2 70 := pow2_le_pow2 (by decide)
      omega

theorem param_sqrt_transition_wide {F D : Int}
    (hD0 : 0 ≤ D) (hB_le : 9 * D ≤ pow2 62) :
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
    have hNmax : 3 * (3 * D) ≤ pow2 62 := by omega
    exact sqrtNewtonModel_bounds_param_wide hN0 hNmax hxlo hxU
  all_goals rfl

theorem trace_paramD_safe5_wide {w : Nat}
    {F x Xmax Ymax D invSigma wr wi z0 : Int}
    {s0 : State5} {b : Bool}
    (hs0 : InBox g0Lo g0Hi s0)
    (hF0 : 0 ≤ F) (hhi : mulQ64 3 F ≤ Ymax)
    (hxge : pow2 64 ≤ x) (hxhi : x ≤ Xmax)
    (hD0 : 0 ≤ D) (hDle : D ≤ pow2 64)
    (hB_le : 9 * D ≤ pow2 62)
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
    param_sqrt_transition_wide (F := F) (D := D) hD0 hB_le _ hs4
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


-- New maximal integer D for the wider window 9 * D <= 2^62.
def Dmax9 : Int := 512409557603043100
theorem Dmax9_nonneg : (0 : Int) ≤ Dmax9 := by native_decide
theorem Dmax9_le : Dmax9 ≤ pow2 64 := by native_decide
theorem Dmax9_B : 9 * Dmax9 ≤ pow2 62 := by native_decide

theorem D_le_Dmax9_of_bound {D : Int}
    (hB : 9 * D ≤ pow2 62) : D ≤ Dmax9 := by
  have h62 : pow2 62 = 4611686018427387904 := by decide
  dsimp [Dmax9]
  omega

theorem paramDmax9_trace_safe5 {w : Nat}
    {F x Xmax Ymax invSigma wr wi z0 : Int}
    {s0 : State5} {b : Bool}
    (hs0 : InBox g0Lo g0Hi s0)
    (hF0 : 0 ≤ F) (hhi : mulQ64 3 F ≤ Ymax)
    (hxge : pow2 64 ≤ x) (hxhi : x ≤ Xmax)
    (hres : mulQ64 Xmax Ymax ≤ twoRaw + Dmax9)
    (hY0 : 0 ≤ Ymax) (hYlt : Ymax < pow2 95)
    (hInv0 : 0 ≤ invSigma) (hInvLe : invSigma ≤ pow2 58)
    (hwrlo : -pow2 64 ≤ wr) (hwrhi : wr ≤ pow2 64)
    (hwilo : -pow2 64 ≤ wi) (hwihi : wi ≤ pow2 64)
    (hz0lo : 0 ≤ z0) (hz0hi : z0 ≤ 18)
    (hb1 : BoxWithin w g1Lo g1Hi)
    (hb2 : BoxWithin w (h2Lo F) (h2Hi F))
    (hb3 : BoxWithin w (m3Lo F) (m3Hi F))
    (hb4 : BoxWithin w (n4ParamLo Dmax9 F) (n4Hi F))
    (hb5 : BoxWithin w (m5ExtLo F) (m5Hi F))
    (hb6 : BoxWithin w (m6Lo F) (m6Hi F))
    (hb7 : BoxWithin w (m7Lo F) (m7Hi F)) :
    Safe5 w s0
      (completePinnedChainSteps F x invSigma wr wi z0 b) :=
  trace_paramD_safe5_wide hs0 hF0 hhi hxge hxhi Dmax9_nonneg Dmax9_le Dmax9_B hres
    hY0 hYlt hInv0 hInvLe hwrlo hwrhi hwilo hwihi hz0lo hz0hi
    hb1 hb2 hb3 hb4 hb5 hb6 hb7

theorem paramDmax9_trace_safe5_96 {F x Xmax Ymax invSigma wr wi z0 : Int}
    {s0 : State5} {b : Bool}
    (hs0 : InBox g0Lo g0Hi s0)
    (hF0 : 0 ≤ F) (hhi : mulQ64 3 F ≤ Ymax)
    (hxge : pow2 64 ≤ x) (hxhi : x ≤ Xmax)
    (hres : mulQ64 Xmax Ymax ≤ twoRaw + Dmax9)
    (hY0 : 0 ≤ Ymax) (hYlt : Ymax < pow2 95)
    (hInv0 : 0 ≤ invSigma) (hInvLe : invSigma ≤ pow2 58)
    (hwrlo : -pow2 64 ≤ wr) (hwrhi : wr ≤ pow2 64)
    (hwilo : -pow2 64 ≤ wi) (hwihi : wi ≤ pow2 64)
    (hz0lo : 0 ≤ z0) (hz0hi : z0 ≤ 18) :
    Safe5 96 s0
      (completePinnedChainSteps F x invSigma wr wi z0 b) := by
  have hb := param_boxWithin 96 (by decide) hF0 hhi hY0 hYlt Dmax9_le
  exact paramDmax9_trace_safe5 hs0 hF0 hhi hxge hxhi hres hY0 hYlt
    hInv0 hInvLe hwrlo hwrhi hwilo hwihi hz0lo hz0hi
    hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1 hb.2.2.2.2.1 hb.2.2.2.2.2.1 hb.2.2.2.2.2.2

theorem paramDmax9_trace_safe5_128 {F x Xmax Ymax invSigma wr wi z0 : Int}
    {s0 : State5} {b : Bool}
    (hs0 : InBox g0Lo g0Hi s0)
    (hF0 : 0 ≤ F) (hhi : mulQ64 3 F ≤ Ymax)
    (hxge : pow2 64 ≤ x) (hxhi : x ≤ Xmax)
    (hres : mulQ64 Xmax Ymax ≤ twoRaw + Dmax9)
    (hY0 : 0 ≤ Ymax) (hYlt : Ymax < pow2 95)
    (hInv0 : 0 ≤ invSigma) (hInvLe : invSigma ≤ pow2 58)
    (hwrlo : -pow2 64 ≤ wr) (hwrhi : wr ≤ pow2 64)
    (hwilo : -pow2 64 ≤ wi) (hwihi : wi ≤ pow2 64)
    (hz0lo : 0 ≤ z0) (hz0hi : z0 ≤ 18) :
    Safe5 128 s0
      (completePinnedChainSteps F x invSigma wr wi z0 b) := by
  have hb := param_boxWithin 128 (by decide) hF0 hhi hY0 hYlt Dmax9_le
  exact paramDmax9_trace_safe5 hs0 hF0 hhi hxge hxhi hres hY0 hYlt
    hInv0 hInvLe hwrlo hwrhi hwilo hwihi hz0lo hz0hi
    hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1 hb.2.2.2.2.1 hb.2.2.2.2.2.1 hb.2.2.2.2.2.2

theorem paramDmax9_trace_width_independent
    {F x Xmax Ymax invSigma wr wi z0 : Int} {s0 : State5} {b : Bool}
    (hs0 : InBox g0Lo g0Hi s0)
    (hF0 : 0 ≤ F) (hhi : mulQ64 3 F ≤ Ymax)
    (hxge : pow2 64 ≤ x) (hxhi : x ≤ Xmax)
    (hres : mulQ64 Xmax Ymax ≤ twoRaw + Dmax9)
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
    (paramDmax9_trace_safe5_96 hs0 hF0 hhi hxge hxhi hres hY0 hYlt
      hInv0 hInvLe hwrlo hwrhi hwilo hwihi hz0lo hz0hi)
    (paramDmax9_trace_safe5_128 hs0 hF0 hhi hxge hxhi hres hY0 hYlt
      hInv0 hInvLe hwrlo hwrhi hwilo hwihi hz0lo hz0hi)

end FixedPoint
