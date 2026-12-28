/-
  FixedPoint/GeneralTraceExtParamWider.lean

  Scaled square-root Newton invariant with half-integer drift.  It adds
  one extra guard bit and captures the tighter accumulated drift, extending
  the Safe5 parameter window to 15*D + 2 <= 2^63.
-/

import FixedPoint.GeneralTraceExtParamWide

namespace FixedPoint


theorem two_mul_fdiv_two_ge_sub_one (z : Int) : z - 1 ≤ 2 * (z.fdiv 2) := by
  have hdec := Int.fdiv_mul_add_fmod z 2
  have hr0 := Int.fmod_nonneg_of_pos z (by decide : (0 : Int) < 2)
  have hrlt := Int.fmod_lt_of_pos z (by decide : (0 : Int) < 2)
  have hrle : z.fmod 2 ≤ 1 := by omega
  omega

theorem sqrtStep_bounds_scaled {x N y : Int} (hN0 : 0 ≤ N)
    (hxlo : -N ≤ x) (hxnp : x ≤ 0)
    {j : Nat} (hj : 1 ≤ j) {c b c' : Int}
    (hb0 : 0 ≤ b)
    (hc' : c + 2 * b ≤ 2 * c')
    (hypos : 0 < y)
    (hylo : 2 * pow2 j - c * N - 2 ≤ 2 * y)
    (hyhi : y ≤ pow2 j)
    (hneed : b * (2 * pow2 j - c * N - 2) ≥ 2 * pow2 64) :
    2 * pow2 (j - 1) - c' * N - 2 ≤ 2 * sqrtNewtonStep x y ∧
      sqrtNewtonStep x y ≤ pow2 (j - 1) := by
  have hjpos : pow2 j = 2 * pow2 (j - 1) := pow2_succ_eq j (by omega)
  let q := Int.fdiv (x * (2 ^ 64 : Nat)) y
  have hby64 : b * y ≥ pow2 64 := by
    have h1 : b * (2 * pow2 j - c * N - 2) ≤ 2 * (b * y) := by
      have h := Int.mul_le_mul_of_nonneg_left hylo hb0
      have h2 : b * (2 * y) = 2 * (b * y) := by ac_rfl
      rwa [h2] at h
    omega
  have hq_low : -(b * N) ≤ q := by
    apply fdiv_ge_of_mul_le hypos
    have hxy : (-N) * (2 ^ 64 : Nat) ≤ x * (2 ^ 64 : Nat) := by
      have h2 : (0 : Int) ≤ ((2 ^ 64 : Nat) : Int) := by decide
      exact Int.mul_le_mul_of_nonneg_right hxlo h2
    have hpow64cast : pow2 64 = ((2 ^ 64 : Nat) : Int) := by decide
    have hby64' : ((2 ^ 64 : Nat) : Int) ≤ b * y := by
      rw [← hpow64cast]; exact hby64
    have hmulN : ((2 ^ 64 : Nat) : Int) * N ≤ b * y * N :=
      Int.mul_le_mul_of_nonneg_right hby64' hN0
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
  have hz_lo : 2 * pow2 j - (c + 2 * b) * N - 2 ≤ 2 * (y + q) := by
    have hy : 2 * pow2 j - c * N - 2 ≤ 2 * y := hylo
    have hqq : -2 * (b * N) ≤ 2 * q := by omega
    have hc2 : (c + 2 * b) * N = c * N + 2 * (b * N) := by
      rw [Int.add_mul]
      ac_rfl
    rw [hc2]
    omega
  have hy1_lo : 2 * pow2 (j - 1) - c' * N - 2 ≤ 2 * sqrtNewtonStep x y := by
    have hstep : (y + q) - 1 ≤ 2 * sqrtNewtonStep x y := by
      unfold sqrtNewtonStep
      exact two_mul_fdiv_two_ge_sub_one (y + q)
    have hcN : (c + 2 * b) * N ≤ 2 * (c' * N) := by
      have h := Int.mul_le_mul_of_nonneg_right hc' hN0
      calc (c + 2 * b) * N ≤ (2 * c') * N := h
        _ = 2 * (c' * N) := by rw [Int.mul_assoc]
    have hsum_lo : pow2 j - c' * N - 1 ≤ y + q := by
      have hz := hz_lo
      omega
    have hgoal : pow2 j - c' * N - 2 ≤ 2 * sqrtNewtonStep x y := by omega
    rwa [hjpos] at hgoal
  have hy1_hi : sqrtNewtonStep x y ≤ pow2 (j - 1) := by
    unfold sqrtNewtonStep
    have hsumhi : y + q ≤ pow2 j := by omega
    have hmono := fdiv_le_fdiv (by decide : (0 : Int) < 2) hsumhi
    have hf : (pow2 j).fdiv 2 = pow2 (j - 1) := by
      rw [hjpos]
      exact Int.mul_fdiv_cancel_left (b := pow2 (j - 1)) (by decide : (2 : Int) ≠ 0)
    rw [hf] at hmono
    exact hmono
  exact ⟨hy1_lo, hy1_hi⟩

theorem sqrtNewtonIter_wider_bounds (x N : Int) (hN0 : 0 ≤ N)
    (hNmax : 5 * N + 2 ≤ pow2 63) (hxlo : -N ≤ x) (hxnp : x ≤ 0) :
    0 ≤ sqrtNewtonModel x ∧ sqrtNewtonModel x ≤ pow2 62 := by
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
  have h0lo : 2 * pow2 70 - (0 : Int) * N - 2 ≤ 2 * y0 := by dsimp [y0]; omega
  have h0hi : y0 ≤ pow2 70 := by dsimp [y0]; omega
  have s1 := sqrtStep_bounds_scaled (x := x) (N := N) (y := y0) (j := 70)
    (c := 0) (b := 1) (c' := 1) hN0 hxlo hxnp (by decide) (by decide) (by decide)
    h0pos h0lo h0hi (by rw [hp70, hp64]; omega)
  have h1lo : 2 * pow2 69 - 1 * N - 2 ≤ 2 * y1 := by simpa [y1] using s1.1
  have h1hi : y1 ≤ pow2 69 := by simpa [y1] using s1.2
  have h1pos : 0 < y1 := by rw [hp69] at h1lo; omega
  have s2 := sqrtStep_bounds_scaled (x := x) (N := N) (y := y1) (j := 69)
    (c := 1) (b := 1) (c' := 2) hN0 hxlo hxnp (by decide) (by decide) (by decide)
    h1pos h1lo h1hi (by rw [hp69, hp64]; omega)
  have h2lo : 2 * pow2 68 - 2 * N - 2 ≤ 2 * y2 := by simpa [y2] using s2.1
  have h2hi : y2 ≤ pow2 68 := by simpa [y2] using s2.2
  have h2pos : 0 < y2 := by rw [hp68] at h2lo; omega
  have s3 := sqrtStep_bounds_scaled (x := x) (N := N) (y := y2) (j := 68)
    (c := 2) (b := 1) (c' := 2) hN0 hxlo hxnp (by decide) (by decide) (by decide)
    h2pos h2lo h2hi (by rw [hp68, hp64]; omega)
  have h3lo : 2 * pow2 67 - 2 * N - 2 ≤ 2 * y3 := by simpa [y3] using s3.1
  have h3hi : y3 ≤ pow2 67 := by simpa [y3] using s3.2
  have h3pos : 0 < y3 := by rw [hp67] at h3lo; omega
  have s4 := sqrtStep_bounds_scaled (x := x) (N := N) (y := y3) (j := 67)
    (c := 2) (b := 1) (c' := 2) hN0 hxlo hxnp (by decide) (by decide) (by decide)
    h3pos h3lo h3hi (by rw [hp67, hp64]; omega)
  have h4lo : 2 * pow2 66 - 2 * N - 2 ≤ 2 * y4 := by simpa [y4] using s4.1
  have h4hi : y4 ≤ pow2 66 := by simpa [y4] using s4.2
  have h4pos : 0 < y4 := by rw [hp66] at h4lo; omega
  have s5 := sqrtStep_bounds_scaled (x := x) (N := N) (y := y4) (j := 66)
    (c := 2) (b := 1) (c' := 2) hN0 hxlo hxnp (by decide) (by decide) (by decide)
    h4pos h4lo h4hi (by rw [hp66, hp64]; omega)
  have h5lo : 2 * pow2 65 - 2 * N - 2 ≤ 2 * y5 := by simpa [y5] using s5.1
  have h5hi : y5 ≤ pow2 65 := by simpa [y5] using s5.2
  have h5pos : 0 < y5 := by rw [hp65] at h5lo; omega
  have s6 := sqrtStep_bounds_scaled (x := x) (N := N) (y := y5) (j := 65)
    (c := 2) (b := 1) (c' := 2) hN0 hxlo hxnp (by decide) (by decide) (by decide)
    h5pos h5lo h5hi (by rw [hp65, hp64]; omega)
  have h6lo : 2 * pow2 64 - 2 * N - 2 ≤ 2 * y6 := by simpa [y6] using s6.1
  have h6hi : y6 ≤ pow2 64 := by simpa [y6] using s6.2
  have h6pos : 0 < y6 := by rw [hp64] at h6lo; omega
  have s7 := sqrtStep_bounds_scaled (x := x) (N := N) (y := y6) (j := 64)
    (c := 2) (b := 2) (c' := 3) hN0 hxlo hxnp (by decide) (by decide) (by decide)
    h6pos h6lo h6hi (by rw [hp64]; omega)
  have h7lo : 2 * pow2 63 - 3 * N - 2 ≤ 2 * y7 := by simpa [y7] using s7.1
  have h7hi : y7 ≤ pow2 63 := by simpa [y7] using s7.2
  have h7pos : 0 < y7 := by rw [hp63] at h7lo; omega
  have s8 := sqrtStep_bounds_scaled (x := x) (N := N) (y := y7) (j := 63)
    (c := 3) (b := 3) (c' := 5) hN0 hxlo hxnp (by decide) (by decide) (by decide)
    h7pos h7lo h7hi (by rw [hp63, hp64]; omega)
  have h8lo : 2 * pow2 62 - 5 * N - 2 ≤ 2 * y8 := by simpa [y8] using s8.1
  have h8hi : y8 ≤ pow2 62 := by simpa [y8] using s8.2
  have h8pos : 0 ≤ y8 := by
    have hN63 : 5 * N + 2 ≤ 9223372036854775808 := by rw [← hp63]; exact hNmax
    have h8lo' : 2 * 4611686018427387904 - 5 * N - 2 ≤ 2 * y8 := by
      rw [hp62] at h8lo
      exact h8lo
    omega
  have hmodel : sqrtNewtonModel x = y8 := by
    dsimp [sqrtNewtonModel, sqrtNewtonIter, y0, y1, y2, y3, y4, y5, y6, y7, y8]
  rw [hmodel]
  exact ⟨h8pos, h8hi⟩


theorem sqrtNewtonModel_bounds_param_wider {x N : Int}
    (hN0 : 0 ≤ N) (hNmax : 5 * N + 2 ≤ pow2 63)
    (hxlo : -N ≤ x) (hxU : x ≤ pow2 69) :
    0 ≤ sqrtNewtonModel x ∧ sqrtNewtonModel x ≤ pow2 70 := by
  by_cases hx0 : 0 ≤ x
  · have h := sqrtNewtonModel_bounds hx0 hxU
    constructor
    · have hp := pow2_pos 62
      omega
    · exact h.2
  · have hxnp : x ≤ 0 := by omega
    have h := sqrtNewtonIter_wider_bounds x N hN0 hNmax hxlo hxnp
    constructor
    · exact h.1
    · have hle : pow2 62 ≤ pow2 70 := pow2_le_pow2 (by decide)
      omega

theorem param_sqrt_transition_wider {F D : Int}
    (hD0 : 0 ≤ D) (hB_le : 15 * D + 2 ≤ pow2 63) :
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
    have hNmax : 5 * (3 * D) + 2 ≤ pow2 63 := by omega
    exact sqrtNewtonModel_bounds_param_wider hN0 hNmax hxlo hxU
  all_goals rfl

theorem trace_paramD_safe5_wider {w : Nat}
    {F x Xmax Ymax D invSigma wr wi z0 : Int}
    {s0 : State5} {b : Bool}
    (hs0 : InBox g0Lo g0Hi s0)
    (hF0 : 0 ≤ F) (hhi : mulQ64 3 F ≤ Ymax)
    (hxge : pow2 64 ≤ x) (hxhi : x ≤ Xmax)
    (hD0 : 0 ≤ D) (hDle : D ≤ pow2 64)
    (hB_le : 15 * D + 2 ≤ pow2 63)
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
    param_sqrt_transition_wider (F := F) (D := D) hD0 hB_le _ hs4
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



-- New maximal integer D for the wider window 15 * D + 2 <= 2^63.
def Dmax15 : Int := 614891469123651720
theorem Dmax15_nonneg : (0 : Int) ≤ Dmax15 := by native_decide
theorem Dmax15_le : Dmax15 ≤ pow2 64 := by native_decide
theorem Dmax15_B : 15 * Dmax15 + 2 ≤ pow2 63 := by native_decide

theorem D_le_Dmax15_of_bound {D : Int}
    (hB : 15 * D + 2 ≤ pow2 63) : D ≤ Dmax15 := by
  have h63 : pow2 63 = 9223372036854775808 := by decide
  dsimp [Dmax15]
  omega

theorem paramDmax15_trace_safe5 {w : Nat}
    {F x Xmax Ymax invSigma wr wi z0 : Int}
    {s0 : State5} {b : Bool}
    (hs0 : InBox g0Lo g0Hi s0)
    (hF0 : 0 ≤ F) (hhi : mulQ64 3 F ≤ Ymax)
    (hxge : pow2 64 ≤ x) (hxhi : x ≤ Xmax)
    (hres : mulQ64 Xmax Ymax ≤ twoRaw + Dmax15)
    (hY0 : 0 ≤ Ymax) (hYlt : Ymax < pow2 95)
    (hInv0 : 0 ≤ invSigma) (hInvLe : invSigma ≤ pow2 58)
    (hwrlo : -pow2 64 ≤ wr) (hwrhi : wr ≤ pow2 64)
    (hwilo : -pow2 64 ≤ wi) (hwihi : wi ≤ pow2 64)
    (hz0lo : 0 ≤ z0) (hz0hi : z0 ≤ 18)
    (hb1 : BoxWithin w g1Lo g1Hi)
    (hb2 : BoxWithin w (h2Lo F) (h2Hi F))
    (hb3 : BoxWithin w (m3Lo F) (m3Hi F))
    (hb4 : BoxWithin w (n4ParamLo Dmax15 F) (n4Hi F))
    (hb5 : BoxWithin w (m5ExtLo F) (m5Hi F))
    (hb6 : BoxWithin w (m6Lo F) (m6Hi F))
    (hb7 : BoxWithin w (m7Lo F) (m7Hi F)) :
    Safe5 w s0
      (completePinnedChainSteps F x invSigma wr wi z0 b) :=
  trace_paramD_safe5_wider hs0 hF0 hhi hxge hxhi Dmax15_nonneg Dmax15_le Dmax15_B hres
    hY0 hYlt hInv0 hInvLe hwrlo hwrhi hwilo hwihi hz0lo hz0hi
    hb1 hb2 hb3 hb4 hb5 hb6 hb7

theorem paramDmax15_trace_safe5_96 {F x Xmax Ymax invSigma wr wi z0 : Int}
    {s0 : State5} {b : Bool}
    (hs0 : InBox g0Lo g0Hi s0)
    (hF0 : 0 ≤ F) (hhi : mulQ64 3 F ≤ Ymax)
    (hxge : pow2 64 ≤ x) (hxhi : x ≤ Xmax)
    (hres : mulQ64 Xmax Ymax ≤ twoRaw + Dmax15)
    (hY0 : 0 ≤ Ymax) (hYlt : Ymax < pow2 95)
    (hInv0 : 0 ≤ invSigma) (hInvLe : invSigma ≤ pow2 58)
    (hwrlo : -pow2 64 ≤ wr) (hwrhi : wr ≤ pow2 64)
    (hwilo : -pow2 64 ≤ wi) (hwihi : wi ≤ pow2 64)
    (hz0lo : 0 ≤ z0) (hz0hi : z0 ≤ 18) :
    Safe5 96 s0
      (completePinnedChainSteps F x invSigma wr wi z0 b) := by
  have hb := param_boxWithin 96 (by decide) hF0 hhi hY0 hYlt Dmax15_le
  exact paramDmax15_trace_safe5 hs0 hF0 hhi hxge hxhi hres hY0 hYlt
    hInv0 hInvLe hwrlo hwrhi hwilo hwihi hz0lo hz0hi
    hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1 hb.2.2.2.2.1 hb.2.2.2.2.2.1 hb.2.2.2.2.2.2

theorem paramDmax15_trace_safe5_128 {F x Xmax Ymax invSigma wr wi z0 : Int}
    {s0 : State5} {b : Bool}
    (hs0 : InBox g0Lo g0Hi s0)
    (hF0 : 0 ≤ F) (hhi : mulQ64 3 F ≤ Ymax)
    (hxge : pow2 64 ≤ x) (hxhi : x ≤ Xmax)
    (hres : mulQ64 Xmax Ymax ≤ twoRaw + Dmax15)
    (hY0 : 0 ≤ Ymax) (hYlt : Ymax < pow2 95)
    (hInv0 : 0 ≤ invSigma) (hInvLe : invSigma ≤ pow2 58)
    (hwrlo : -pow2 64 ≤ wr) (hwrhi : wr ≤ pow2 64)
    (hwilo : -pow2 64 ≤ wi) (hwihi : wi ≤ pow2 64)
    (hz0lo : 0 ≤ z0) (hz0hi : z0 ≤ 18) :
    Safe5 128 s0
      (completePinnedChainSteps F x invSigma wr wi z0 b) := by
  have hb := param_boxWithin 128 (by decide) hF0 hhi hY0 hYlt Dmax15_le
  exact paramDmax15_trace_safe5 hs0 hF0 hhi hxge hxhi hres hY0 hYlt
    hInv0 hInvLe hwrlo hwrhi hwilo hwihi hz0lo hz0hi
    hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1 hb.2.2.2.2.1 hb.2.2.2.2.2.1 hb.2.2.2.2.2.2

theorem paramDmax15_trace_width_independent
    {F x Xmax Ymax invSigma wr wi z0 : Int} {s0 : State5} {b : Bool}
    (hs0 : InBox g0Lo g0Hi s0)
    (hF0 : 0 ≤ F) (hhi : mulQ64 3 F ≤ Ymax)
    (hxge : pow2 64 ≤ x) (hxhi : x ≤ Xmax)
    (hres : mulQ64 Xmax Ymax ≤ twoRaw + Dmax15)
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
    (paramDmax15_trace_safe5_96 hs0 hF0 hhi hxge hxhi hres hY0 hYlt
      hInv0 hInvLe hwrlo hwrhi hwilo hwihi hz0lo hz0hi)
    (paramDmax15_trace_safe5_128 hs0 hF0 hhi hxge hxhi hres hY0 hYlt
      hInv0 hInvLe hwrlo hwrhi hwilo hwihi hz0lo hz0hi)

end FixedPoint
