/-
  FixedPoint/GeneralTraceExtParamScale12.lean

  Scale-12 square-root Newton invariant with ceil-rounded step
  coefficients.  It extends the Safe5 parameter window to
  5*D + 4 <= 2^62.
-/

import FixedPoint.GeneralTraceExtParamScale4

namespace FixedPoint


theorem ceilDiv12_lower (n : Int) :
    n ≤ 12 * ((n + 11) / 12) := by
  let K := (n + 11) / 12
  have hdec : 12 * K + (n + 11) % 12 = n + 11 := Int.mul_ediv_add_emod (n + 11) 12
  have hr0 : 0 ≤ (n + 11) % 12 := Int.emod_nonneg (n + 11) (by decide : (12 : Int) ≠ 0)
  have hrlt : (n + 11) % 12 < 12 := Int.emod_lt_of_pos (n + 11) (by decide : (0 : Int) < 12)
  omega

theorem ceilDiv12_upper {n : Int} :
    12 * ((n + 11) / 12) ≤ n + 11 := by
  let K := (n + 11) / 12
  have hdec : 12 * K + (n + 11) % 12 = n + 11 := Int.mul_ediv_add_emod (n + 11) 12
  have hr0 : 0 ≤ (n + 11) % 12 := Int.emod_nonneg (n + 11) (by decide : (12 : Int) ≠ 0)
  omega

theorem sqrtStep_bounds_scale12 {x N y : Int} (hN0 : 0 ≤ N)
    (hxlo : -N ≤ x) (hxnp : x ≤ 0)
    {j : Nat} (hj : 1 ≤ j) {c a c' : Int}
    (ha0 : 0 ≤ a)
    (hc' : c + a ≤ 2 * c')
    (hypos : 0 < y)
    (hylo : 12 * pow2 j - c * N - 23 ≤ 12 * y)
    (hyhi : y ≤ pow2 j)
    (hneed : a * (12 * pow2 j - c * N - 23) ≥ 144 * pow2 64) :
    12 * pow2 (j - 1) - c' * N - 23 ≤ 12 * sqrtNewtonStep x y ∧
      sqrtNewtonStep x y ≤ pow2 (j - 1) := by
  have hjpos : pow2 j = 2 * pow2 (j - 1) := pow2_succ_eq j (by omega)
  let K := (a * N + 11) / 12
  have hKlo : a * N ≤ 12 * K := ceilDiv12_lower (a * N)
  have hKhi : 12 * K ≤ a * N + 11 := ceilDiv12_upper
  have hay64 : a * y ≥ 12 * (pow2 64) := by
    have hpow64cast : pow2 64 = ((2 ^ 64 : Nat) : Int) := by decide
    have hmul := Int.mul_le_mul_of_nonneg_left hylo ha0
    -- a*(12y)=? hmul: a*L <= a*(12y)
    have hL : a * (12 * pow2 j - c * N - 23) ≤ 12 * (a * y) := by
      have h2 : a * (12 * y) = 12 * (a * y) := by ac_rfl
      rwa [h2] at hmul
    have hneed' : 144 * pow2 64 ≤ a * (12 * pow2 j - c * N - 23) := hneed
    have h12 : 12 * (12 * pow2 64) ≤ 12 * (a * y) := by
      rw [hpow64cast] at hneed' ⊢
      omega
    have := Int.le_of_mul_le_mul_left h12 (by decide : (0 : Int) < 12)
    rw [hpow64cast] at this
    exact this
  have hKy : N * (pow2 64) ≤ K * y := by
    have hy0 : 0 ≤ y := Int.le_of_lt hypos
    have hmul1 := Int.mul_le_mul_of_nonneg_right hKlo hy0
    -- hmul1: (a*N)*y <= (12*K)*y
    have hmul1' : N * (a * y) ≤ 12 * (K * y) := by
      have hleft : (a * N) * y = N * (a * y) := by ac_rfl
      have hright : (12 * K) * y = 12 * (K * y) := by ac_rfl
      rwa [hleft, hright] at hmul1
    have hmul2 : N * (12 * pow2 64) ≤ N * (a * y) :=
      Int.mul_le_mul_of_nonneg_left hay64 hN0
    have hmul2' : 12 * (N * pow2 64) ≤ N * (a * y) := by
      have hcomm : N * (12 * pow2 64) = 12 * (N * pow2 64) := by ac_rfl
      rwa [hcomm] at hmul2
    have h12 : 12 * (N * pow2 64) ≤ 12 * (K * y) := by omega
    exact Int.le_of_mul_le_mul_left h12 (by decide : (0 : Int) < 12)
  let q := Int.fdiv (x * (2 ^ 64 : Nat)) y
  have hq_low : -K ≤ q := by
    apply fdiv_ge_of_mul_le hypos
    have hpow64cast : pow2 64 = ((2 ^ 64 : Nat) : Int) := by decide
    have hKy' : N * ((2 ^ 64 : Nat) : Int) ≤ K * y := by
      rw [← hpow64cast]; exact hKy
    have hx2 : (-N) * (2 ^ 64 : Nat) ≤ x * (2 ^ 64 : Nat) := by
      have h2 : (0 : Int) ≤ ((2 ^ 64 : Nat) : Int) := by decide
      exact Int.mul_le_mul_of_nonneg_right hxlo h2
    have hneg : (-K) * y = -(K * y) := Int.neg_mul K y
    have hnegN : (-N) * ((2 ^ 64 : Nat) : Int) = -(N * ((2 ^ 64 : Nat) : Int)) := Int.neg_mul N _
    rw [hneg]
    omega
  have hq_nonpos : q ≤ 0 := by
    have hxmul : x * (2 ^ 64 : Nat) ≤ 0 := by
      have h2 : (0 : Int) ≤ ((2 ^ 64 : Nat) : Int) := by decide
      exact Int.mul_nonpos_of_nonpos_of_nonneg hxnp h2
    exact fdiv_le_zero_of_nonpos hxmul hypos
  have hq12 : -12 * K ≤ 12 * q := by
    have := Int.mul_le_mul_of_nonneg_left hq_low (by decide : (0 : Int) ≤ 12)
    have hleft : 12 * (-K) = -12 * K := by omega
    rwa [hleft] at this
  have hsum12 : 12 * (y + q) ≥ 12 * pow2 j - (c + a) * N - 34 := by
    have hadd := Int.add_le_add hylo hq12
    -- hylo: 12P - cN -23 <=12y, hq12:-12K <=12q
    have hca : (c + a) * N = c * N + a * N := Int.add_mul c a N
    have hsum_eq : 12 * (y + q) = 12 * y + 12 * q := Int.mul_add 12 y q
    rw [hca]
    omega
  have hstep : (y + q) - 1 ≤ 2 * sqrtNewtonStep x y := by
    unfold sqrtNewtonStep
    exact two_mul_fdiv_two_ge_sub_one (y + q)
  have hstep12 : 12 * (y + q) - 12 ≤ 24 * sqrtNewtonStep x y := by
    have := Int.mul_le_mul_of_nonneg_left hstep (by decide : (0 : Int) ≤ 12)
    -- 12*(z-1) <=12*(2y1)
    have hleft : 12 * ((y + q) - 1) = 12 * (y + q) - 12 := by omega
    have hright : 12 * (2 * sqrtNewtonStep x y) = 24 * sqrtNewtonStep x y := by ac_rfl
    rwa [hleft, hright] at this
  have hy1_lo : 12 * pow2 (j - 1) - c' * N - 23 ≤ 12 * sqrtNewtonStep x y := by
    have hcN : (c + a) * N ≤ (2 * c') * N :=
      Int.mul_le_mul_of_nonneg_right hc' hN0
    have hcN' : (2 * c') * N = 2 * (c' * N) := by ac_rfl
    have hpowj : 2 * pow2 j = 4 * pow2 (j - 1) := by rw [hjpos]; ac_rfl
    have hpowj' : pow2 j = 2 * pow2 (j - 1) := hjpos
    have hgoal2 : 2 * (12 * pow2 (j - 1) - c' * N - 23) ≤ 24 * sqrtNewtonStep x y := by
      rw [hcN'] at hcN
      omega
    omega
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

theorem sqrtNewtonIter_scale12_bounds (x N : Int) (hN0 : 0 ≤ N)
    (hNmax : 20 * N + 48 ≤ 12 * pow2 62) (hxlo : -N ≤ x) (hxnp : x ≤ 0) :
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
  have h0lo : 12 * pow2 70 - (0 : Int) * N - 23 ≤ 12 * y0 := by dsimp [y0]; omega
  have h0hi : y0 ≤ pow2 70 := by dsimp [y0]; omega
  have s1 := sqrtStep_bounds_scale12 (x := x) (N := N) (y := y0) (j := 70)
    (c := 0) (a := 1) (c' := 1) hN0 hxlo hxnp (by decide) (by decide) (by decide)
    h0pos h0lo h0hi (by rw [hp70, hp64]; omega)
  have h1lo : 12 * pow2 69 - 1 * N - 23 ≤ 12 * y1 := by simpa [y1] using s1.1
  have h1hi : y1 ≤ pow2 69 := by simpa [y1] using s1.2
  have h1pos : 0 < y1 := by rw [hp69] at h1lo; omega
  have s2 := sqrtStep_bounds_scale12 (x := x) (N := N) (y := y1) (j := 69)
    (c := 1) (a := 1) (c' := 1) hN0 hxlo hxnp (by decide) (by decide) (by decide)
    h1pos h1lo h1hi (by rw [hp69, hp64]; omega)
  have h2lo : 12 * pow2 68 - 1 * N - 23 ≤ 12 * y2 := by simpa [y2] using s2.1
  have h2hi : y2 ≤ pow2 68 := by simpa [y2] using s2.2
  have h2pos : 0 < y2 := by rw [hp68] at h2lo; omega
  have s3 := sqrtStep_bounds_scale12 (x := x) (N := N) (y := y2) (j := 68)
    (c := 1) (a := 1) (c' := 1) hN0 hxlo hxnp (by decide) (by decide) (by decide)
    h2pos h2lo h2hi (by rw [hp68, hp64]; omega)
  have h3lo : 12 * pow2 67 - 1 * N - 23 ≤ 12 * y3 := by simpa [y3] using s3.1
  have h3hi : y3 ≤ pow2 67 := by simpa [y3] using s3.2
  have h3pos : 0 < y3 := by rw [hp67] at h3lo; omega
  have s4 := sqrtStep_bounds_scale12 (x := x) (N := N) (y := y3) (j := 67)
    (c := 1) (a := 2) (c' := 2) hN0 hxlo hxnp (by decide) (by decide) (by decide)
    h3pos h3lo h3hi (by rw [hp67, hp64]; omega)
  have h4lo : 12 * pow2 66 - 2 * N - 23 ≤ 12 * y4 := by simpa [y4] using s4.1
  have h4hi : y4 ≤ pow2 66 := by simpa [y4] using s4.2
  have h4pos : 0 < y4 := by rw [hp66] at h4lo; omega
  have s5 := sqrtStep_bounds_scale12 (x := x) (N := N) (y := y4) (j := 66)
    (c := 2) (a := 4) (c' := 3) hN0 hxlo hxnp (by decide) (by decide) (by decide)
    h4pos h4lo h4hi (by rw [hp66, hp64]; omega)
  have h5lo : 12 * pow2 65 - 3 * N - 23 ≤ 12 * y5 := by simpa [y5] using s5.1
  have h5hi : y5 ≤ pow2 65 := by simpa [y5] using s5.2
  have h5pos : 0 < y5 := by rw [hp65] at h5lo; omega
  have s6 := sqrtStep_bounds_scale12 (x := x) (N := N) (y := y5) (j := 65)
    (c := 3) (a := 7) (c' := 5) hN0 hxlo hxnp (by decide) (by decide) (by decide)
    h5pos h5lo h5hi (by rw [hp65, hp64]; omega)
  have h6lo : 12 * pow2 64 - 5 * N - 23 ≤ 12 * y6 := by simpa [y6] using s6.1
  have h6hi : y6 ≤ pow2 64 := by simpa [y6] using s6.2
  have h6pos : 0 < y6 := by rw [hp64] at h6lo; omega
  have s7 := sqrtStep_bounds_scale12 (x := x) (N := N) (y := y6) (j := 64)
    (c := 5) (a := 13) (c' := 9) hN0 hxlo hxnp (by decide) (by decide) (by decide)
    h6pos h6lo h6hi (by rw [hp64]; omega)
  have h7lo : 12 * pow2 63 - 9 * N - 23 ≤ 12 * y7 := by simpa [y7] using s7.1
  have h7hi : y7 ≤ pow2 63 := by simpa [y7] using s7.2
  have h7pos : 0 < y7 := by rw [hp63] at h7lo; omega
  have s8 := sqrtStep_bounds_scale12 (x := x) (N := N) (y := y7) (j := 63)
    (c := 9) (a := 31) (c' := 20) hN0 hxlo hxnp (by decide) (by decide) (by decide)
    h7pos h7lo h7hi (by rw [hp63, hp64]; omega)
  have h8lo : 12 * pow2 62 - 20 * N - 23 ≤ 12 * y8 := by simpa [y8] using s8.1
  have h8hi : y8 ≤ pow2 62 := by simpa [y8] using s8.2
  have h8pos : 0 ≤ y8 := by
    rw [hp62] at h8lo
    omega
  have hmodel : sqrtNewtonModel x = y8 := by
    dsimp [sqrtNewtonModel, sqrtNewtonIter, y0, y1, y2, y3, y4, y5, y6, y7, y8]
  rw [hmodel]
  exact ⟨h8pos, h8hi⟩


theorem sqrtNewtonModel_bounds_param_scale12 {x N : Int}
    (hN0 : 0 ≤ N) (hNmax : 20 * N + 48 ≤ 12 * pow2 62)
    (hxlo : -N ≤ x) (hxU : x ≤ pow2 69) :
    0 ≤ sqrtNewtonModel x ∧ sqrtNewtonModel x ≤ pow2 70 := by
  by_cases hx0 : 0 ≤ x
  · have h := sqrtNewtonModel_bounds hx0 hxU
    constructor
    · have hp := pow2_pos 62
      omega
    · exact h.2
  · have hxnp : x ≤ 0 := by omega
    have h := sqrtNewtonIter_scale12_bounds x N hN0 hNmax hxlo hxnp
    constructor
    · exact h.1
    · have hle : pow2 62 ≤ pow2 70 := pow2_le_pow2 (by decide)
      omega

theorem param_sqrt_transition_scale12 {F D : Int}
    (hD0 : 0 ≤ D) (hB_le : 5 * D + 4 ≤ pow2 62) :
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
    have hNmax : 20 * (3 * D) + 48 ≤ 12 * pow2 62 := by omega
    exact sqrtNewtonModel_bounds_param_scale12 hN0 hNmax hxlo hxU
  all_goals rfl

theorem trace_paramD_safe5_scale12 {w : Nat}
    {F x Xmax Ymax D invSigma wr wi z0 : Int}
    {s0 : State5} {b : Bool}
    (hs0 : InBox g0Lo g0Hi s0)
    (hF0 : 0 ≤ F) (hhi : mulQ64 3 F ≤ Ymax)
    (hxge : pow2 64 ≤ x) (hxhi : x ≤ Xmax)
    (hD0 : 0 ≤ D) (hDle : D ≤ pow2 64)
    (hB_le : 5 * D + 4 ≤ pow2 62)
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
    param_sqrt_transition_scale12 (F := F) (D := D) hD0 hB_le _ hs4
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





-- Maximal integer D for the scale-12 window 5 * D + 4 <= 2^62.
def Dmax5 : Int := 922337203685477580
theorem Dmax5_nonneg : (0 : Int) ≤ Dmax5 := by native_decide
theorem Dmax5_le : Dmax5 ≤ pow2 64 := by native_decide
theorem Dmax5_B : 5 * Dmax5 + 4 ≤ pow2 62 := by native_decide

theorem D_le_Dmax5_of_bound {D : Int}
    (hB : 5 * D + 4 ≤ pow2 62) : D ≤ Dmax5 := by
  have h62 : pow2 62 = 4611686018427387904 := by decide
  dsimp [Dmax5]
  omega

theorem paramDmax5_trace_safe5 {w : Nat}
    {F x Xmax Ymax invSigma wr wi z0 : Int}
    {s0 : State5} {b : Bool}
    (hs0 : InBox g0Lo g0Hi s0)
    (hF0 : 0 ≤ F) (hhi : mulQ64 3 F ≤ Ymax)
    (hxge : pow2 64 ≤ x) (hxhi : x ≤ Xmax)
    (hres : mulQ64 Xmax Ymax ≤ twoRaw + Dmax5)
    (hY0 : 0 ≤ Ymax) (hYlt : Ymax < pow2 95)
    (hInv0 : 0 ≤ invSigma) (hInvLe : invSigma ≤ pow2 58)
    (hwrlo : -pow2 64 ≤ wr) (hwrhi : wr ≤ pow2 64)
    (hwilo : -pow2 64 ≤ wi) (hwihi : wi ≤ pow2 64)
    (hz0lo : 0 ≤ z0) (hz0hi : z0 ≤ 18)
    (hb1 : BoxWithin w g1Lo g1Hi)
    (hb2 : BoxWithin w (h2Lo F) (h2Hi F))
    (hb3 : BoxWithin w (m3Lo F) (m3Hi F))
    (hb4 : BoxWithin w (n4ParamLo Dmax5 F) (n4Hi F))
    (hb5 : BoxWithin w (m5ExtLo F) (m5Hi F))
    (hb6 : BoxWithin w (m6Lo F) (m6Hi F))
    (hb7 : BoxWithin w (m7Lo F) (m7Hi F)) :
    Safe5 w s0
      (completePinnedChainSteps F x invSigma wr wi z0 b) :=
  trace_paramD_safe5_scale12 hs0 hF0 hhi hxge hxhi Dmax5_nonneg Dmax5_le Dmax5_B hres
    hY0 hYlt hInv0 hInvLe hwrlo hwrhi hwilo hwihi hz0lo hz0hi
    hb1 hb2 hb3 hb4 hb5 hb6 hb7

theorem paramDmax5_trace_safe5_96 {F x Xmax Ymax invSigma wr wi z0 : Int}
    {s0 : State5} {b : Bool}
    (hs0 : InBox g0Lo g0Hi s0)
    (hF0 : 0 ≤ F) (hhi : mulQ64 3 F ≤ Ymax)
    (hxge : pow2 64 ≤ x) (hxhi : x ≤ Xmax)
    (hres : mulQ64 Xmax Ymax ≤ twoRaw + Dmax5)
    (hY0 : 0 ≤ Ymax) (hYlt : Ymax < pow2 95)
    (hInv0 : 0 ≤ invSigma) (hInvLe : invSigma ≤ pow2 58)
    (hwrlo : -pow2 64 ≤ wr) (hwrhi : wr ≤ pow2 64)
    (hwilo : -pow2 64 ≤ wi) (hwihi : wi ≤ pow2 64)
    (hz0lo : 0 ≤ z0) (hz0hi : z0 ≤ 18) :
    Safe5 96 s0
      (completePinnedChainSteps F x invSigma wr wi z0 b) := by
  have hb := param_boxWithin 96 (by decide) hF0 hhi hY0 hYlt Dmax5_le
  exact paramDmax5_trace_safe5 hs0 hF0 hhi hxge hxhi hres hY0 hYlt
    hInv0 hInvLe hwrlo hwrhi hwilo hwihi hz0lo hz0hi
    hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1 hb.2.2.2.2.1 hb.2.2.2.2.2.1 hb.2.2.2.2.2.2

theorem paramDmax5_trace_safe5_128 {F x Xmax Ymax invSigma wr wi z0 : Int}
    {s0 : State5} {b : Bool}
    (hs0 : InBox g0Lo g0Hi s0)
    (hF0 : 0 ≤ F) (hhi : mulQ64 3 F ≤ Ymax)
    (hxge : pow2 64 ≤ x) (hxhi : x ≤ Xmax)
    (hres : mulQ64 Xmax Ymax ≤ twoRaw + Dmax5)
    (hY0 : 0 ≤ Ymax) (hYlt : Ymax < pow2 95)
    (hInv0 : 0 ≤ invSigma) (hInvLe : invSigma ≤ pow2 58)
    (hwrlo : -pow2 64 ≤ wr) (hwrhi : wr ≤ pow2 64)
    (hwilo : -pow2 64 ≤ wi) (hwihi : wi ≤ pow2 64)
    (hz0lo : 0 ≤ z0) (hz0hi : z0 ≤ 18) :
    Safe5 128 s0
      (completePinnedChainSteps F x invSigma wr wi z0 b) := by
  have hb := param_boxWithin 128 (by decide) hF0 hhi hY0 hYlt Dmax5_le
  exact paramDmax5_trace_safe5 hs0 hF0 hhi hxge hxhi hres hY0 hYlt
    hInv0 hInvLe hwrlo hwrhi hwilo hwihi hz0lo hz0hi
    hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1 hb.2.2.2.2.1 hb.2.2.2.2.2.1 hb.2.2.2.2.2.2

theorem paramDmax5_trace_width_independent
    {F x Xmax Ymax invSigma wr wi z0 : Int} {s0 : State5} {b : Bool}
    (hs0 : InBox g0Lo g0Hi s0)
    (hF0 : 0 ≤ F) (hhi : mulQ64 3 F ≤ Ymax)
    (hxge : pow2 64 ≤ x) (hxhi : x ≤ Xmax)
    (hres : mulQ64 Xmax Ymax ≤ twoRaw + Dmax5)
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
    (paramDmax5_trace_safe5_96 hs0 hF0 hhi hxge hxhi hres hY0 hYlt
      hInv0 hInvLe hwrlo hwrhi hwilo hwihi hz0lo hz0hi)
    (paramDmax5_trace_safe5_128 hs0 hF0 hhi hxge hxhi hres hY0 hYlt
      hInv0 hInvLe hwrlo hwrhi hwilo hwihi hz0lo hz0hi)

end FixedPoint
