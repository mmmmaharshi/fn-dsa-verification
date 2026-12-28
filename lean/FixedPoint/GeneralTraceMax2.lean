/-
  FixedPoint/GeneralTraceMax2.lean

  Safe5 trace at the maximum target bound mulQ64 3 F <= 2^65 with the
  Newton base fixed at x = 2^64.  At x = 2^64 the Newton step stays in
  [0, 2^64] for every y in [0, 2^65], so the target lane can reach 2^65
  while the post-Newton box remains at 2^64.
-/

import FixedPoint.GeneralTraceMax

namespace FixedPoint

theorem quad_le_pow2_64_all (y : Int) :
    y * (2 * pow2 64 - y) ≤ pow2 64 * pow2 64 := by
  let d := pow2 64 - y
  have hy_eq : y = pow2 64 - d := by dsimp [d]; omega
  rw [hy_eq]
  have h2 : 2 * pow2 64 - (pow2 64 - d) = pow2 64 + d := by omega
  rw [h2]
  have hexp : (pow2 64 - d) * (pow2 64 + d) =
      pow2 64 * pow2 64 - d * d := by
    rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm d (pow2 64)]
    omega
  rw [hexp]
  have hsq : 0 ≤ d * d := by
    have h := Int.sq_nonneg d
    have he : d ^ 2 = d * d := by grind
    rwa [he] at h
  omega

theorem newtonRecipStep_bounds_65 {y : Int}
    (hy0 : 0 ≤ y) (hyB : y ≤ pow2 65) :
    0 ≤ newtonRecipStep (pow2 64) y ∧
      newtonRecipStep (pow2 64) y ≤ pow2 64 := by
  have hxy : mulQ64 (pow2 64) y = y := mulQ64_pow2_64 y
  have hres_nonneg : 0 ≤ twoRaw - y := by
    dsimp [twoRaw]
    have h65 : pow2 65 = 2 * pow2 64 := by
      have h := pow2_succ_eq 65 (by decide)
      rwa [show (65 : Nat) - 1 = 64 by decide] at h
    omega
  have hlower : 0 ≤ mulQ64 y (twoRaw - y) :=
    mulQ64_nonneg hy0 hres_nonneg
  have hupper : mulQ64 y (twoRaw - y) ≤ pow2 64 := by
    let D := pow2 64
    let N := y * (twoRaw - y) + pow2 63
    let q := Int.fdiv N D
    let r := Int.fmod N D
    have hq : mulQ64 y (twoRaw - y) = q := by
      dsimp [mulQ64, mulQ, roundTiesUp, q, N, D]
    rw [hq]
    have hdec : q * D + r = N := by
      dsimp [q, r, D]
      exact Int.fdiv_mul_add_fmod N D
    have hr0 : 0 ≤ r := by
      dsimp [r, D]
      exact Int.fmod_nonneg_of_pos N (pow2_pos 64)
    have hN : N ≤ D * D + pow2 63 := by
      dsimp [N]
      have hquad : y * (twoRaw - y) ≤ D * D := by
        dsimp [twoRaw, D]
        exact quad_le_pow2_64_all y
      omega
    have hDpos : 0 < D := pow2_pos 64
    have hDgt : pow2 63 < D := by
      dsimp [D]
      have h64 : pow2 64 = 2 * pow2 63 := pow2_succ_eq 64 (by decide)
      have hp := pow2_pos 63
      omega
    by_cases hqle : q ≤ D
    · exact hqle
    · have hge : D + 1 ≤ q := by omega
      have hmul := Int.mul_le_mul_of_nonneg_right hge (Int.le_of_lt hDpos)
      have hqD : (D + 1) * D = D * D + D := by
        rw [Int.add_mul, Int.one_mul]
      omega
  have hstep : newtonRecipStep (pow2 64) y = mulQ64 y (twoRaw - y) := by
    change mulQ64 y (twoRaw - mulQ64 (pow2 64) y) = mulQ64 y (twoRaw - y)
    rw [hxy]
  rw [hstep]
  exact ⟨hlower, hupper⟩

theorem m_butterfly_transition_any {F wr wi : Int}
    (hF0 : 0 ≤ F) (hlo : 0 ≤ mulQ64 2 F)
    (hwrlo : -pow2 64 ≤ wr) (hwrhi : wr ≤ pow2 64)
    (hwilo : -pow2 64 ≤ wi) (hwihi : wi ≤ pow2 64) :
    BoxStep (h2Lo F) (h2Hi F) (butterflyStep wr wi) (m3Lo F) (m3Hi F) := by
  intro s hs
  dsimp [InBox, h2Lo, h2Hi] at hs
  rcases hs with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  have hc1 : s.c1 = 0 := by omega
  have hc2 : s.c2 = 0 := by omega
  have hc3 : s.c3 = 0 := by omega
  have hc4 : s.c4 = 0 := by omega
  have hx0 : 0 ≤ s.c0 := by omega
  have hxhi : s.c0 ≤ mulQ64 3 F := by omega
  have hle : mulQ64 2 F ≤ mulQ64 3 F := mulQ64_mono_const hF0 (by decide)
  have hhi0 : 0 ≤ mulQ64 3 F := by omega
  have hc2b := mulQ64_abs_le hx0 hxhi hhi0 ⟨hwrlo, hwrhi⟩
  have hc3b := mulQ64_abs_le hx0 hxhi hhi0 ⟨hwilo, hwihi⟩
  dsimp [BoxStep, butterflyStep, butterfly, addRaw, subRaw, m3Lo, m3Hi, InBox]
  rw [hc1, hc2, hc3, hc4]
  have hsub0 : s.c0 - 0 = s.c0 := by omega
  have h00 : (0 : Int) - 0 = 0 := by omega
  rw [hsub0, h00]
  rw [cmulRe_zero_im, cmulIm_zero_di]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem max2_newton_transition {F : Int}
    (hlo : 0 ≤ mulQ64 2 F) (hhi : mulQ64 3 F ≤ pow2 65) :
    BoxStep (m3Lo F) (m3Hi F)
      (liftScalar (newtonRecipStep (pow2 64))) (n4Lo F) (n4Hi F) := by
  apply BoxStep_liftScalar
  · intro y h0 h1
    have h0' : 0 ≤ y := by
      change mulQ64 2 F ≤ y at h0
      omega
    have hB : y ≤ pow2 65 := by
      change y ≤ mulQ64 3 F at h1
      omega
    exact newtonRecipStep_bounds_65 h0' hB
  all_goals rfl

theorem max2_boxWithin (w : Nat) (hw : 96 ≤ w) {F : Int}
    (hF0 : 0 ≤ F) (hhi : mulQ64 3 F ≤ pow2 65) :
    BoxWithin w g1Lo g1Hi ∧ BoxWithin w (h2Lo F) (h2Hi F) ∧
      BoxWithin w (m3Lo F) (m3Hi F) ∧ BoxWithin w (n4Lo F) (n4Hi F) ∧
      BoxWithin w (m5Lo F) (m5Hi F) ∧ BoxWithin w (m6Lo F) (m6Hi F) ∧
      BoxWithin w (m7Lo F) (m7Hi F) := by
  have hlo : 0 ≤ mulQ64 2 F := mulQ64_nonneg (by decide) hF0
  have hle : mulQ64 2 F ≤ mulQ64 3 F := mulQ64_mono_const hF0 (by decide)
  have hhi0 : 0 ≤ mulQ64 3 F := by omega
  have hpow5 : pow2 5 = 32 := by decide
  have h5_64 : pow2 5 ≤ pow2 64 := pow2_le_pow2 (by decide)
  have hp56 : (0 : Int) ≤ pow2 56 := Int.le_of_lt (pow2_pos 56)
  have hp62 : (0 : Int) ≤ pow2 62 := Int.le_of_lt (pow2_pos 62)
  have hp63 : (0 : Int) ≤ pow2 63 := Int.le_of_lt (pow2_pos 63)
  have hp64 : (0 : Int) ≤ pow2 64 := Int.le_of_lt (pow2_pos 64)
  have hp65 : (0 : Int) ≤ pow2 65 := Int.le_of_lt (pow2_pos 65)
  have hp70 : (0 : Int) ≤ pow2 70 := Int.le_of_lt (pow2_pos 70)
  have hp95 : (0 : Int) ≤ pow2 95 := Int.le_of_lt (pow2_pos 95)
  have h62 : pow2 62 < pow2 95 := pow2_lt_pow2 (by decide)
  have h63 : pow2 63 < pow2 95 := pow2_lt_pow2 (by decide)
  have h64 : pow2 64 + 19 < pow2 95 := by
    have h65 : pow2 64 + 19 < pow2 65 := by
      have hpow : pow2 65 = 2 * pow2 64 := pow2_succ_eq 65 (by decide)
      omega
    have h65le : pow2 65 ≤ pow2 95 := pow2_le_pow2 (by decide)
    omega
  have h65 : pow2 65 < pow2 95 := pow2_lt_pow2 (by decide)
  have h70 : pow2 70 < pow2 95 := pow2_lt_pow2 (by decide)
  have hW : pow2 95 ≤ pow2 (w - 1) := pow2_le_pow2 (by omega)
  have hWpos : 0 < pow2 (w - 1) := pow2_pos (w - 1)
  unfold BoxWithin
  dsimp [g1Lo, g1Hi, h2Lo, h2Hi, m3Lo, m3Hi, n4Lo, n4Hi,
    m5Lo, m5Hi, m6Lo, m6Hi, m7Lo, m7Hi]
  have hd0 : divQRaw 20000 = 2 := by decide
  have hd1 : divQRaw 40000 = 3 := by decide
  rw [hd0, hd1]
  omega

theorem max2_trace_safe5 {w : Nat} {F invSigma wr wi z0 : Int}
    {s0 : State5} {b : Bool}
    (hs0 : InBox g0Lo g0Hi s0)
    (hF0 : 0 ≤ F) (hhi : mulQ64 3 F ≤ pow2 65)
    (hInv0 : 0 ≤ invSigma) (hInvLe : invSigma ≤ pow2 58)
    (hwrlo : -pow2 64 ≤ wr) (hwrhi : wr ≤ pow2 64)
    (hwilo : -pow2 64 ≤ wi) (hwihi : wi ≤ pow2 64)
    (hz0lo : 0 ≤ z0) (hz0hi : z0 ≤ 18)
    (hb1 : BoxWithin w g1Lo g1Hi)
    (hb2 : BoxWithin w (h2Lo F) (h2Hi F))
    (hb3 : BoxWithin w (m3Lo F) (m3Hi F))
    (hb4 : BoxWithin w (n4Lo F) (n4Hi F))
    (hb5 : BoxWithin w (m5Lo F) (m5Hi F))
    (hb6 : BoxWithin w (m6Lo F) (m6Hi F))
    (hb7 : BoxWithin w (m7Lo F) (m7Hi F)) :
    Safe5 w s0
      (completePinnedChainSteps F (pow2 64) invSigma wr wi z0 b) := by
  have hs1 : InBox g1Lo g1Hi (liftScalar divQRaw s0) := g_divQ_transition s0 hs0
  have hs2 : InBox (h2Lo F) (h2Hi F)
      (liftScalar (fun v => mulQ64 v F) (liftScalar divQRaw s0)) :=
    h_mulF_transition hF0 _ hs1
  have hlo : 0 ≤ mulQ64 2 F := mulQ64_nonneg (by decide) hF0
  have hs3 : InBox (m3Lo F) (m3Hi F)
      (butterflyStep wr wi
        (liftScalar (fun v => mulQ64 v F) (liftScalar divQRaw s0))) :=
    m_butterfly_transition_any hF0 hlo hwrlo hwrhi hwilo hwihi _ hs2
  have hs4 : InBox (n4Lo F) (n4Hi F)
      (liftScalar (newtonRecipStep (pow2 64))
        (butterflyStep wr wi
          (liftScalar (fun v => mulQ64 v F) (liftScalar divQRaw s0)))) :=
    max2_newton_transition hlo hhi _ hs3
  have hs5 : InBox (m5Lo F) (m5Hi F)
      (liftScalar sqrtNewtonModel
        (liftScalar (newtonRecipStep (pow2 64))
          (butterflyStep wr wi
            (liftScalar (fun v => mulQ64 v F) (liftScalar divQRaw s0))))) :=
    n_sqrt_transition F _ hs4
  have hs6 : InBox (m6Lo F) (m6Hi F)
      (liftScalar (fun v => mulQ64 v invSigma)
        (liftScalar sqrtNewtonModel
          (liftScalar (newtonRecipStep (pow2 64))
            (butterflyStep wr wi
              (liftScalar (fun v => mulQ64 v F) (liftScalar divQRaw s0)))))) :=
    m_invSigma_transition hInv0 hInvLe _ hs5
  have hs7 : InBox (m7Lo F) (m7Hi F)
      (samplerStep z0 b
        (liftScalar (fun v => mulQ64 v invSigma)
          (liftScalar sqrtNewtonModel
            (liftScalar (newtonRecipStep (pow2 64))
              (butterflyStep wr wi
                (liftScalar (fun v => mulQ64 v F) (liftScalar divQRaw s0))))))) :=
    m_sampler_transition F z0 b hz0lo hz0hi _ hs6
  let x1 := liftScalar divQRaw s0
  let x2 := liftScalar (fun v => mulQ64 v F) x1
  let x3 := butterflyStep wr wi x2
  let x4 := liftScalar (newtonRecipStep (pow2 64)) x3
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
  have H3 : Safe5 w x3 [liftScalar (newtonRecipStep (pow2 64)),
      liftScalar sqrtNewtonModel,
      liftScalar (fun v => mulQ64 v invSigma),
      samplerStep z0 b] := Safe5.cons h4 H4
  have H2 : Safe5 w x2 [butterflyStep wr wi,
      liftScalar (newtonRecipStep (pow2 64)),
      liftScalar sqrtNewtonModel,
      liftScalar (fun v => mulQ64 v invSigma),
      samplerStep z0 b] := Safe5.cons h3 H3
  have H1 : Safe5 w x1 [liftScalar (fun v => mulQ64 v F),
      butterflyStep wr wi,
      liftScalar (newtonRecipStep (pow2 64)),
      liftScalar sqrtNewtonModel,
      liftScalar (fun v => mulQ64 v invSigma),
      samplerStep z0 b] := Safe5.cons h2 H2
  exact Safe5.cons h1 H1

theorem max2_trace_safe5_96 {F invSigma wr wi z0 : Int}
    {s0 : State5} {b : Bool}
    (hs0 : InBox g0Lo g0Hi s0)
    (hF0 : 0 ≤ F) (hhi : mulQ64 3 F ≤ pow2 65)
    (hInv0 : 0 ≤ invSigma) (hInvLe : invSigma ≤ pow2 58)
    (hwrlo : -pow2 64 ≤ wr) (hwrhi : wr ≤ pow2 64)
    (hwilo : -pow2 64 ≤ wi) (hwihi : wi ≤ pow2 64)
    (hz0lo : 0 ≤ z0) (hz0hi : z0 ≤ 18) :
    Safe5 96 s0
      (completePinnedChainSteps F (pow2 64) invSigma wr wi z0 b) := by
  have hb := max2_boxWithin 96 (by decide) hF0 hhi
  exact max2_trace_safe5 hs0 hF0 hhi hInv0 hInvLe
    hwrlo hwrhi hwilo hwihi hz0lo hz0hi hb.1 hb.2.1 hb.2.2.1
    hb.2.2.2.1 hb.2.2.2.2.1 hb.2.2.2.2.2.1 hb.2.2.2.2.2.2

theorem max2_trace_safe5_128 {F invSigma wr wi z0 : Int}
    {s0 : State5} {b : Bool}
    (hs0 : InBox g0Lo g0Hi s0)
    (hF0 : 0 ≤ F) (hhi : mulQ64 3 F ≤ pow2 65)
    (hInv0 : 0 ≤ invSigma) (hInvLe : invSigma ≤ pow2 58)
    (hwrlo : -pow2 64 ≤ wr) (hwrhi : wr ≤ pow2 64)
    (hwilo : -pow2 64 ≤ wi) (hwihi : wi ≤ pow2 64)
    (hz0lo : 0 ≤ z0) (hz0hi : z0 ≤ 18) :
    Safe5 128 s0
      (completePinnedChainSteps F (pow2 64) invSigma wr wi z0 b) := by
  have hb := max2_boxWithin 128 (by decide) hF0 hhi
  exact max2_trace_safe5 hs0 hF0 hhi hInv0 hInvLe
    hwrlo hwrhi hwilo hwihi hz0lo hz0hi hb.1 hb.2.1 hb.2.2.1
    hb.2.2.2.1 hb.2.2.2.2.1 hb.2.2.2.2.2.1 hb.2.2.2.2.2.2

theorem max2_trace_width_independent {F invSigma wr wi z0 : Int}
    {s0 : State5} {b : Bool}
    (hs0 : InBox g0Lo g0Hi s0)
    (hF0 : 0 ≤ F) (hhi : mulQ64 3 F ≤ pow2 65)
    (hInv0 : 0 ≤ invSigma) (hInvLe : invSigma ≤ pow2 58)
    (hwrlo : -pow2 64 ≤ wr) (hwrhi : wr ≤ pow2 64)
    (hwilo : -pow2 64 ≤ wi) (hwihi : wi ≤ pow2 64)
    (hz0lo : 0 ≤ z0) (hz0hi : z0 ≤ 18) :
    runWrapped5 96
        (completePinnedChainSteps F (pow2 64) invSigma wr wi z0 b) s0 =
      runWrapped5 128
        (completePinnedChainSteps F (pow2 64) invSigma wr wi z0 b) s0 :=
  completePinnedChain_width_independent
    (max2_trace_safe5_96 hs0 hF0 hhi hInv0 hInvLe
      hwrlo hwrhi hwilo hwihi hz0lo hz0hi)
    (max2_trace_safe5_128 hs0 hF0 hhi hInv0 hInvLe
      hwrlo hwrhi hwilo hwihi hz0lo hz0hi)

end FixedPoint
