/-
  FixedPoint/GeneralTraceWide.lean

  Safe5 trace with the wider target range mulQ64 3 F <= 2^63, trading the
  Newton base range to [2^64, 2^66], with the same arbitrary invSigma,
  butterfly twiddle, sampler z0, and branch b.
-/

import FixedPoint.GeneralTraceNewton

namespace FixedPoint

theorem newtonRecipStep_bounds_63 {y : Int}
    (hy0 : 0 ≤ y) (hyB : y ≤ pow2 63) :
    0 ≤ newtonRecipStep (pow2 64) y ∧
      newtonRecipStep (pow2 64) y ≤ pow2 64 := by
  have hxy : mulQ64 (pow2 64) y = y := mulQ64_pow2_64 y
  have h63 : (0 : Int) ≤ pow2 63 := Int.le_of_lt (pow2_pos 63)
  have h64 : pow2 64 = 2 * pow2 63 := pow2_succ_eq 64 (by decide)
  have h2nonneg : (0 : Int) ≤ 2 * pow2 64 := by
    have hp := pow2_pos 64
    omega
  have hrnonneg : 0 ≤ twoRaw - y := by
    dsimp [twoRaw]
    omega
  have hrhi : twoRaw - y ≤ 2 * pow2 64 := by
    dsimp [twoRaw]
    omega
  have hlower : 0 ≤ mulQ64 y (twoRaw - y) := mulQ64_nonneg hy0 hrnonneg
  have hupper1 : mulQ64 y (twoRaw - y) ≤ mulQ64 (pow2 63) (twoRaw - y) :=
    mulQ64_mono_const hrnonneg hyB
  have hupper2 : mulQ64 (pow2 63) (twoRaw - y) ≤
      mulQ64 (pow2 63) (2 * pow2 64) :=
    mulQ64_mono_right h63 hrhi
  have hpowval : mulQ64 (pow2 63) (2 * pow2 64) = pow2 64 := by
    have h2 : (2 : Int) = (2 : Int) := rfl
    have h2p : (2 : Int) * pow2 64 = (2 : Int) * pow2 64 := rfl
    rw [mulQ64_mul_pow2_64 (pow2 63) 2]
    rw [show (2 : Int) * pow2 63 = pow2 64 from (pow2_succ_eq 64 (by decide)).symm]
  rw [hpowval] at hupper2
  have hstep : newtonRecipStep (pow2 64) y = mulQ64 y (twoRaw - y) := by
    change mulQ64 y (twoRaw - mulQ64 (pow2 64) y) = mulQ64 y (twoRaw - y)
    rw [hxy]
  rw [hstep]
  exact ⟨hlower, Int.le_trans hupper1 hupper2⟩

theorem mulQ64_x_pow2_63_le_twoRaw {x : Int} (hxhi : x ≤ pow2 66) :
    mulQ64 x (pow2 63) ≤ twoRaw := by
  have h63 : (0 : Int) ≤ pow2 63 := Int.le_of_lt (pow2_pos 63)
  have hmono : mulQ64 x (pow2 63) ≤ mulQ64 (pow2 66) (pow2 63) :=
    mulQ64_mono_const h63 hxhi
  have hval : mulQ64 (pow2 66) (pow2 63) = pow2 65 := by
    have h4 : (4 : Int) = pow2 2 := by decide
    have h66 : pow2 66 = (4 : Int) * pow2 64 := by
      rw [h4, pow2_mul_pow2 2 64]
    rw [h66, mulQ64_comm, mulQ64_mul_pow2_64 (pow2 63) 4]
    rw [h4, pow2_mul_pow2 2 63]
  rw [hval] at hmono
  have htwo : twoRaw = pow2 65 := by
    dsimp [twoRaw]
    rw [pow2_succ_eq 65 (by decide)]
  rw [htwo]
  exact hmono

theorem newtonRecipStep_bounds_gen_63 {x y : Int}
    (hxge : pow2 64 ≤ x) (hy0 : 0 ≤ y) (hyB : y ≤ pow2 63)
    (hres : mulQ64 x (pow2 63) ≤ twoRaw) :
    0 ≤ newtonRecipStep x y ∧ newtonRecipStep x y ≤ pow2 64 := by
  have hx0 : 0 ≤ x := by
    have hp := pow2_pos 64
    omega
  have h63 : (0 : Int) ≤ pow2 63 := Int.le_of_lt (pow2_pos 63)
  have hu_ub : mulQ64 x y ≤ twoRaw := by
    have h := mulQ64_mono_right hx0 hyB
    exact Int.le_trans h hres
  have hu_lb : y ≤ mulQ64 x y := by
    have h := mulQ64_mono_const hy0 hxge
    have hx : mulQ64 (pow2 64) y = y := mulQ64_pow2_64 y
    rwa [hx] at h
  have hres_nonneg : 0 ≤ twoRaw - mulQ64 x y := by omega
  have hres_le : twoRaw - mulQ64 x y ≤ twoRaw - y := by omega
  have hstep : newtonRecipStep x y = mulQ64 y (twoRaw - mulQ64 x y) := rfl
  constructor
  · rw [hstep]
    exact mulQ64_nonneg hy0 hres_nonneg
  · rw [hstep]
    have hmono := mulQ64_mono_right hy0 hres_le
    have hbase : mulQ64 y (twoRaw - y) = newtonRecipStep (pow2 64) y := by
      change mulQ64 y (twoRaw - y) =
        mulQ64 y (twoRaw - mulQ64 (pow2 64) y)
      rw [mulQ64_pow2_64 y]
    have hb := newtonRecipStep_bounds_63 hy0 hyB
    rw [hbase] at hmono
    exact Int.le_trans hmono hb.2

theorem m_butterfly_transition_wide {F wr wi : Int}
    (hF0 : 0 ≤ F) (hlo : 0 ≤ mulQ64 2 F)
    (hhi : mulQ64 3 F ≤ pow2 63)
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

def n4Lo (F : Int) : State5 :=
  { c0 := 0, c1 := 0, c2 := -mulQ64 3 F, c3 := -mulQ64 3 F, c4 := 0 }
def n4Hi (F : Int) : State5 :=
  { c0 := pow2 64, c1 := 0, c2 := mulQ64 3 F, c3 := mulQ64 3 F, c4 := 0 }

theorem n_newton_transition {F x : Int}
    (hlo : 0 ≤ mulQ64 2 F) (hhi : mulQ64 3 F ≤ pow2 63)
    (hxge : pow2 64 ≤ x) (hxhi : x ≤ pow2 66) :
    BoxStep (m3Lo F) (m3Hi F)
      (liftScalar (newtonRecipStep x)) (n4Lo F) (n4Hi F) := by
  have hres : mulQ64 x (pow2 63) ≤ twoRaw := mulQ64_x_pow2_63_le_twoRaw hxhi
  apply BoxStep_liftScalar
  · intro y h0 h1
    have h0' : 0 ≤ y := by
      change mulQ64 2 F ≤ y at h0
      omega
    have hB : y ≤ pow2 63 := by
      change y ≤ mulQ64 3 F at h1
      omega
    exact newtonRecipStep_bounds_gen_63 hxge h0' hB hres
  all_goals rfl

theorem n_sqrt_transition (F : Int) :
    BoxStep (n4Lo F) (n4Hi F) (liftScalar sqrtNewtonModel)
      (m5Lo F) (m5Hi F) := by
  apply BoxStep_liftScalar
  · intro x h0 h1
    have h0' : 0 ≤ x := by dsimp [n4Lo] at h0; omega
    have hU : x ≤ pow2 69 := by
      dsimp [n4Hi] at h1
      have hle : pow2 64 ≤ pow2 69 := pow2_le_pow2 (by decide)
      omega
    exact sqrtNewtonModel_bounds h0' hU
  all_goals rfl

theorem n_boxWithin (w : Nat) (hw : 96 ≤ w) {F : Int}
    (hF0 : 0 ≤ F) (hhi : mulQ64 3 F ≤ pow2 63) :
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
  have hp70 : (0 : Int) ≤ pow2 70 := Int.le_of_lt (pow2_pos 70)
  have hp95 : (0 : Int) ≤ pow2 95 := Int.le_of_lt (pow2_pos 95)
  have h62 : pow2 62 < pow2 95 := pow2_lt_pow2 (by decide)
  have h63 : pow2 63 < pow2 95 := pow2_lt_pow2 (by decide)
  have h70 : pow2 70 < pow2 95 := pow2_lt_pow2 (by decide)
  have h64 : pow2 64 + 19 < pow2 95 := by
    have h65 : pow2 64 + 19 < pow2 65 := by
      have hpow : pow2 65 = 2 * pow2 64 := pow2_succ_eq 65 (by decide)
      omega
    have h65le : pow2 65 ≤ pow2 95 := pow2_le_pow2 (by decide)
    omega
  have hW : pow2 95 ≤ pow2 (w - 1) := pow2_le_pow2 (by omega)
  have hWpos : 0 < pow2 (w - 1) := pow2_pos (w - 1)
  unfold BoxWithin
  dsimp [g1Lo, g1Hi, h2Lo, h2Hi, m3Lo, m3Hi, n4Lo, n4Hi,
    m5Lo, m5Hi, m6Lo, m6Hi, m7Lo, m7Hi]
  have hd0 : divQRaw 20000 = 2 := by decide
  have hd1 : divQRaw 40000 = 3 := by decide
  rw [hd0, hd1]
  omega

theorem wide_trace_safe5 {w : Nat} {F x invSigma wr wi z0 : Int}
    {s0 : State5} {b : Bool}
    (hs0 : InBox g0Lo g0Hi s0)
    (hF0 : 0 ≤ F) (hhi : mulQ64 3 F ≤ pow2 63)
    (hxge : pow2 64 ≤ x) (hxhi : x ≤ pow2 66)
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
      (completePinnedChainSteps F x invSigma wr wi z0 b) := by
  have hs1 : InBox g1Lo g1Hi (liftScalar divQRaw s0) := g_divQ_transition s0 hs0
  have hs2 : InBox (h2Lo F) (h2Hi F)
      (liftScalar (fun v => mulQ64 v F) (liftScalar divQRaw s0)) :=
    h_mulF_transition hF0 _ hs1
  have hlo : 0 ≤ mulQ64 2 F := mulQ64_nonneg (by decide) hF0
  have hs3 : InBox (m3Lo F) (m3Hi F)
      (butterflyStep wr wi
        (liftScalar (fun v => mulQ64 v F) (liftScalar divQRaw s0))) :=
    m_butterfly_transition_wide hF0 hlo hhi hwrlo hwrhi hwilo hwihi _ hs2
  have hs4 : InBox (n4Lo F) (n4Hi F)
      (liftScalar (newtonRecipStep x)
        (butterflyStep wr wi
          (liftScalar (fun v => mulQ64 v F) (liftScalar divQRaw s0)))) :=
    n_newton_transition hlo hhi hxge hxhi _ hs3
  have hs5 : InBox (m5Lo F) (m5Hi F)
      (liftScalar sqrtNewtonModel
        (liftScalar (newtonRecipStep x)
          (butterflyStep wr wi
            (liftScalar (fun v => mulQ64 v F) (liftScalar divQRaw s0))))) :=
    n_sqrt_transition F _ hs4
  have hs6 : InBox (m6Lo F) (m6Hi F)
      (liftScalar (fun v => mulQ64 v invSigma)
        (liftScalar sqrtNewtonModel
          (liftScalar (newtonRecipStep x)
            (butterflyStep wr wi
              (liftScalar (fun v => mulQ64 v F) (liftScalar divQRaw s0)))))) :=
    m_invSigma_transition hInv0 hInvLe _ hs5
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

theorem wide_trace_safe5_96 {F x invSigma wr wi z0 : Int}
    {s0 : State5} {b : Bool}
    (hs0 : InBox g0Lo g0Hi s0)
    (hF0 : 0 ≤ F) (hhi : mulQ64 3 F ≤ pow2 63)
    (hxge : pow2 64 ≤ x) (hxhi : x ≤ pow2 66)
    (hInv0 : 0 ≤ invSigma) (hInvLe : invSigma ≤ pow2 58)
    (hwrlo : -pow2 64 ≤ wr) (hwrhi : wr ≤ pow2 64)
    (hwilo : -pow2 64 ≤ wi) (hwihi : wi ≤ pow2 64)
    (hz0lo : 0 ≤ z0) (hz0hi : z0 ≤ 18) :
    Safe5 96 s0
      (completePinnedChainSteps F x invSigma wr wi z0 b) := by
  have hb := n_boxWithin 96 (by decide) hF0 hhi
  exact wide_trace_safe5 hs0 hF0 hhi hxge hxhi hInv0 hInvLe
    hwrlo hwrhi hwilo hwihi hz0lo hz0hi hb.1 hb.2.1 hb.2.2.1
    hb.2.2.2.1 hb.2.2.2.2.1 hb.2.2.2.2.2.1 hb.2.2.2.2.2.2

theorem wide_trace_safe5_128 {F x invSigma wr wi z0 : Int}
    {s0 : State5} {b : Bool}
    (hs0 : InBox g0Lo g0Hi s0)
    (hF0 : 0 ≤ F) (hhi : mulQ64 3 F ≤ pow2 63)
    (hxge : pow2 64 ≤ x) (hxhi : x ≤ pow2 66)
    (hInv0 : 0 ≤ invSigma) (hInvLe : invSigma ≤ pow2 58)
    (hwrlo : -pow2 64 ≤ wr) (hwrhi : wr ≤ pow2 64)
    (hwilo : -pow2 64 ≤ wi) (hwihi : wi ≤ pow2 64)
    (hz0lo : 0 ≤ z0) (hz0hi : z0 ≤ 18) :
    Safe5 128 s0
      (completePinnedChainSteps F x invSigma wr wi z0 b) := by
  have hb := n_boxWithin 128 (by decide) hF0 hhi
  exact wide_trace_safe5 hs0 hF0 hhi hxge hxhi hInv0 hInvLe
    hwrlo hwrhi hwilo hwihi hz0lo hz0hi hb.1 hb.2.1 hb.2.2.1
    hb.2.2.2.1 hb.2.2.2.2.1 hb.2.2.2.2.2.1 hb.2.2.2.2.2.2

theorem wide_trace_width_independent {F x invSigma wr wi z0 : Int}
    {s0 : State5} {b : Bool}
    (hs0 : InBox g0Lo g0Hi s0)
    (hF0 : 0 ≤ F) (hhi : mulQ64 3 F ≤ pow2 63)
    (hxge : pow2 64 ≤ x) (hxhi : x ≤ pow2 66)
    (hInv0 : 0 ≤ invSigma) (hInvLe : invSigma ≤ pow2 58)
    (hwrlo : -pow2 64 ≤ wr) (hwrhi : wr ≤ pow2 64)
    (hwilo : -pow2 64 ≤ wi) (hwihi : wi ≤ pow2 64)
    (hz0lo : 0 ≤ z0) (hz0hi : z0 ≤ 18) :
    runWrapped5 96
        (completePinnedChainSteps F x invSigma wr wi z0 b) s0 =
      runWrapped5 128
        (completePinnedChainSteps F x invSigma wr wi z0 b) s0 :=
  completePinnedChain_width_independent
    (wide_trace_safe5_96 hs0 hF0 hhi hxge hxhi hInv0 hInvLe
      hwrlo hwrhi hwilo hwihi hz0lo hz0hi)
    (wide_trace_safe5_128 hs0 hF0 hhi hxge hxhi hInv0 hInvLe
      hwrlo hwrhi hwilo hwihi hz0lo hz0hi)

end FixedPoint
