/-
  FixedPoint/GeneralTraceTwiddle.lean

  Safe5 trace with arbitrary target multiplier F, arbitrary inverse-sigma
  scale, arbitrary sampler z0 in [0, 18], arbitrary sampler branch b, and
  arbitrary butterfly twiddle (wr, wi) with |wr| <= 2^64.  The Newton base
  x = 2^64 remains fixed.
-/

import FixedPoint.GeneralTraceParams

namespace FixedPoint

theorem mulQ64_zero_right (x : Int) : mulQ64 x 0 = 0 := by
  dsimp [mulQ64, mulQ, roundTiesUp]
  rw [Int.mul_zero, Int.zero_add]
  have hle : (0 : Int) ≤ pow2 (64 - 1) := Int.le_of_lt (pow2_pos (64 - 1))
  have hlt : pow2 (64 - 1) < pow2 64 := by
    have h : pow2 64 = 2 * pow2 (64 - 1) := pow2_succ_eq 64 (by decide)
    have hp : 0 < pow2 (64 - 1) := pow2_pos (64 - 1)
    omega
  exact Int.fdiv_eq_zero_of_lt hle hlt

theorem mulQ64_abs_le {x y hi : Int}
    (hx0 : 0 ≤ x) (hxhi : x ≤ hi) (hhi0 : 0 ≤ hi)
    (hy : -pow2 64 ≤ y ∧ y ≤ pow2 64) :
    -hi ≤ mulQ64 x y ∧ mulQ64 x y ≤ hi := by
  constructor
  · have hmono := mulQ64_mono_right (C := x) hx0 hy.1
    have hneg : mulQ64 x (-pow2 64) = -x := by
      have hf : -pow2 64 = (-1 : Int) * pow2 64 := by rw [Int.neg_one_mul]
      rw [hf, mulQ64_mul_pow2_64 x (-1)]
      rw [Int.mul_comm]
      simp
    rw [hneg] at hmono
    omega
  · by_cases hypos : 0 ≤ y
    · have h1 : mulQ64 x y ≤ mulQ64 hi y := mulQ64_mono_const hypos hxhi
      have h2 : mulQ64 hi y ≤ mulQ64 hi (pow2 64) :=
        mulQ64_mono_right hhi0 hy.2
      rw [mulQ64_right_pow2_64] at h2
      exact Int.le_trans h1 h2
    · have hyneg : y ≤ 0 := by omega
      have h1 : mulQ64 x y ≤ mulQ64 x 0 := mulQ64_mono_right hx0 hyneg
      rw [mulQ64_zero_right] at h1
      omega

theorem cmulRe_zero_im (x wr wi : Int) :
    cmulTwiddleRe 64 x 0 wr wi = mulQ64 x wr := by
  dsimp [cmulTwiddleRe, cmulRe, mulQ64, mulQ, roundTiesUp]
  rw [Int.zero_mul, Int.sub_zero]

theorem cmulIm_zero_di (x wr wi : Int) :
    cmulTwiddleIm 64 x 0 wr wi = mulQ64 x wi := by
  dsimp [cmulTwiddleIm, cmulIm, mulQ64, mulQ, roundTiesUp]
  rw [Int.zero_mul, Int.add_zero]

def m3Lo (F : Int) : State5 :=
  { c0 := mulQ64 2 F, c1 := 0, c2 := -mulQ64 3 F, c3 := -mulQ64 3 F, c4 := 0 }
def m3Hi (F : Int) : State5 :=
  { c0 := mulQ64 3 F, c1 := 0, c2 := mulQ64 3 F, c3 := mulQ64 3 F, c4 := 0 }

def m4Lo (F : Int) : State5 :=
  { c0 := 0, c1 := 0, c2 := -mulQ64 3 F, c3 := -mulQ64 3 F, c4 := 0 }
def m4Hi (F : Int) : State5 :=
  { c0 := pow2 63, c1 := 0, c2 := mulQ64 3 F, c3 := mulQ64 3 F, c4 := 0 }

def m5Lo (F : Int) : State5 :=
  { c0 := pow2 62, c1 := 0, c2 := -mulQ64 3 F, c3 := -mulQ64 3 F, c4 := 0 }
def m5Hi (F : Int) : State5 :=
  { c0 := pow2 70, c1 := 0, c2 := mulQ64 3 F, c3 := mulQ64 3 F, c4 := 0 }

def m6Lo (F : Int) : State5 :=
  { c0 := 0, c1 := 0, c2 := -mulQ64 3 F, c3 := -mulQ64 3 F, c4 := 0 }
def m6Hi (F : Int) : State5 :=
  { c0 := pow2 64, c1 := 0, c2 := mulQ64 3 F, c3 := mulQ64 3 F, c4 := 0 }

def m7Lo (F : Int) : State5 :=
  { c0 := -18, c1 := 0, c2 := -mulQ64 3 F, c3 := -mulQ64 3 F, c4 := 0 }
def m7Hi (F : Int) : State5 :=
  { c0 := pow2 64 + 19, c1 := 0, c2 := mulQ64 3 F, c3 := mulQ64 3 F, c4 := 0 }

theorem m_butterfly_transition {F wr wi : Int}
    (hF0 : 0 ≤ F) (hlo : 0 ≤ mulQ64 2 F)
    (hhi : mulQ64 3 F ≤ pow2 62)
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

theorem m_newton_transition {F : Int}
    (hlo : 0 ≤ mulQ64 2 F) (hhi : mulQ64 3 F ≤ pow2 62) :
    BoxStep (m3Lo F) (m3Hi F)
      (liftScalar (newtonRecipStep (pow2 64))) (m4Lo F) (m4Hi F) := by
  apply BoxStep_liftScalar
  · intro x h0 h1
    have h0' : 0 ≤ x := by dsimp [m3Lo] at h0; omega
    have hB : x ≤ pow2 62 := by dsimp [m3Hi] at h1; omega
    exact newtonRecipStep_bounds h0' hB
  all_goals rfl

theorem m_sqrt_transition (F : Int) :
    BoxStep (m4Lo F) (m4Hi F) (liftScalar sqrtNewtonModel)
      (m5Lo F) (m5Hi F) := by
  apply BoxStep_liftScalar
  · intro x h0 h1
    have h0' : 0 ≤ x := by dsimp [m4Lo] at h0; omega
    have hU : x ≤ pow2 69 := by
      dsimp [m4Hi] at h1
      have hle : pow2 63 ≤ pow2 69 := pow2_le_pow2 (by decide)
      omega
    exact sqrtNewtonModel_bounds h0' hU
  all_goals rfl

theorem m_invSigma_transition {F invSigma : Int}
    (hInv0 : 0 ≤ invSigma) (hInvLe : invSigma ≤ pow2 58) :
    BoxStep (m5Lo F) (m5Hi F)
      (liftScalar (fun v => mulQ64 v invSigma)) (m6Lo F) (m6Hi F) := by
  apply BoxStep_liftScalar
  · intro x h0 h1
    have hx0 : 0 ≤ x := by
      change pow2 62 ≤ x at h0
      have hp : (0 : Int) ≤ pow2 62 := Int.le_of_lt (pow2_pos 62)
      omega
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

theorem m_sampler_transition (F z0 : Int) (b : Bool)
    (hz0lo : 0 ≤ z0) (hz0hi : z0 ≤ 18) :
    BoxStep (m6Lo F) (m6Hi F) (samplerStep z0 b) (m7Lo F) (m7Hi F) := by
  intro s hs
  dsimp [InBox, m6Lo, m6Hi] at hs
  rcases hs with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  have hbase := baseSamplerSigned_range hz0lo hz0hi b
  dsimp [BoxStep, samplerStep, liftScalar, samplerzIntegerOut,
    m7Lo, m7Hi, InBox]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem m_boxWithin (w : Nat) (hw : 96 ≤ w) {F : Int}
    (hF0 : 0 ≤ F) (hhi : mulQ64 3 F ≤ pow2 62) :
    BoxWithin w g1Lo g1Hi ∧ BoxWithin w (h2Lo F) (h2Hi F) ∧
      BoxWithin w (m3Lo F) (m3Hi F) ∧ BoxWithin w (m4Lo F) (m4Hi F) ∧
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
  dsimp [g1Lo, g1Hi, h2Lo, h2Hi, m3Lo, m3Hi, m4Lo, m4Hi,
    m5Lo, m5Hi, m6Lo, m6Hi, m7Lo, m7Hi]
  have hd0 : divQRaw 20000 = 2 := by decide
  have hd1 : divQRaw 40000 = 3 := by decide
  rw [hd0, hd1]
  omega

theorem twiddle_trace_safe5 {w : Nat} {F invSigma wr wi z0 : Int}
    {s0 : State5} {b : Bool}
    (hs0 : InBox g0Lo g0Hi s0)
    (hF0 : 0 ≤ F) (hhi : mulQ64 3 F ≤ pow2 62)
    (hInv0 : 0 ≤ invSigma) (hInvLe : invSigma ≤ pow2 58)
    (hwrlo : -pow2 64 ≤ wr) (hwrhi : wr ≤ pow2 64)
    (hwilo : -pow2 64 ≤ wi) (hwihi : wi ≤ pow2 64)
    (hz0lo : 0 ≤ z0) (hz0hi : z0 ≤ 18)
    (hb1 : BoxWithin w g1Lo g1Hi)
    (hb2 : BoxWithin w (h2Lo F) (h2Hi F))
    (hb3 : BoxWithin w (m3Lo F) (m3Hi F))
    (hb4 : BoxWithin w (m4Lo F) (m4Hi F))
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
    m_butterfly_transition hF0 hlo hhi hwrlo hwrhi hwilo hwihi _ hs2
  have hs4 : InBox (m4Lo F) (m4Hi F)
      (liftScalar (newtonRecipStep (pow2 64))
        (butterflyStep wr wi
          (liftScalar (fun v => mulQ64 v F) (liftScalar divQRaw s0)))) :=
    m_newton_transition hlo hhi _ hs3
  have hs5 : InBox (m5Lo F) (m5Hi F)
      (liftScalar sqrtNewtonModel
        (liftScalar (newtonRecipStep (pow2 64))
          (butterflyStep wr wi
            (liftScalar (fun v => mulQ64 v F) (liftScalar divQRaw s0))))) :=
    m_sqrt_transition F _ hs4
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

theorem twiddle_trace_safe5_96 {F invSigma wr wi z0 : Int}
    {s0 : State5} {b : Bool}
    (hs0 : InBox g0Lo g0Hi s0)
    (hF0 : 0 ≤ F) (hhi : mulQ64 3 F ≤ pow2 62)
    (hInv0 : 0 ≤ invSigma) (hInvLe : invSigma ≤ pow2 58)
    (hwrlo : -pow2 64 ≤ wr) (hwrhi : wr ≤ pow2 64)
    (hwilo : -pow2 64 ≤ wi) (hwihi : wi ≤ pow2 64)
    (hz0lo : 0 ≤ z0) (hz0hi : z0 ≤ 18) :
    Safe5 96 s0
      (completePinnedChainSteps F (pow2 64) invSigma wr wi z0 b) := by
  have hb := m_boxWithin 96 (by decide) hF0 hhi
  exact twiddle_trace_safe5 hs0 hF0 hhi hInv0 hInvLe hwrlo hwrhi
    hwilo hwihi hz0lo hz0hi hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1
    hb.2.2.2.2.1 hb.2.2.2.2.2.1 hb.2.2.2.2.2.2

theorem twiddle_trace_safe5_128 {F invSigma wr wi z0 : Int}
    {s0 : State5} {b : Bool}
    (hs0 : InBox g0Lo g0Hi s0)
    (hF0 : 0 ≤ F) (hhi : mulQ64 3 F ≤ pow2 62)
    (hInv0 : 0 ≤ invSigma) (hInvLe : invSigma ≤ pow2 58)
    (hwrlo : -pow2 64 ≤ wr) (hwrhi : wr ≤ pow2 64)
    (hwilo : -pow2 64 ≤ wi) (hwihi : wi ≤ pow2 64)
    (hz0lo : 0 ≤ z0) (hz0hi : z0 ≤ 18) :
    Safe5 128 s0
      (completePinnedChainSteps F (pow2 64) invSigma wr wi z0 b) := by
  have hb := m_boxWithin 128 (by decide) hF0 hhi
  exact twiddle_trace_safe5 hs0 hF0 hhi hInv0 hInvLe hwrlo hwrhi
    hwilo hwihi hz0lo hz0hi hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1
    hb.2.2.2.2.1 hb.2.2.2.2.2.1 hb.2.2.2.2.2.2

theorem twiddle_trace_width_independent {F invSigma wr wi z0 : Int}
    {s0 : State5} {b : Bool}
    (hs0 : InBox g0Lo g0Hi s0)
    (hF0 : 0 ≤ F) (hhi : mulQ64 3 F ≤ pow2 62)
    (hInv0 : 0 ≤ invSigma) (hInvLe : invSigma ≤ pow2 58)
    (hwrlo : -pow2 64 ≤ wr) (hwrhi : wr ≤ pow2 64)
    (hwilo : -pow2 64 ≤ wi) (hwihi : wi ≤ pow2 64)
    (hz0lo : 0 ≤ z0) (hz0hi : z0 ≤ 18) :
    runWrapped5 96
        (completePinnedChainSteps F (pow2 64) invSigma wr wi z0 b) s0 =
      runWrapped5 128
        (completePinnedChainSteps F (pow2 64) invSigma wr wi z0 b) s0 :=
  completePinnedChain_width_independent
    (twiddle_trace_safe5_96 hs0 hF0 hhi hInv0 hInvLe hwrlo hwrhi hwilo hwihi hz0lo hz0hi)
    (twiddle_trace_safe5_128 hs0 hF0 hhi hInv0 hInvLe hwrlo hwrhi hwilo hwihi hz0lo hz0hi)

end FixedPoint
