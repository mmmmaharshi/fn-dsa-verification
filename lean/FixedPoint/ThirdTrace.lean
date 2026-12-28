/-
  FixedPoint/ThirdTrace.lean

  A third continuous box trace for the complete pinned chain using the
  Falcon-1024 certificate multiplier F = 7365 * 2^64 and sampler branch
  b = true.  The input box is the same c0 range [20000, 40000] as the
  second trace.
-/

import FixedPoint.SecondTrace

namespace FixedPoint

/-- Falcon-1024 certificate target multiplier. -/
def targetF1024 : Int := 7365 * pow2 64

/-- Third-trace boxes. -/
def t3_0Lo : State5 := { c0 := 20000, c1 := 0, c2 := 0, c3 := 0, c4 := 0 }
def t3_0Hi : State5 := { c0 := 40000, c1 := 0, c2 := 0, c3 := 0, c4 := 0 }

def t3_1Lo : State5 :=
  { c0 := divQRaw 20000, c1 := 0, c2 := 0, c3 := 0, c4 := 0 }
def t3_1Hi : State5 :=
  { c0 := divQRaw 40000, c1 := 0, c2 := 0, c3 := 0, c4 := 0 }

def t3_2Lo : State5 := { c0 := 14730, c1 := 0, c2 := 0, c3 := 0, c4 := 0 }
def t3_2Hi : State5 := { c0 := 22095, c1 := 0, c2 := 0, c3 := 0, c4 := 0 }

def t3_3Lo : State5 :=
  { c0 := 14730, c1 := 0, c2 := 14730, c3 := 0, c4 := 0 }
def t3_3Hi : State5 :=
  { c0 := 22095, c1 := 0, c2 := 22095, c3 := 0, c4 := 0 }

def t3_4Lo : State5 :=
  { c0 := 0, c1 := 0, c2 := 14730, c3 := 0, c4 := 0 }
def t3_4Hi : State5 :=
  { c0 := pow2 63, c1 := 0, c2 := 22095, c3 := 0, c4 := 0 }

def t3_5Lo : State5 :=
  { c0 := pow2 62, c1 := 0, c2 := 14730, c3 := 0, c4 := 0 }
def t3_5Hi : State5 :=
  { c0 := pow2 70, c1 := 0, c2 := 22095, c3 := 0, c4 := 0 }

def t3_6Lo : State5 :=
  { c0 := pow2 56, c1 := 0, c2 := 14730, c3 := 0, c4 := 0 }
def t3_6Hi : State5 :=
  { c0 := pow2 64, c1 := 0, c2 := 22095, c3 := 0, c4 := 0 }

def t3_7Lo : State5 :=
  { c0 := pow2 56 + 19, c1 := 0, c2 := 14730, c3 := 0, c4 := 0 }
def t3_7Hi : State5 :=
  { c0 := pow2 64 + 19, c1 := 0, c2 := 22095, c3 := 0, c4 := 0 }

theorem t3_divQ_transition :
    BoxStep t3_0Lo t3_0Hi (liftScalar divQRaw) t3_1Lo t3_1Hi := by
  apply BoxStep_liftScalar (f := divQRaw)
  · intro x h0 h1
    exact ⟨divQRaw_mono h0, divQRaw_mono h1⟩
  all_goals rfl

theorem t3_mulF_transition :
    BoxStep t3_1Lo t3_1Hi
      (liftScalar (fun v => mulQ64 v targetF1024)) t3_2Lo t3_2Hi := by
  apply BoxStep_liftScalar
  · intro x h0 h1
    have hF : (0 : Int) ≤ targetF1024 := by
      dsimp [targetF1024]
      exact Int.mul_nonneg (by decide : (0 : Int) ≤ 7365)
        (by have := pow2_pos 64; omega)
    have hlo := mulQ64_mono_const hF h0
    have hhi := mulQ64_mono_const hF h1
    have hd0 : divQRaw 20000 = 2 := by decide
    have hd1 : divQRaw 40000 = 3 := by decide
    have he0 : mulQ64 2 targetF1024 = 14730 := by decide
    have he1 : mulQ64 3 targetF1024 = 22095 := by decide
    dsimp [t3_1Lo] at hlo h0
    dsimp [t3_1Hi] at hhi h1
    dsimp [t3_2Lo, t3_2Hi]
    rw [hd0] at hlo
    rw [hd1] at hhi
    rw [he0] at hlo
    rw [he1] at hhi
    exact ⟨hlo, hhi⟩
  all_goals rfl

theorem t3_butterfly_transition :
    BoxStep t3_2Lo t3_2Hi (butterflyStep (pow2 64) 0) t3_3Lo t3_3Hi := by
  intro s hs
  dsimp [InBox, t3_2Lo, t3_2Hi] at hs
  rcases hs with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  have hc1 : s.c1 = 0 := by omega
  have hc2 : s.c2 = 0 := by omega
  have hc3 : s.c3 = 0 := by omega
  have hc4 : s.c4 = 0 := by omega
  dsimp [BoxStep, butterflyStep, butterfly, addRaw, subRaw,
    t3_3Lo, t3_3Hi, InBox]
  dsimp [cmulTwiddleRe, cmulTwiddleIm]
  rw [cmulRe_unit_twiddle, cmulIm_unit_twiddle]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem t3_newton_transition :
    BoxStep t3_3Lo t3_3Hi
      (liftScalar (newtonRecipStep (pow2 64))) t3_4Lo t3_4Hi := by
  apply BoxStep_liftScalar
  · intro x h0 h1
    have h0' : 0 ≤ x := by dsimp [t3_3Lo] at h0; omega
    have hB : x ≤ pow2 62 := by
      dsimp [t3_3Hi] at h1
      have hle : (22095 : Int) ≤ pow2 62 := by decide
      omega
    exact newtonRecipStep_bounds h0' hB
  all_goals rfl

theorem t3_sqrt_transition :
    BoxStep t3_4Lo t3_4Hi (liftScalar sqrtNewtonModel) t3_5Lo t3_5Hi := by
  apply BoxStep_liftScalar
  · intro x h0 h1
    have h0' : 0 ≤ x := by dsimp [t3_4Lo] at h0; omega
    have hU : x ≤ pow2 69 := by
      dsimp [t3_4Hi] at h1
      have hle : pow2 63 ≤ pow2 69 := pow2_le_pow2 (by decide)
      omega
    exact sqrtNewtonModel_bounds h0' hU
  all_goals rfl

theorem t3_invSigma_transition :
    BoxStep t3_5Lo t3_5Hi
      (liftScalar (fun v => mulQ64 v invSigmaConst)) t3_6Lo t3_6Hi := by
  apply BoxStep_liftScalar
  · intro x h0 h1
    exact invSigma_scalar_bounds h0 h1
  all_goals rfl

theorem t3_sampler_transition :
    BoxStep t3_6Lo t3_6Hi (samplerStep 18 true) t3_7Lo t3_7Hi := by
  intro s hs
  dsimp [InBox, t3_6Lo, t3_6Hi] at hs
  rcases hs with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  dsimp [BoxStep, samplerStep, liftScalar, samplerzIntegerOut,
    baseSamplerSigned, t3_7Lo, t3_7Hi, InBox]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem t3_1BoxWithin_96 : BoxWithin 96 t3_1Lo t3_1Hi := by
  unfold BoxWithin t3_1Lo t3_1Hi
  decide

theorem t3_2BoxWithin_96 : BoxWithin 96 t3_2Lo t3_2Hi := by
  unfold BoxWithin t3_2Lo t3_2Hi
  decide

theorem t3_3BoxWithin_96 : BoxWithin 96 t3_3Lo t3_3Hi := by
  unfold BoxWithin t3_3Lo t3_3Hi
  decide

theorem t3_4BoxWithin_96 : BoxWithin 96 t3_4Lo t3_4Hi := by
  unfold BoxWithin t3_4Lo t3_4Hi
  decide

theorem t3_5BoxWithin_96 : BoxWithin 96 t3_5Lo t3_5Hi := by
  unfold BoxWithin t3_5Lo t3_5Hi
  decide

theorem t3_6BoxWithin_96 : BoxWithin 96 t3_6Lo t3_6Hi := by
  unfold BoxWithin t3_6Lo t3_6Hi
  decide

theorem t3_7BoxWithin_96 : BoxWithin 96 t3_7Lo t3_7Hi := by
  unfold BoxWithin t3_7Lo t3_7Hi
  decide








theorem t3_boxWithin_96 :
    BoxWithin 96 t3_1Lo t3_1Hi ∧ BoxWithin 96 t3_2Lo t3_2Hi ∧
      BoxWithin 96 t3_3Lo t3_3Hi ∧ BoxWithin 96 t3_4Lo t3_4Hi ∧
      BoxWithin 96 t3_5Lo t3_5Hi ∧ BoxWithin 96 t3_6Lo t3_6Hi ∧
      BoxWithin 96 t3_7Lo t3_7Hi :=
  ⟨t3_1BoxWithin_96, t3_2BoxWithin_96, t3_3BoxWithin_96,
    t3_4BoxWithin_96, t3_5BoxWithin_96, t3_6BoxWithin_96,
    t3_7BoxWithin_96⟩

theorem t3_1BoxWithin_128 : BoxWithin 128 t3_1Lo t3_1Hi := by
  unfold BoxWithin t3_1Lo t3_1Hi
  decide

theorem t3_2BoxWithin_128 : BoxWithin 128 t3_2Lo t3_2Hi := by
  unfold BoxWithin t3_2Lo t3_2Hi
  decide

theorem t3_3BoxWithin_128 : BoxWithin 128 t3_3Lo t3_3Hi := by
  unfold BoxWithin t3_3Lo t3_3Hi
  decide

theorem t3_4BoxWithin_128 : BoxWithin 128 t3_4Lo t3_4Hi := by
  unfold BoxWithin t3_4Lo t3_4Hi
  decide

theorem t3_5BoxWithin_128 : BoxWithin 128 t3_5Lo t3_5Hi := by
  unfold BoxWithin t3_5Lo t3_5Hi
  decide

theorem t3_6BoxWithin_128 : BoxWithin 128 t3_6Lo t3_6Hi := by
  unfold BoxWithin t3_6Lo t3_6Hi
  decide

theorem t3_7BoxWithin_128 : BoxWithin 128 t3_7Lo t3_7Hi := by
  unfold BoxWithin t3_7Lo t3_7Hi
  decide








theorem t3_boxWithin_128 :
    BoxWithin 128 t3_1Lo t3_1Hi ∧ BoxWithin 128 t3_2Lo t3_2Hi ∧
      BoxWithin 128 t3_3Lo t3_3Hi ∧ BoxWithin 128 t3_4Lo t3_4Hi ∧
      BoxWithin 128 t3_5Lo t3_5Hi ∧ BoxWithin 128 t3_6Lo t3_6Hi ∧
      BoxWithin 128 t3_7Lo t3_7Hi :=
  ⟨t3_1BoxWithin_128, t3_2BoxWithin_128, t3_3BoxWithin_128,
    t3_4BoxWithin_128, t3_5BoxWithin_128, t3_6BoxWithin_128,
    t3_7BoxWithin_128⟩

theorem third_trace_safe5 {w : Nat} {s0 : State5}
    (hs0 : InBox t3_0Lo t3_0Hi s0)
    (hb1 : BoxWithin w t3_1Lo t3_1Hi)
    (hb2 : BoxWithin w t3_2Lo t3_2Hi)
    (hb3 : BoxWithin w t3_3Lo t3_3Hi)
    (hb4 : BoxWithin w t3_4Lo t3_4Hi)
    (hb5 : BoxWithin w t3_5Lo t3_5Hi)
    (hb6 : BoxWithin w t3_6Lo t3_6Hi)
    (hb7 : BoxWithin w t3_7Lo t3_7Hi) :
    Safe5 w s0
      (completePinnedChainSteps targetF1024 (pow2 64) invSigmaConst
        (pow2 64) 0 18 true) := by
  -- Expand the chain and compose the seven box transitions.
  have hs1 : InBox t3_1Lo t3_1Hi (liftScalar divQRaw s0) := t3_divQ_transition s0 hs0
  have hs2 : InBox t3_2Lo t3_2Hi
      (liftScalar (fun v => mulQ64 v targetF1024) (liftScalar divQRaw s0)) :=
    t3_mulF_transition _ hs1
  have hs3 : InBox t3_3Lo t3_3Hi
      (butterflyStep (pow2 64) 0
        (liftScalar (fun v => mulQ64 v targetF1024) (liftScalar divQRaw s0))) :=
    t3_butterfly_transition _ hs2
  have hs4 : InBox t3_4Lo t3_4Hi
      (liftScalar (newtonRecipStep (pow2 64))
        (butterflyStep (pow2 64) 0
          (liftScalar (fun v => mulQ64 v targetF1024) (liftScalar divQRaw s0)))) :=
    t3_newton_transition _ hs3
  have hs5 : InBox t3_5Lo t3_5Hi
      (liftScalar sqrtNewtonModel
        (liftScalar (newtonRecipStep (pow2 64))
          (butterflyStep (pow2 64) 0
            (liftScalar (fun v => mulQ64 v targetF1024) (liftScalar divQRaw s0))))) :=
    t3_sqrt_transition _ hs4
  have hs6 : InBox t3_6Lo t3_6Hi
      (liftScalar (fun v => mulQ64 v invSigmaConst)
        (liftScalar sqrtNewtonModel
          (liftScalar (newtonRecipStep (pow2 64))
            (butterflyStep (pow2 64) 0
              (liftScalar (fun v => mulQ64 v targetF1024) (liftScalar divQRaw s0)))))) :=
    t3_invSigma_transition _ hs5
  have hs7 : InBox t3_7Lo t3_7Hi
      (samplerStep 18 true
        (liftScalar (fun v => mulQ64 v invSigmaConst)
          (liftScalar sqrtNewtonModel
            (liftScalar (newtonRecipStep (pow2 64))
              (butterflyStep (pow2 64) 0
                (liftScalar (fun v => mulQ64 v targetF1024) (liftScalar divQRaw s0))))))) :=
    t3_sampler_transition _ hs6
  let x1 := liftScalar divQRaw s0
  let x2 := liftScalar (fun v => mulQ64 v targetF1024) x1
  let x3 := butterflyStep (pow2 64) 0 x2
  let x4 := liftScalar (newtonRecipStep (pow2 64)) x3
  let x5 := liftScalar sqrtNewtonModel x4
  let x6 := liftScalar (fun v => mulQ64 v invSigmaConst) x5
  let x7 := samplerStep 18 true x6
  have h1 : Rep5 w x1 := rep5_of_inBox hs1 hb1
  have h2 : Rep5 w x2 := rep5_of_inBox hs2 hb2
  have h3 : Rep5 w x3 := rep5_of_inBox hs3 hb3
  have h4 : Rep5 w x4 := rep5_of_inBox hs4 hb4
  have h5 : Rep5 w x5 := rep5_of_inBox hs5 hb5
  have h6 : Rep5 w x6 := rep5_of_inBox hs6 hb6
  have h7 : Rep5 w x7 := rep5_of_inBox hs7 hb7
  have H7 : Safe5 w x7 [] := Safe5.nil h7
  have H6 : Safe5 w x6 [samplerStep 18 true] := Safe5.cons h7 H7
  have H5 : Safe5 w x5 [liftScalar (fun v => mulQ64 v invSigmaConst),
      samplerStep 18 true] := Safe5.cons h6 H6
  have H4 : Safe5 w x4 [liftScalar sqrtNewtonModel,
      liftScalar (fun v => mulQ64 v invSigmaConst),
      samplerStep 18 true] := Safe5.cons h5 H5
  have H3 : Safe5 w x3 [liftScalar (newtonRecipStep (pow2 64)),
      liftScalar sqrtNewtonModel,
      liftScalar (fun v => mulQ64 v invSigmaConst),
      samplerStep 18 true] := Safe5.cons h4 H4
  have H2 : Safe5 w x2 [butterflyStep (pow2 64) 0,
      liftScalar (newtonRecipStep (pow2 64)),
      liftScalar sqrtNewtonModel,
      liftScalar (fun v => mulQ64 v invSigmaConst),
      samplerStep 18 true] := Safe5.cons h3 H3
  have H1 : Safe5 w x1 [liftScalar (fun v => mulQ64 v targetF1024),
      butterflyStep (pow2 64) 0,
      liftScalar (newtonRecipStep (pow2 64)),
      liftScalar sqrtNewtonModel,
      liftScalar (fun v => mulQ64 v invSigmaConst),
      samplerStep 18 true] := Safe5.cons h2 H2
  exact Safe5.cons h1 H1

theorem third_trace_safe5_96 {s0 : State5}
    (hs0 : InBox t3_0Lo t3_0Hi s0) :
    Safe5 96 s0
      (completePinnedChainSteps targetF1024 (pow2 64) invSigmaConst
        (pow2 64) 0 18 true) := by
  have hb := t3_boxWithin_96
  exact third_trace_safe5 hs0 hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1
    hb.2.2.2.2.1 hb.2.2.2.2.2.1 hb.2.2.2.2.2.2

theorem third_trace_safe5_128 {s0 : State5}
    (hs0 : InBox t3_0Lo t3_0Hi s0) :
    Safe5 128 s0
      (completePinnedChainSteps targetF1024 (pow2 64) invSigmaConst
        (pow2 64) 0 18 true) := by
  have hb := t3_boxWithin_128
  exact third_trace_safe5 hs0 hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1
    hb.2.2.2.2.1 hb.2.2.2.2.2.1 hb.2.2.2.2.2.2

theorem third_trace_width_independent {s0 : State5}
    (hs0 : InBox t3_0Lo t3_0Hi s0) :
    runWrapped5 96
        (completePinnedChainSteps targetF1024 (pow2 64) invSigmaConst
          (pow2 64) 0 18 true) s0 =
      runWrapped5 128
        (completePinnedChainSteps targetF1024 (pow2 64) invSigmaConst
          (pow2 64) 0 18 true) s0 :=
  completePinnedChain_width_independent
    (third_trace_safe5_96 hs0) (third_trace_safe5_128 hs0)

end FixedPoint
