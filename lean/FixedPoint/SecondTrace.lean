/-
  FixedPoint/SecondTrace.lean

  A second continuous box trace for the complete pinned chain using the
  upper certificate target multiplier F = 3500 * 2^64.  This extends the
  first trace (F = 2^64) to the gamma_FG upper target region.
-/

import FixedPoint.IntervalBridge

namespace FixedPoint

theorem BoxStep_liftScalar {f : Int → Int} {lo hi lo' hi' : State5}
    (hscalar : ∀ x, lo.c0 ≤ x → x ≤ hi.c0 →
      lo'.c0 ≤ f x ∧ f x ≤ hi'.c0)
    (hlo1 : lo'.c1 = lo.c1) (hhi1 : hi'.c1 = hi.c1)
    (hlo2 : lo'.c2 = lo.c2) (hhi2 : hi'.c2 = hi.c2)
    (hlo3 : lo'.c3 = lo.c3) (hhi3 : hi'.c3 = hi.c3)
    (hlo4 : lo'.c4 = lo.c4) (hhi4 : hi'.c4 = hi.c4) :
    BoxStep lo hi (liftScalar f) lo' hi' := by
  intro s hs
  rcases hs with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  dsimp [BoxStep, liftScalar, InBox]
  have hc := hscalar s.c0 h0 h1
  constructor
  · exact hc.1
  · constructor
    · exact hc.2
    · constructor
      · rw [hlo1]; exact h2
      · constructor
        · rw [hhi1]; exact h3
        · constructor
          · rw [hlo2]; exact h4
          · constructor
            · rw [hhi2]; exact h5
            · constructor
              · rw [hlo3]; exact h6
              · constructor
                · rw [hhi3]; exact h7
                · constructor
                  · rw [hlo4]; exact h8
                  · rw [hhi4]; exact h9

/-- Scalar bound for the Newton reciprocal step at x=2^64, derived from the
    existing box transition by placing y in lane c0 with zeros elsewhere. -/
theorem newtonRecipStep_bounds {y : Int} (hy0 : 0 ≤ y) (hyB : y ≤ pow2 62) :
    0 ≤ newtonRecipStep (pow2 64) y ∧
      newtonRecipStep (pow2 64) y ≤ pow2 63 := by
  let s : State5 := { c0 := y, c1 := 0, c2 := 0, c3 := 0, c4 := 0 }
  have hs : InBox recipBoxLo recipBoxHi s := by
    dsimp [InBox, recipBoxLo, recipBoxHi, s]
    refine ⟨hy0, hyB, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  have hout := newtonRecip_box_transition s hs
  dsimp [InBox, recipOutLo, recipOutHi, liftScalar] at hout
  exact ⟨hout.1, hout.2.1⟩

/-- Scalar bound for the inverse-sigma multiply. -/
theorem invSigma_scalar_bounds {x : Int}
    (h0 : pow2 62 ≤ x) (h1 : x ≤ pow2 70) :
    pow2 56 ≤ mulQ64 x invSigmaConst ∧ mulQ64 x invSigmaConst ≤ pow2 64 := by
  have hF : (0 : Int) ≤ invSigmaConst := by
    dsimp [invSigmaConst]
    have := pow2_pos 58
    omega
  constructor
  · have hlow := mulQ64_mono_const hF h0
    rw [mulQ64_invSigma_lower] at hlow
    exact hlow
  · have hhigh := mulQ64_mono_const hF h1
    rw [mulQ64_invSigma_upper] at hhigh
    exact hhigh

/-- Second-trace boxes. -/
def t2_0Lo : State5 := { c0 := 20000, c1 := 0, c2 := 0, c3 := 0, c4 := 0 }
def t2_0Hi : State5 := { c0 := 40000, c1 := 0, c2 := 0, c3 := 0, c4 := 0 }

def t2_1Lo : State5 :=
  { c0 := divQRaw 20000, c1 := 0, c2 := 0, c3 := 0, c4 := 0 }
def t2_1Hi : State5 :=
  { c0 := divQRaw 40000, c1 := 0, c2 := 0, c3 := 0, c4 := 0 }

def t2_2Lo : State5 := { c0 := 7000, c1 := 0, c2 := 0, c3 := 0, c4 := 0 }
def t2_2Hi : State5 := { c0 := 10500, c1 := 0, c2 := 0, c3 := 0, c4 := 0 }

def t2_3Lo : State5 :=
  { c0 := 7000, c1 := 0, c2 := 7000, c3 := 0, c4 := 0 }
def t2_3Hi : State5 :=
  { c0 := 10500, c1 := 0, c2 := 10500, c3 := 0, c4 := 0 }

def t2_4Lo : State5 :=
  { c0 := 0, c1 := 0, c2 := 7000, c3 := 0, c4 := 0 }
def t2_4Hi : State5 :=
  { c0 := pow2 63, c1 := 0, c2 := 10500, c3 := 0, c4 := 0 }

def t2_5Lo : State5 :=
  { c0 := pow2 62, c1 := 0, c2 := 7000, c3 := 0, c4 := 0 }
def t2_5Hi : State5 :=
  { c0 := pow2 70, c1 := 0, c2 := 10500, c3 := 0, c4 := 0 }

def t2_6Lo : State5 :=
  { c0 := pow2 56, c1 := 0, c2 := 7000, c3 := 0, c4 := 0 }
def t2_6Hi : State5 :=
  { c0 := pow2 64, c1 := 0, c2 := 10500, c3 := 0, c4 := 0 }

def t2_7Lo : State5 :=
  { c0 := pow2 56 - 18, c1 := 0, c2 := 7000, c3 := 0, c4 := 0 }
def t2_7Hi : State5 :=
  { c0 := pow2 64 - 18, c1 := 0, c2 := 10500, c3 := 0, c4 := 0 }

theorem t2_divQ_transition :
    BoxStep t2_0Lo t2_0Hi (liftScalar divQRaw) t2_1Lo t2_1Hi := by
  apply BoxStep_liftScalar (f := divQRaw)
  · intro x h0 h1
    exact ⟨divQRaw_mono h0, divQRaw_mono h1⟩
  all_goals rfl

theorem t2_mulF_transition :
    BoxStep t2_1Lo t2_1Hi
      (liftScalar (fun v => mulQ64 v targetF)) t2_2Lo t2_2Hi := by
  apply BoxStep_liftScalar
  · intro x h0 h1
    have hF : (0 : Int) ≤ targetF := by
      dsimp [targetF]
      exact Int.mul_nonneg (by decide : (0 : Int) ≤ 3500)
        (by have := pow2_pos 64; omega)
    have hlo := mulQ64_mono_const hF h0
    have hhi := mulQ64_mono_const hF h1
    have hd0 : divQRaw 20000 = 2 := by decide
    have hd1 : divQRaw 40000 = 3 := by decide
    have he0 : mulQ64 2 targetF = 7000 := by decide
    have he1 : mulQ64 3 targetF = 10500 := by decide
    dsimp [t2_1Lo] at hlo h0
    dsimp [t2_1Hi] at hhi h1
    dsimp [t2_2Lo, t2_2Hi]
    rw [hd0] at hlo
    rw [hd1] at hhi
    rw [he0] at hlo
    rw [he1] at hhi
    exact ⟨hlo, hhi⟩
  all_goals rfl

theorem t2_butterfly_transition :
    BoxStep t2_2Lo t2_2Hi (butterflyStep (pow2 64) 0) t2_3Lo t2_3Hi := by
  intro s hs
  dsimp [InBox, t2_2Lo, t2_2Hi] at hs
  rcases hs with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  have hc1 : s.c1 = 0 := by omega
  have hc2 : s.c2 = 0 := by omega
  have hc3 : s.c3 = 0 := by omega
  have hc4 : s.c4 = 0 := by omega
  dsimp [BoxStep, butterflyStep, butterfly, addRaw, subRaw,
    t2_3Lo, t2_3Hi, InBox]
  dsimp [cmulTwiddleRe, cmulTwiddleIm]
  rw [cmulRe_unit_twiddle, cmulIm_unit_twiddle]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem t2_newton_transition :
    BoxStep t2_3Lo t2_3Hi
      (liftScalar (newtonRecipStep (pow2 64))) t2_4Lo t2_4Hi := by
  apply BoxStep_liftScalar
  · intro x h0 h1
    have h0' : 0 ≤ x := by dsimp [t2_3Lo] at h0; omega
    have hB : x ≤ pow2 62 := by
      dsimp [t2_3Hi] at h1
      have hle : (10500 : Int) ≤ pow2 62 := by decide
      omega
    exact newtonRecipStep_bounds h0' hB
  all_goals rfl

theorem t2_sqrt_transition :
    BoxStep t2_4Lo t2_4Hi (liftScalar sqrtNewtonModel) t2_5Lo t2_5Hi := by
  apply BoxStep_liftScalar
  · intro x h0 h1
    have h0' : 0 ≤ x := by dsimp [t2_4Lo] at h0; omega
    have hU : x ≤ pow2 69 := by
      dsimp [t2_4Hi] at h1
      have hle : pow2 63 ≤ pow2 69 := pow2_le_pow2 (by decide)
      omega
    exact sqrtNewtonModel_bounds h0' hU
  all_goals rfl

theorem t2_invSigma_transition :
    BoxStep t2_5Lo t2_5Hi
      (liftScalar (fun v => mulQ64 v invSigmaConst)) t2_6Lo t2_6Hi := by
  apply BoxStep_liftScalar
  · intro x h0 h1
    exact invSigma_scalar_bounds h0 h1
  all_goals rfl

theorem t2_sampler_transition :
    BoxStep t2_6Lo t2_6Hi (samplerStep 18 false) t2_7Lo t2_7Hi := by
  intro s hs
  dsimp [InBox, t2_6Lo, t2_6Hi] at hs
  rcases hs with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  dsimp [BoxStep, samplerStep, liftScalar, samplerzIntegerOut,
    baseSamplerSigned, t2_7Lo, t2_7Hi, InBox]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem t2_1BoxWithin_96 : BoxWithin 96 t2_1Lo t2_1Hi := by
  unfold BoxWithin t2_1Lo t2_1Hi
  decide

theorem t2_2BoxWithin_96 : BoxWithin 96 t2_2Lo t2_2Hi := by
  unfold BoxWithin t2_2Lo t2_2Hi
  decide

theorem t2_3BoxWithin_96 : BoxWithin 96 t2_3Lo t2_3Hi := by
  unfold BoxWithin t2_3Lo t2_3Hi
  decide

theorem t2_4BoxWithin_96 : BoxWithin 96 t2_4Lo t2_4Hi := by
  unfold BoxWithin t2_4Lo t2_4Hi
  decide

theorem t2_5BoxWithin_96 : BoxWithin 96 t2_5Lo t2_5Hi := by
  unfold BoxWithin t2_5Lo t2_5Hi
  decide

theorem t2_6BoxWithin_96 : BoxWithin 96 t2_6Lo t2_6Hi := by
  unfold BoxWithin t2_6Lo t2_6Hi
  decide

theorem t2_7BoxWithin_96 : BoxWithin 96 t2_7Lo t2_7Hi := by
  unfold BoxWithin t2_7Lo t2_7Hi
  decide








theorem t2_boxWithin_96 :
    BoxWithin 96 t2_1Lo t2_1Hi ∧ BoxWithin 96 t2_2Lo t2_2Hi ∧
      BoxWithin 96 t2_3Lo t2_3Hi ∧ BoxWithin 96 t2_4Lo t2_4Hi ∧
      BoxWithin 96 t2_5Lo t2_5Hi ∧ BoxWithin 96 t2_6Lo t2_6Hi ∧
      BoxWithin 96 t2_7Lo t2_7Hi :=
  ⟨t2_1BoxWithin_96, t2_2BoxWithin_96, t2_3BoxWithin_96,
    t2_4BoxWithin_96, t2_5BoxWithin_96, t2_6BoxWithin_96,
    t2_7BoxWithin_96⟩

theorem t2_1BoxWithin_128 : BoxWithin 128 t2_1Lo t2_1Hi := by
  unfold BoxWithin t2_1Lo t2_1Hi
  decide

theorem t2_2BoxWithin_128 : BoxWithin 128 t2_2Lo t2_2Hi := by
  unfold BoxWithin t2_2Lo t2_2Hi
  decide

theorem t2_3BoxWithin_128 : BoxWithin 128 t2_3Lo t2_3Hi := by
  unfold BoxWithin t2_3Lo t2_3Hi
  decide

theorem t2_4BoxWithin_128 : BoxWithin 128 t2_4Lo t2_4Hi := by
  unfold BoxWithin t2_4Lo t2_4Hi
  decide

theorem t2_5BoxWithin_128 : BoxWithin 128 t2_5Lo t2_5Hi := by
  unfold BoxWithin t2_5Lo t2_5Hi
  decide

theorem t2_6BoxWithin_128 : BoxWithin 128 t2_6Lo t2_6Hi := by
  unfold BoxWithin t2_6Lo t2_6Hi
  decide

theorem t2_7BoxWithin_128 : BoxWithin 128 t2_7Lo t2_7Hi := by
  unfold BoxWithin t2_7Lo t2_7Hi
  decide








theorem t2_boxWithin_128 :
    BoxWithin 128 t2_1Lo t2_1Hi ∧ BoxWithin 128 t2_2Lo t2_2Hi ∧
      BoxWithin 128 t2_3Lo t2_3Hi ∧ BoxWithin 128 t2_4Lo t2_4Hi ∧
      BoxWithin 128 t2_5Lo t2_5Hi ∧ BoxWithin 128 t2_6Lo t2_6Hi ∧
      BoxWithin 128 t2_7Lo t2_7Hi :=
  ⟨t2_1BoxWithin_128, t2_2BoxWithin_128, t2_3BoxWithin_128,
    t2_4BoxWithin_128, t2_5BoxWithin_128, t2_6BoxWithin_128,
    t2_7BoxWithin_128⟩

theorem second_trace_safe5 {w : Nat} {s0 : State5}
    (hs0 : InBox t2_0Lo t2_0Hi s0)
    (hb1 : BoxWithin w t2_1Lo t2_1Hi)
    (hb2 : BoxWithin w t2_2Lo t2_2Hi)
    (hb3 : BoxWithin w t2_3Lo t2_3Hi)
    (hb4 : BoxWithin w t2_4Lo t2_4Hi)
    (hb5 : BoxWithin w t2_5Lo t2_5Hi)
    (hb6 : BoxWithin w t2_6Lo t2_6Hi)
    (hb7 : BoxWithin w t2_7Lo t2_7Hi) :
    Safe5 w s0
      (completePinnedChainSteps targetF (pow2 64) invSigmaConst
        (pow2 64) 0 18 false) := by
  -- Expand the chain and compose the seven box transitions.
  have hs1 : InBox t2_1Lo t2_1Hi (liftScalar divQRaw s0) := t2_divQ_transition s0 hs0
  have hs2 : InBox t2_2Lo t2_2Hi
      (liftScalar (fun v => mulQ64 v targetF) (liftScalar divQRaw s0)) :=
    t2_mulF_transition _ hs1
  have hs3 : InBox t2_3Lo t2_3Hi
      (butterflyStep (pow2 64) 0
        (liftScalar (fun v => mulQ64 v targetF) (liftScalar divQRaw s0))) :=
    t2_butterfly_transition _ hs2
  have hs4 : InBox t2_4Lo t2_4Hi
      (liftScalar (newtonRecipStep (pow2 64))
        (butterflyStep (pow2 64) 0
          (liftScalar (fun v => mulQ64 v targetF) (liftScalar divQRaw s0)))) :=
    t2_newton_transition _ hs3
  have hs5 : InBox t2_5Lo t2_5Hi
      (liftScalar sqrtNewtonModel
        (liftScalar (newtonRecipStep (pow2 64))
          (butterflyStep (pow2 64) 0
            (liftScalar (fun v => mulQ64 v targetF) (liftScalar divQRaw s0))))) :=
    t2_sqrt_transition _ hs4
  have hs6 : InBox t2_6Lo t2_6Hi
      (liftScalar (fun v => mulQ64 v invSigmaConst)
        (liftScalar sqrtNewtonModel
          (liftScalar (newtonRecipStep (pow2 64))
            (butterflyStep (pow2 64) 0
              (liftScalar (fun v => mulQ64 v targetF) (liftScalar divQRaw s0)))))) :=
    t2_invSigma_transition _ hs5
  have hs7 : InBox t2_7Lo t2_7Hi
      (samplerStep 18 false
        (liftScalar (fun v => mulQ64 v invSigmaConst)
          (liftScalar sqrtNewtonModel
            (liftScalar (newtonRecipStep (pow2 64))
              (butterflyStep (pow2 64) 0
                (liftScalar (fun v => mulQ64 v targetF) (liftScalar divQRaw s0))))))) :=
    t2_sampler_transition _ hs6
  let x1 := liftScalar divQRaw s0
  let x2 := liftScalar (fun v => mulQ64 v targetF) x1
  let x3 := butterflyStep (pow2 64) 0 x2
  let x4 := liftScalar (newtonRecipStep (pow2 64)) x3
  let x5 := liftScalar sqrtNewtonModel x4
  let x6 := liftScalar (fun v => mulQ64 v invSigmaConst) x5
  let x7 := samplerStep 18 false x6
  have h1 : Rep5 w x1 := rep5_of_inBox hs1 hb1
  have h2 : Rep5 w x2 := rep5_of_inBox hs2 hb2
  have h3 : Rep5 w x3 := rep5_of_inBox hs3 hb3
  have h4 : Rep5 w x4 := rep5_of_inBox hs4 hb4
  have h5 : Rep5 w x5 := rep5_of_inBox hs5 hb5
  have h6 : Rep5 w x6 := rep5_of_inBox hs6 hb6
  have h7 : Rep5 w x7 := rep5_of_inBox hs7 hb7
  have H7 : Safe5 w x7 [] := Safe5.nil h7
  have H6 : Safe5 w x6 [samplerStep 18 false] := Safe5.cons h7 H7
  have H5 : Safe5 w x5 [liftScalar (fun v => mulQ64 v invSigmaConst),
      samplerStep 18 false] := Safe5.cons h6 H6
  have H4 : Safe5 w x4 [liftScalar sqrtNewtonModel,
      liftScalar (fun v => mulQ64 v invSigmaConst),
      samplerStep 18 false] := Safe5.cons h5 H5
  have H3 : Safe5 w x3 [liftScalar (newtonRecipStep (pow2 64)),
      liftScalar sqrtNewtonModel,
      liftScalar (fun v => mulQ64 v invSigmaConst),
      samplerStep 18 false] := Safe5.cons h4 H4
  have H2 : Safe5 w x2 [butterflyStep (pow2 64) 0,
      liftScalar (newtonRecipStep (pow2 64)),
      liftScalar sqrtNewtonModel,
      liftScalar (fun v => mulQ64 v invSigmaConst),
      samplerStep 18 false] := Safe5.cons h3 H3
  have H1 : Safe5 w x1 [liftScalar (fun v => mulQ64 v targetF),
      butterflyStep (pow2 64) 0,
      liftScalar (newtonRecipStep (pow2 64)),
      liftScalar sqrtNewtonModel,
      liftScalar (fun v => mulQ64 v invSigmaConst),
      samplerStep 18 false] := Safe5.cons h2 H2
  exact Safe5.cons h1 H1

theorem second_trace_safe5_96 {s0 : State5}
    (hs0 : InBox t2_0Lo t2_0Hi s0) :
    Safe5 96 s0
      (completePinnedChainSteps targetF (pow2 64) invSigmaConst
        (pow2 64) 0 18 false) := by
  have hb := t2_boxWithin_96
  exact second_trace_safe5 hs0 hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1
    hb.2.2.2.2.1 hb.2.2.2.2.2.1 hb.2.2.2.2.2.2

theorem second_trace_safe5_128 {s0 : State5}
    (hs0 : InBox t2_0Lo t2_0Hi s0) :
    Safe5 128 s0
      (completePinnedChainSteps targetF (pow2 64) invSigmaConst
        (pow2 64) 0 18 false) := by
  have hb := t2_boxWithin_128
  exact second_trace_safe5 hs0 hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1
    hb.2.2.2.2.1 hb.2.2.2.2.2.1 hb.2.2.2.2.2.2

theorem second_trace_width_independent {s0 : State5}
    (hs0 : InBox t2_0Lo t2_0Hi s0) :
    runWrapped5 96
        (completePinnedChainSteps targetF (pow2 64) invSigmaConst
          (pow2 64) 0 18 false) s0 =
      runWrapped5 128
        (completePinnedChainSteps targetF (pow2 64) invSigmaConst
          (pow2 64) 0 18 false) s0 :=
  completePinnedChain_width_independent
    (second_trace_safe5_96 hs0) (second_trace_safe5_128 hs0)

end FixedPoint
