/-
  FixedPoint/GeneralTraceArbitrary.lean

  Safe5 trace for an arbitrary non-negative target multiplier F (not
  restricted to a multiple of 2^64), assuming the target output stays
  within the Newton reciprocal domain.
-/

import FixedPoint.GeneralTrace

namespace FixedPoint

theorem mulQ64_nonneg {x F : Int} (hx : 0 ≤ x) (hF : 0 ≤ F) :
    0 ≤ mulQ64 x F := by
  dsimp [mulQ64, mulQ, roundTiesUp]
  apply Int.fdiv_nonneg
  · exact Int.add_nonneg (Int.mul_nonneg hx hF)
      (Int.le_of_lt (pow2_pos (64 - 1)))
  · exact Int.le_of_lt (pow2_pos 64)

def h2Lo (F : Int) : State5 :=
  { c0 := mulQ64 2 F, c1 := 0, c2 := 0, c3 := 0, c4 := 0 }
def h2Hi (F : Int) : State5 :=
  { c0 := mulQ64 3 F, c1 := 0, c2 := 0, c3 := 0, c4 := 0 }

def h3Lo (F : Int) : State5 :=
  { c0 := mulQ64 2 F, c1 := 0, c2 := mulQ64 2 F, c3 := 0, c4 := 0 }
def h3Hi (F : Int) : State5 :=
  { c0 := mulQ64 3 F, c1 := 0, c2 := mulQ64 3 F, c3 := 0, c4 := 0 }

def h4Lo (F : Int) : State5 :=
  { c0 := 0, c1 := 0, c2 := mulQ64 2 F, c3 := 0, c4 := 0 }
def h4Hi (F : Int) : State5 :=
  { c0 := pow2 63, c1 := 0, c2 := mulQ64 3 F, c3 := 0, c4 := 0 }

def h5Lo (F : Int) : State5 :=
  { c0 := pow2 62, c1 := 0, c2 := mulQ64 2 F, c3 := 0, c4 := 0 }
def h5Hi (F : Int) : State5 :=
  { c0 := pow2 70, c1 := 0, c2 := mulQ64 3 F, c3 := 0, c4 := 0 }

def h6Lo (F : Int) : State5 :=
  { c0 := pow2 56, c1 := 0, c2 := mulQ64 2 F, c3 := 0, c4 := 0 }
def h6Hi (F : Int) : State5 :=
  { c0 := pow2 64, c1 := 0, c2 := mulQ64 3 F, c3 := 0, c4 := 0 }

def h7Lo (F : Int) : State5 :=
  { c0 := pow2 56 - 18, c1 := 0, c2 := mulQ64 2 F, c3 := 0, c4 := 0 }
def h7Hi (F : Int) : State5 :=
  { c0 := pow2 64 + 19, c1 := 0, c2 := mulQ64 3 F, c3 := 0, c4 := 0 }

theorem h_mulF_transition {F : Int} (hF0 : 0 ≤ F) :
    BoxStep g1Lo g1Hi
      (liftScalar (fun v => mulQ64 v F)) (h2Lo F) (h2Hi F) := by
  apply BoxStep_liftScalar
  · intro x h0 h1
    have hd0 : divQRaw 20000 = 2 := by decide
    have hd1 : divQRaw 40000 = 3 := by decide
    dsimp [g1Lo] at h0
    dsimp [g1Hi] at h1
    rw [hd0] at h0
    rw [hd1] at h1
    dsimp [h2Lo, h2Hi]
    exact ⟨mulQ64_mono_const hF0 h0, mulQ64_mono_const hF0 h1⟩
  all_goals rfl

theorem h_butterfly_transition (F : Int) :
    BoxStep (h2Lo F) (h2Hi F) (butterflyStep (pow2 64) 0)
      (h3Lo F) (h3Hi F) := by
  intro s hs
  dsimp [InBox, h2Lo, h2Hi] at hs
  rcases hs with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  have hc1 : s.c1 = 0 := by omega
  have hc2 : s.c2 = 0 := by omega
  have hc3 : s.c3 = 0 := by omega
  have hc4 : s.c4 = 0 := by omega
  dsimp [BoxStep, butterflyStep, butterfly, addRaw, subRaw,
    h3Lo, h3Hi, InBox]
  dsimp [cmulTwiddleRe, cmulTwiddleIm]
  rw [cmulRe_unit_twiddle, cmulIm_unit_twiddle]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem h_newton_transition {F : Int}
    (hlo : 0 ≤ mulQ64 2 F) (hhi : mulQ64 3 F ≤ pow2 62) :
    BoxStep (h3Lo F) (h3Hi F)
      (liftScalar (newtonRecipStep (pow2 64))) (h4Lo F) (h4Hi F) := by
  apply BoxStep_liftScalar
  · intro x h0 h1
    have h0' : 0 ≤ x := by dsimp [h3Lo] at h0; omega
    have hB : x ≤ pow2 62 := by dsimp [h3Hi] at h1; omega
    exact newtonRecipStep_bounds h0' hB
  all_goals rfl

theorem h_sqrt_transition (F : Int) :
    BoxStep (h4Lo F) (h4Hi F) (liftScalar sqrtNewtonModel)
      (h5Lo F) (h5Hi F) := by
  apply BoxStep_liftScalar
  · intro x h0 h1
    have h0' : 0 ≤ x := by dsimp [h4Lo] at h0; omega
    have hU : x ≤ pow2 69 := by
      dsimp [h4Hi] at h1
      have hle : pow2 63 ≤ pow2 69 := pow2_le_pow2 (by decide)
      omega
    exact sqrtNewtonModel_bounds h0' hU
  all_goals rfl

theorem h_invSigma_transition (F : Int) :
    BoxStep (h5Lo F) (h5Hi F)
      (liftScalar (fun v => mulQ64 v invSigmaConst)) (h6Lo F) (h6Hi F) := by
  apply BoxStep_liftScalar
  · intro x h0 h1
    exact invSigma_scalar_bounds h0 h1
  all_goals rfl

theorem h_sampler_transition (F : Int) (b : Bool) :
    BoxStep (h6Lo F) (h6Hi F) (samplerStep 18 b) (h7Lo F) (h7Hi F) := by
  intro s hs
  dsimp [InBox, h6Lo, h6Hi] at hs
  rcases hs with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  have hbase := baseSamplerSigned_range (z0 := 18) (by decide) (by decide) b
  dsimp [BoxStep, samplerStep, liftScalar, samplerzIntegerOut,
    h7Lo, h7Hi, InBox]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem h_boxWithin (w : Nat) (hw : 96 ≤ w) {F : Int}
    (hF0 : 0 ≤ F) (hhi : mulQ64 3 F ≤ pow2 62) :
    BoxWithin w g1Lo g1Hi ∧ BoxWithin w (h2Lo F) (h2Hi F) ∧
      BoxWithin w (h3Lo F) (h3Hi F) ∧ BoxWithin w (h4Lo F) (h4Hi F) ∧
      BoxWithin w (h5Lo F) (h5Hi F) ∧ BoxWithin w (h6Lo F) (h6Hi F) ∧
      BoxWithin w (h7Lo F) (h7Hi F) := by
  have hlo : 0 ≤ mulQ64 2 F := mulQ64_nonneg (by decide) hF0
  have hle : mulQ64 2 F ≤ mulQ64 3 F := mulQ64_mono_const hF0 (by decide)
  have hpow5 : pow2 5 = 32 := by decide
  have h5_56 : pow2 5 ≤ pow2 56 := pow2_le_pow2 (by decide)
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
  have h56nonneg : (0 : Int) ≤ pow2 56 - 18 := by omega
  have hW : pow2 95 ≤ pow2 (w - 1) := pow2_le_pow2 (by omega)
  have hWpos : 0 < pow2 (w - 1) := pow2_pos (w - 1)
  unfold BoxWithin
  dsimp [g1Lo, g1Hi, h2Lo, h2Hi, h3Lo, h3Hi, h4Lo, h4Hi,
    h5Lo, h5Hi, h6Lo, h6Hi, h7Lo, h7Hi]
  have hd0 : divQRaw 20000 = 2 := by decide
  have hd1 : divQRaw 40000 = 3 := by decide
  rw [hd0, hd1]
  omega

theorem arbitrary_trace_safe5 {w : Nat} {F : Int} {s0 : State5} {b : Bool}
    (hs0 : InBox g0Lo g0Hi s0)
    (hF0 : 0 ≤ F) (hhi : mulQ64 3 F ≤ pow2 62)
    (hb1 : BoxWithin w g1Lo g1Hi)
    (hb2 : BoxWithin w (h2Lo F) (h2Hi F))
    (hb3 : BoxWithin w (h3Lo F) (h3Hi F))
    (hb4 : BoxWithin w (h4Lo F) (h4Hi F))
    (hb5 : BoxWithin w (h5Lo F) (h5Hi F))
    (hb6 : BoxWithin w (h6Lo F) (h6Hi F))
    (hb7 : BoxWithin w (h7Lo F) (h7Hi F)) :
    Safe5 w s0
      (completePinnedChainSteps F (pow2 64) invSigmaConst
        (pow2 64) 0 18 b) := by
  have hs1 : InBox g1Lo g1Hi (liftScalar divQRaw s0) := g_divQ_transition s0 hs0
  have hs2 : InBox (h2Lo F) (h2Hi F)
      (liftScalar (fun v => mulQ64 v F) (liftScalar divQRaw s0)) :=
    h_mulF_transition hF0 _ hs1
  have hs3 : InBox (h3Lo F) (h3Hi F)
      (butterflyStep (pow2 64) 0
        (liftScalar (fun v => mulQ64 v F) (liftScalar divQRaw s0))) :=
    h_butterfly_transition F _ hs2
  have hlo : 0 ≤ mulQ64 2 F := mulQ64_nonneg (by decide) hF0
  have hs4 : InBox (h4Lo F) (h4Hi F)
      (liftScalar (newtonRecipStep (pow2 64))
        (butterflyStep (pow2 64) 0
          (liftScalar (fun v => mulQ64 v F) (liftScalar divQRaw s0)))) :=
    h_newton_transition hlo hhi _ hs3
  have hs5 : InBox (h5Lo F) (h5Hi F)
      (liftScalar sqrtNewtonModel
        (liftScalar (newtonRecipStep (pow2 64))
          (butterflyStep (pow2 64) 0
            (liftScalar (fun v => mulQ64 v F) (liftScalar divQRaw s0))))) :=
    h_sqrt_transition F _ hs4
  have hs6 : InBox (h6Lo F) (h6Hi F)
      (liftScalar (fun v => mulQ64 v invSigmaConst)
        (liftScalar sqrtNewtonModel
          (liftScalar (newtonRecipStep (pow2 64))
            (butterflyStep (pow2 64) 0
              (liftScalar (fun v => mulQ64 v F) (liftScalar divQRaw s0)))))) :=
    h_invSigma_transition F _ hs5
  have hs7 : InBox (h7Lo F) (h7Hi F)
      (samplerStep 18 b
        (liftScalar (fun v => mulQ64 v invSigmaConst)
          (liftScalar sqrtNewtonModel
            (liftScalar (newtonRecipStep (pow2 64))
              (butterflyStep (pow2 64) 0
                (liftScalar (fun v => mulQ64 v F) (liftScalar divQRaw s0))))))) :=
    h_sampler_transition F b _ hs6
  let x1 := liftScalar divQRaw s0
  let x2 := liftScalar (fun v => mulQ64 v F) x1
  let x3 := butterflyStep (pow2 64) 0 x2
  let x4 := liftScalar (newtonRecipStep (pow2 64)) x3
  let x5 := liftScalar sqrtNewtonModel x4
  let x6 := liftScalar (fun v => mulQ64 v invSigmaConst) x5
  let x7 := samplerStep 18 b x6
  have h1 : Rep5 w x1 := rep5_of_inBox hs1 hb1
  have h2 : Rep5 w x2 := rep5_of_inBox hs2 hb2
  have h3 : Rep5 w x3 := rep5_of_inBox hs3 hb3
  have h4 : Rep5 w x4 := rep5_of_inBox hs4 hb4
  have h5 : Rep5 w x5 := rep5_of_inBox hs5 hb5
  have h6 : Rep5 w x6 := rep5_of_inBox hs6 hb6
  have h7 : Rep5 w x7 := rep5_of_inBox hs7 hb7
  have H7 : Safe5 w x7 [] := Safe5.nil h7
  have H6 : Safe5 w x6 [samplerStep 18 b] := Safe5.cons h7 H7
  have H5 : Safe5 w x5 [liftScalar (fun v => mulQ64 v invSigmaConst),
      samplerStep 18 b] := Safe5.cons h6 H6
  have H4 : Safe5 w x4 [liftScalar sqrtNewtonModel,
      liftScalar (fun v => mulQ64 v invSigmaConst),
      samplerStep 18 b] := Safe5.cons h5 H5
  have H3 : Safe5 w x3 [liftScalar (newtonRecipStep (pow2 64)),
      liftScalar sqrtNewtonModel,
      liftScalar (fun v => mulQ64 v invSigmaConst),
      samplerStep 18 b] := Safe5.cons h4 H4
  have H2 : Safe5 w x2 [butterflyStep (pow2 64) 0,
      liftScalar (newtonRecipStep (pow2 64)),
      liftScalar sqrtNewtonModel,
      liftScalar (fun v => mulQ64 v invSigmaConst),
      samplerStep 18 b] := Safe5.cons h3 H3
  have H1 : Safe5 w x1 [liftScalar (fun v => mulQ64 v F),
      butterflyStep (pow2 64) 0,
      liftScalar (newtonRecipStep (pow2 64)),
      liftScalar sqrtNewtonModel,
      liftScalar (fun v => mulQ64 v invSigmaConst),
      samplerStep 18 b] := Safe5.cons h2 H2
  exact Safe5.cons h1 H1

theorem arbitrary_trace_safe5_96 {F : Int} {s0 : State5} {b : Bool}
    (hs0 : InBox g0Lo g0Hi s0)
    (hF0 : 0 ≤ F) (hhi : mulQ64 3 F ≤ pow2 62) :
    Safe5 96 s0
      (completePinnedChainSteps F (pow2 64) invSigmaConst
        (pow2 64) 0 18 b) := by
  have hb := h_boxWithin 96 (by decide) hF0 hhi
  exact arbitrary_trace_safe5 hs0 hF0 hhi hb.1 hb.2.1 hb.2.2.1
    hb.2.2.2.1 hb.2.2.2.2.1 hb.2.2.2.2.2.1 hb.2.2.2.2.2.2

theorem arbitrary_trace_safe5_128 {F : Int} {s0 : State5} {b : Bool}
    (hs0 : InBox g0Lo g0Hi s0)
    (hF0 : 0 ≤ F) (hhi : mulQ64 3 F ≤ pow2 62) :
    Safe5 128 s0
      (completePinnedChainSteps F (pow2 64) invSigmaConst
        (pow2 64) 0 18 b) := by
  have hb := h_boxWithin 128 (by decide) hF0 hhi
  exact arbitrary_trace_safe5 hs0 hF0 hhi hb.1 hb.2.1 hb.2.2.1
    hb.2.2.2.1 hb.2.2.2.2.1 hb.2.2.2.2.2.1 hb.2.2.2.2.2.2

theorem arbitrary_trace_width_independent {F : Int} {s0 : State5} {b : Bool}
    (hs0 : InBox g0Lo g0Hi s0)
    (hF0 : 0 ≤ F) (hhi : mulQ64 3 F ≤ pow2 62) :
    runWrapped5 96
        (completePinnedChainSteps F (pow2 64) invSigmaConst
          (pow2 64) 0 18 b) s0 =
      runWrapped5 128
        (completePinnedChainSteps F (pow2 64) invSigmaConst
          (pow2 64) 0 18 b) s0 :=
  completePinnedChain_width_independent
    (arbitrary_trace_safe5_96 hs0 hF0 hhi)
    (arbitrary_trace_safe5_128 hs0 hF0 hhi)

end FixedPoint
