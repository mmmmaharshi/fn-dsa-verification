/-
  FixedPoint/GeneralTrace.lean

  General continuous box trace for the complete pinned chain: arbitrary
  target multiplier F = f * 2^64 with 0 <= f and 3*f <= 2^62, and arbitrary
  sampler branch b.  This generalizes the three concrete traces.
-/

import FixedPoint.SecondTrace
import FixedPoint.A1Bounds

namespace FixedPoint

theorem mulQ64_mul_pow2_64 (x f : Int) :
    mulQ64 x (f * pow2 64) = f * x := by
  dsimp [mulQ64, mulQ, roundTiesUp]
  have hH : (0 : Int) ≤ pow2 (64 - 1) := by
    have := pow2_pos 63
    simpa using Int.le_of_lt this
  have hHD : pow2 (64 - 1) < pow2 64 := by
    change pow2 63 < pow2 64
    have h : pow2 64 = 2 * pow2 63 := pow2_succ_eq 64 (by decide)
    have hp : 0 < pow2 63 := pow2_pos 63
    omega
  have hDne : pow2 64 ≠ 0 := by
    have := pow2_pos 64
    omega
  have hcomm : x * (f * pow2 64) + pow2 (64 - 1) =
      pow2 (64 - 1) + (f * x) * pow2 64 := by
    have h1 : x * (f * pow2 64) = (f * x) * pow2 64 := by ac_rfl
    rw [h1]
    ac_rfl
  rw [hcomm, Int.add_mul_fdiv_right _ _ hDne]
  rw [Int.fdiv_eq_zero_of_lt hH hHD]
  simp

def g0Lo : State5 := { c0 := 20000, c1 := 0, c2 := 0, c3 := 0, c4 := 0 }
def g0Hi : State5 := { c0 := 40000, c1 := 0, c2 := 0, c3 := 0, c4 := 0 }

def g1Lo : State5 :=
  { c0 := divQRaw 20000, c1 := 0, c2 := 0, c3 := 0, c4 := 0 }
def g1Hi : State5 :=
  { c0 := divQRaw 40000, c1 := 0, c2 := 0, c3 := 0, c4 := 0 }

def g2Lo (f : Int) : State5 := { c0 := 2 * f, c1 := 0, c2 := 0, c3 := 0, c4 := 0 }
def g2Hi (f : Int) : State5 := { c0 := 3 * f, c1 := 0, c2 := 0, c3 := 0, c4 := 0 }

def g3Lo (f : Int) : State5 :=
  { c0 := 2 * f, c1 := 0, c2 := 2 * f, c3 := 0, c4 := 0 }
def g3Hi (f : Int) : State5 :=
  { c0 := 3 * f, c1 := 0, c2 := 3 * f, c3 := 0, c4 := 0 }

def g4Lo (f : Int) : State5 :=
  { c0 := 0, c1 := 0, c2 := 2 * f, c3 := 0, c4 := 0 }
def g4Hi (f : Int) : State5 :=
  { c0 := pow2 63, c1 := 0, c2 := 3 * f, c3 := 0, c4 := 0 }

def g5Lo (f : Int) : State5 :=
  { c0 := pow2 62, c1 := 0, c2 := 2 * f, c3 := 0, c4 := 0 }
def g5Hi (f : Int) : State5 :=
  { c0 := pow2 70, c1 := 0, c2 := 3 * f, c3 := 0, c4 := 0 }

def g6Lo (f : Int) : State5 :=
  { c0 := pow2 56, c1 := 0, c2 := 2 * f, c3 := 0, c4 := 0 }
def g6Hi (f : Int) : State5 :=
  { c0 := pow2 64, c1 := 0, c2 := 3 * f, c3 := 0, c4 := 0 }

def g7Lo (f : Int) : State5 :=
  { c0 := pow2 56 - 18, c1 := 0, c2 := 2 * f, c3 := 0, c4 := 0 }
def g7Hi (f : Int) : State5 :=
  { c0 := pow2 64 + 19, c1 := 0, c2 := 3 * f, c3 := 0, c4 := 0 }

theorem g_divQ_transition :
    BoxStep g0Lo g0Hi (liftScalar divQRaw) g1Lo g1Hi := by
  apply BoxStep_liftScalar (f := divQRaw)
  · intro x h0 h1
    exact ⟨divQRaw_mono h0, divQRaw_mono h1⟩
  all_goals rfl

theorem g_mulF_transition {f : Int} (hf0 : 0 ≤ f) :
    BoxStep g1Lo g1Hi
      (liftScalar (fun v => mulQ64 v (f * pow2 64))) (g2Lo f) (g2Hi f) := by
  apply BoxStep_liftScalar
  · intro x h0 h1
    have hd0 : divQRaw 20000 = 2 := by decide
    have hd1 : divQRaw 40000 = 3 := by decide
    dsimp [g1Lo] at h0
    dsimp [g1Hi] at h1
    rw [hd0] at h0
    rw [hd1] at h1
    rw [mulQ64_mul_pow2_64 x f]
    dsimp [g2Lo, g2Hi]
    constructor
    · rw [Int.mul_comm f x]
      exact Int.mul_le_mul_of_nonneg_right h0 hf0
    · rw [Int.mul_comm f x]
      exact Int.mul_le_mul_of_nonneg_right h1 hf0
  all_goals rfl

theorem g_butterfly_transition (f : Int) :
    BoxStep (g2Lo f) (g2Hi f) (butterflyStep (pow2 64) 0) (g3Lo f) (g3Hi f) := by
  intro s hs
  dsimp [InBox, g2Lo, g2Hi] at hs
  rcases hs with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  have hc1 : s.c1 = 0 := by omega
  have hc2 : s.c2 = 0 := by omega
  have hc3 : s.c3 = 0 := by omega
  have hc4 : s.c4 = 0 := by omega
  dsimp [BoxStep, butterflyStep, butterfly, addRaw, subRaw,
    g3Lo, g3Hi, InBox]
  dsimp [cmulTwiddleRe, cmulTwiddleIm]
  rw [cmulRe_unit_twiddle, cmulIm_unit_twiddle]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem g_newton_transition {f : Int} (hf0 : 0 ≤ f) (hfmax : 3 * f ≤ pow2 62) :
    BoxStep (g3Lo f) (g3Hi f)
      (liftScalar (newtonRecipStep (pow2 64))) (g4Lo f) (g4Hi f) := by
  apply BoxStep_liftScalar
  · intro x h0 h1
    have h0' : 0 ≤ x := by dsimp [g3Lo] at h0; omega
    have hB : x ≤ pow2 62 := by dsimp [g3Hi] at h1; omega
    exact newtonRecipStep_bounds h0' hB
  all_goals rfl

theorem g_sqrt_transition (f : Int) :
    BoxStep (g4Lo f) (g4Hi f) (liftScalar sqrtNewtonModel) (g5Lo f) (g5Hi f) := by
  apply BoxStep_liftScalar
  · intro x h0 h1
    have h0' : 0 ≤ x := by dsimp [g4Lo] at h0; omega
    have hU : x ≤ pow2 69 := by
      dsimp [g4Hi] at h1
      have hle : pow2 63 ≤ pow2 69 := pow2_le_pow2 (by decide)
      omega
    exact sqrtNewtonModel_bounds h0' hU
  all_goals rfl

theorem g_invSigma_transition (f : Int) :
    BoxStep (g5Lo f) (g5Hi f)
      (liftScalar (fun v => mulQ64 v invSigmaConst)) (g6Lo f) (g6Hi f) := by
  apply BoxStep_liftScalar
  · intro x h0 h1
    exact invSigma_scalar_bounds h0 h1
  all_goals rfl

theorem g_sampler_transition (f : Int) (b : Bool) :
    BoxStep (g6Lo f) (g6Hi f) (samplerStep 18 b) (g7Lo f) (g7Hi f) := by
  intro s hs
  dsimp [InBox, g6Lo, g6Hi] at hs
  rcases hs with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  have hbase := baseSamplerSigned_range (z0 := 18) (by decide) (by decide) b
  dsimp [BoxStep, samplerStep, liftScalar, samplerzIntegerOut, g7Lo, g7Hi, InBox]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem general_boxWithin (w : Nat) (hw : 96 ≤ w) {f : Int}
    (hf0 : 0 ≤ f) (hfmax : 3 * f ≤ pow2 62) :
    BoxWithin w g1Lo g1Hi ∧ BoxWithin w (g2Lo f) (g2Hi f) ∧
      BoxWithin w (g3Lo f) (g3Hi f) ∧ BoxWithin w (g4Lo f) (g4Hi f) ∧
      BoxWithin w (g5Lo f) (g5Hi f) ∧ BoxWithin w (g6Lo f) (g6Hi f) ∧
      BoxWithin w (g7Lo f) (g7Hi f) := by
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
  dsimp [g1Lo, g1Hi, g2Lo, g2Hi, g3Lo, g3Hi, g4Lo, g4Hi,
    g5Lo, g5Hi, g6Lo, g6Hi, g7Lo, g7Hi]
  have hd0 : divQRaw 20000 = 2 := by decide
  have hd1 : divQRaw 40000 = 3 := by decide
  rw [hd0, hd1]
  have hf3 : 3 * f ≤ pow2 95 := by omega
  have hf2 : 2 * f ≤ pow2 95 := by omega
  have hf0' : 0 ≤ f := hf0
  omega

theorem general_trace_safe5 {w : Nat} {f : Int} {s0 : State5} {b : Bool}
    (hs0 : InBox g0Lo g0Hi s0)
    (hf0 : 0 ≤ f) (hfmax : 3 * f ≤ pow2 62)
    (hb1 : BoxWithin w g1Lo g1Hi)
    (hb2 : BoxWithin w (g2Lo f) (g2Hi f))
    (hb3 : BoxWithin w (g3Lo f) (g3Hi f))
    (hb4 : BoxWithin w (g4Lo f) (g4Hi f))
    (hb5 : BoxWithin w (g5Lo f) (g5Hi f))
    (hb6 : BoxWithin w (g6Lo f) (g6Hi f))
    (hb7 : BoxWithin w (g7Lo f) (g7Hi f)) :
    Safe5 w s0
      (completePinnedChainSteps (f * pow2 64) (pow2 64) invSigmaConst
        (pow2 64) 0 18 b) := by
  have hs1 : InBox g1Lo g1Hi (liftScalar divQRaw s0) := g_divQ_transition s0 hs0
  have hs2 : InBox (g2Lo f) (g2Hi f)
      (liftScalar (fun v => mulQ64 v (f * pow2 64)) (liftScalar divQRaw s0)) :=
    g_mulF_transition hf0 _ hs1
  have hs3 : InBox (g3Lo f) (g3Hi f)
      (butterflyStep (pow2 64) 0
        (liftScalar (fun v => mulQ64 v (f * pow2 64)) (liftScalar divQRaw s0))) :=
    g_butterfly_transition f _ hs2
  have hs4 : InBox (g4Lo f) (g4Hi f)
      (liftScalar (newtonRecipStep (pow2 64))
        (butterflyStep (pow2 64) 0
          (liftScalar (fun v => mulQ64 v (f * pow2 64)) (liftScalar divQRaw s0)))) :=
    g_newton_transition hf0 hfmax _ hs3
  have hs5 : InBox (g5Lo f) (g5Hi f)
      (liftScalar sqrtNewtonModel
        (liftScalar (newtonRecipStep (pow2 64))
          (butterflyStep (pow2 64) 0
            (liftScalar (fun v => mulQ64 v (f * pow2 64)) (liftScalar divQRaw s0))))) :=
    g_sqrt_transition f _ hs4
  have hs6 : InBox (g6Lo f) (g6Hi f)
      (liftScalar (fun v => mulQ64 v invSigmaConst)
        (liftScalar sqrtNewtonModel
          (liftScalar (newtonRecipStep (pow2 64))
            (butterflyStep (pow2 64) 0
              (liftScalar (fun v => mulQ64 v (f * pow2 64)) (liftScalar divQRaw s0)))))) :=
    g_invSigma_transition f _ hs5
  have hs7 : InBox (g7Lo f) (g7Hi f)
      (samplerStep 18 b
        (liftScalar (fun v => mulQ64 v invSigmaConst)
          (liftScalar sqrtNewtonModel
            (liftScalar (newtonRecipStep (pow2 64))
              (butterflyStep (pow2 64) 0
                (liftScalar (fun v => mulQ64 v (f * pow2 64))
                  (liftScalar divQRaw s0))))))) :=
    g_sampler_transition f b _ hs6
  let x1 := liftScalar divQRaw s0
  let x2 := liftScalar (fun v => mulQ64 v (f * pow2 64)) x1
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
  have H1 : Safe5 w x1 [liftScalar (fun v => mulQ64 v (f * pow2 64)),
      butterflyStep (pow2 64) 0,
      liftScalar (newtonRecipStep (pow2 64)),
      liftScalar sqrtNewtonModel,
      liftScalar (fun v => mulQ64 v invSigmaConst),
      samplerStep 18 b] := Safe5.cons h2 H2
  exact Safe5.cons h1 H1

theorem general_trace_safe5_96 {f : Int} {s0 : State5} {b : Bool}
    (hs0 : InBox g0Lo g0Hi s0)
    (hf0 : 0 ≤ f) (hfmax : 3 * f ≤ pow2 62) :
    Safe5 96 s0
      (completePinnedChainSteps (f * pow2 64) (pow2 64) invSigmaConst
        (pow2 64) 0 18 b) := by
  have hb := general_boxWithin 96 (by decide) hf0 hfmax
  exact general_trace_safe5 hs0 hf0 hfmax hb.1 hb.2.1 hb.2.2.1
    hb.2.2.2.1 hb.2.2.2.2.1 hb.2.2.2.2.2.1 hb.2.2.2.2.2.2

theorem general_trace_safe5_128 {f : Int} {s0 : State5} {b : Bool}
    (hs0 : InBox g0Lo g0Hi s0)
    (hf0 : 0 ≤ f) (hfmax : 3 * f ≤ pow2 62) :
    Safe5 128 s0
      (completePinnedChainSteps (f * pow2 64) (pow2 64) invSigmaConst
        (pow2 64) 0 18 b) := by
  have hb := general_boxWithin 128 (by decide) hf0 hfmax
  exact general_trace_safe5 hs0 hf0 hfmax hb.1 hb.2.1 hb.2.2.1
    hb.2.2.2.1 hb.2.2.2.2.1 hb.2.2.2.2.2.1 hb.2.2.2.2.2.2

theorem general_trace_width_independent {f : Int} {s0 : State5} {b : Bool}
    (hs0 : InBox g0Lo g0Hi s0)
    (hf0 : 0 ≤ f) (hfmax : 3 * f ≤ pow2 62) :
    runWrapped5 96
        (completePinnedChainSteps (f * pow2 64) (pow2 64) invSigmaConst
          (pow2 64) 0 18 b) s0 =
      runWrapped5 128
        (completePinnedChainSteps (f * pow2 64) (pow2 64) invSigmaConst
          (pow2 64) 0 18 b) s0 :=
  completePinnedChain_width_independent
    (general_trace_safe5_96 hs0 hf0 hfmax)
    (general_trace_safe5_128 hs0 hf0 hfmax)

end FixedPoint
