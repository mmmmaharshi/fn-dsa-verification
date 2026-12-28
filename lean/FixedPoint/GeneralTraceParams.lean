/-
  FixedPoint/GeneralTraceParams.lean

  Safe5 trace with arbitrary target multiplier F, arbitrary inverse-sigma
  scale, arbitrary sampler z0 in [0, 18], and arbitrary sampler branch b.
  The Newton base x = 2^64 and butterfly twiddle (2^64, 0) remain fixed.
-/

import FixedPoint.GeneralTraceArbitrary

namespace FixedPoint

theorem mulQ64_comm (x y : Int) : mulQ64 x y = mulQ64 y x := by
  dsimp [mulQ64, mulQ, roundTiesUp]
  rw [Int.mul_comm]

theorem mulQ64_pow2_70_58 : mulQ64 (pow2 70) (pow2 58) = pow2 64 := by
  rw [mulQ64_comm, ← pow2_mul_pow2 6 64]
  rw [mulQ64_mul_pow2_64 (pow2 58) (pow2 6)]
  rw [pow2_mul_pow2 6 58]

def k6Lo (F : Int) : State5 :=
  { c0 := 0, c1 := 0, c2 := mulQ64 2 F, c3 := 0, c4 := 0 }
def k6Hi (F : Int) : State5 :=
  { c0 := pow2 64, c1 := 0, c2 := mulQ64 3 F, c3 := 0, c4 := 0 }

def k7Lo (F : Int) : State5 :=
  { c0 := -18, c1 := 0, c2 := mulQ64 2 F, c3 := 0, c4 := 0 }
def k7Hi (F : Int) : State5 :=
  { c0 := pow2 64 + 19, c1 := 0, c2 := mulQ64 3 F, c3 := 0, c4 := 0 }

theorem k_invSigma_transition {F invSigma : Int}
    (hInv0 : 0 ≤ invSigma) (hInvLe : invSigma ≤ pow2 58) :
    BoxStep (h5Lo F) (h5Hi F)
      (liftScalar (fun v => mulQ64 v invSigma)) (k6Lo F) (k6Hi F) := by
  apply BoxStep_liftScalar
  · intro x h0 h1
    have hx0 : 0 ≤ x := by
      change pow2 62 ≤ x at h0
      have hp : (0 : Int) ≤ pow2 62 := Int.le_of_lt (pow2_pos 62)
      omega
    have hxhi : x ≤ pow2 70 := by
      change x ≤ pow2 70 at h1
      exact h1
    dsimp [k6Lo, k6Hi]
    constructor
    · exact mulQ64_nonneg hx0 hInv0
    · have h1' : mulQ64 x invSigma ≤ mulQ64 (pow2 70) invSigma :=
        mulQ64_mono_const hInv0 hxhi
      have h2' : mulQ64 (pow2 70) invSigma ≤ mulQ64 (pow2 70) (pow2 58) :=
        mulQ64_mono_right (Int.le_of_lt (pow2_pos 70)) hInvLe
      rw [mulQ64_pow2_70_58] at h2'
      exact Int.le_trans h1' h2' 
  all_goals rfl

theorem k_sampler_transition (F z0 : Int) (b : Bool)
    (hz0lo : 0 ≤ z0) (hz0hi : z0 ≤ 18) :
    BoxStep (k6Lo F) (k6Hi F) (samplerStep z0 b) (k7Lo F) (k7Hi F) := by
  intro s hs
  dsimp [InBox, k6Lo, k6Hi] at hs
  rcases hs with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  have hbase := baseSamplerSigned_range hz0lo hz0hi b
  dsimp [BoxStep, samplerStep, liftScalar, samplerzIntegerOut,
    k7Lo, k7Hi, InBox]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem k_boxWithin (w : Nat) (hw : 96 ≤ w) {F : Int}
    (hF0 : 0 ≤ F) (hhi : mulQ64 3 F ≤ pow2 62) :
    BoxWithin w g1Lo g1Hi ∧ BoxWithin w (h2Lo F) (h2Hi F) ∧
      BoxWithin w (h3Lo F) (h3Hi F) ∧ BoxWithin w (h4Lo F) (h4Hi F) ∧
      BoxWithin w (h5Lo F) (h5Hi F) ∧ BoxWithin w (k6Lo F) (k6Hi F) ∧
      BoxWithin w (k7Lo F) (k7Hi F) := by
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
  have hW : pow2 95 ≤ pow2 (w - 1) := pow2_le_pow2 (by omega)
  have hWpos : 0 < pow2 (w - 1) := pow2_pos (w - 1)
  unfold BoxWithin
  dsimp [g1Lo, g1Hi, h2Lo, h2Hi, h3Lo, h3Hi, h4Lo, h4Hi,
    h5Lo, h5Hi, k6Lo, k6Hi, k7Lo, k7Hi]
  have hd0 : divQRaw 20000 = 2 := by decide
  have hd1 : divQRaw 40000 = 3 := by decide
  rw [hd0, hd1]
  omega

theorem param_trace_safe5 {w : Nat} {F invSigma z0 : Int} {s0 : State5} {b : Bool}
    (hs0 : InBox g0Lo g0Hi s0)
    (hF0 : 0 ≤ F) (hhi : mulQ64 3 F ≤ pow2 62)
    (hInv0 : 0 ≤ invSigma) (hInvLe : invSigma ≤ pow2 58)
    (hz0lo : 0 ≤ z0) (hz0hi : z0 ≤ 18)
    (hb1 : BoxWithin w g1Lo g1Hi)
    (hb2 : BoxWithin w (h2Lo F) (h2Hi F))
    (hb3 : BoxWithin w (h3Lo F) (h3Hi F))
    (hb4 : BoxWithin w (h4Lo F) (h4Hi F))
    (hb5 : BoxWithin w (h5Lo F) (h5Hi F))
    (hb6 : BoxWithin w (k6Lo F) (k6Hi F))
    (hb7 : BoxWithin w (k7Lo F) (k7Hi F)) :
    Safe5 w s0
      (completePinnedChainSteps F (pow2 64) invSigma
        (pow2 64) 0 z0 b) := by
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
  have hs6 : InBox (k6Lo F) (k6Hi F)
      (liftScalar (fun v => mulQ64 v invSigma)
        (liftScalar sqrtNewtonModel
          (liftScalar (newtonRecipStep (pow2 64))
            (butterflyStep (pow2 64) 0
              (liftScalar (fun v => mulQ64 v F) (liftScalar divQRaw s0)))))) :=
    k_invSigma_transition hInv0 hInvLe _ hs5
  have hs7 : InBox (k7Lo F) (k7Hi F)
      (samplerStep z0 b
        (liftScalar (fun v => mulQ64 v invSigma)
          (liftScalar sqrtNewtonModel
            (liftScalar (newtonRecipStep (pow2 64))
              (butterflyStep (pow2 64) 0
                (liftScalar (fun v => mulQ64 v F) (liftScalar divQRaw s0))))))) :=
    k_sampler_transition F z0 b hz0lo hz0hi _ hs6
  let x1 := liftScalar divQRaw s0
  let x2 := liftScalar (fun v => mulQ64 v F) x1
  let x3 := butterflyStep (pow2 64) 0 x2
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
  have H2 : Safe5 w x2 [butterflyStep (pow2 64) 0,
      liftScalar (newtonRecipStep (pow2 64)),
      liftScalar sqrtNewtonModel,
      liftScalar (fun v => mulQ64 v invSigma),
      samplerStep z0 b] := Safe5.cons h3 H3
  have H1 : Safe5 w x1 [liftScalar (fun v => mulQ64 v F),
      butterflyStep (pow2 64) 0,
      liftScalar (newtonRecipStep (pow2 64)),
      liftScalar sqrtNewtonModel,
      liftScalar (fun v => mulQ64 v invSigma),
      samplerStep z0 b] := Safe5.cons h2 H2
  exact Safe5.cons h1 H1

theorem param_trace_safe5_96 {F invSigma z0 : Int} {s0 : State5} {b : Bool}
    (hs0 : InBox g0Lo g0Hi s0)
    (hF0 : 0 ≤ F) (hhi : mulQ64 3 F ≤ pow2 62)
    (hInv0 : 0 ≤ invSigma) (hInvLe : invSigma ≤ pow2 58)
    (hz0lo : 0 ≤ z0) (hz0hi : z0 ≤ 18) :
    Safe5 96 s0
      (completePinnedChainSteps F (pow2 64) invSigma
        (pow2 64) 0 z0 b) := by
  have hb := k_boxWithin 96 (by decide) hF0 hhi
  exact param_trace_safe5 hs0 hF0 hhi hInv0 hInvLe hz0lo hz0hi
    hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1 hb.2.2.2.2.1 hb.2.2.2.2.2.1
    hb.2.2.2.2.2.2

theorem param_trace_safe5_128 {F invSigma z0 : Int} {s0 : State5} {b : Bool}
    (hs0 : InBox g0Lo g0Hi s0)
    (hF0 : 0 ≤ F) (hhi : mulQ64 3 F ≤ pow2 62)
    (hInv0 : 0 ≤ invSigma) (hInvLe : invSigma ≤ pow2 58)
    (hz0lo : 0 ≤ z0) (hz0hi : z0 ≤ 18) :
    Safe5 128 s0
      (completePinnedChainSteps F (pow2 64) invSigma
        (pow2 64) 0 z0 b) := by
  have hb := k_boxWithin 128 (by decide) hF0 hhi
  exact param_trace_safe5 hs0 hF0 hhi hInv0 hInvLe hz0lo hz0hi
    hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1 hb.2.2.2.2.1 hb.2.2.2.2.2.1
    hb.2.2.2.2.2.2

theorem param_trace_width_independent {F invSigma z0 : Int} {s0 : State5} {b : Bool}
    (hs0 : InBox g0Lo g0Hi s0)
    (hF0 : 0 ≤ F) (hhi : mulQ64 3 F ≤ pow2 62)
    (hInv0 : 0 ≤ invSigma) (hInvLe : invSigma ≤ pow2 58)
    (hz0lo : 0 ≤ z0) (hz0hi : z0 ≤ 18) :
    runWrapped5 96
        (completePinnedChainSteps F (pow2 64) invSigma
          (pow2 64) 0 z0 b) s0 =
      runWrapped5 128
        (completePinnedChainSteps F (pow2 64) invSigma
          (pow2 64) 0 z0 b) s0 :=
  completePinnedChain_width_independent
    (param_trace_safe5_96 hs0 hF0 hhi hInv0 hInvLe hz0lo hz0hi)
    (param_trace_safe5_128 hs0 hF0 hhi hInv0 hInvLe hz0lo hz0hi)

end FixedPoint
