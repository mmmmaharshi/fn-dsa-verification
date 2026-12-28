/-
  FixedPoint/GeneralTraceNewton.lean

  Safe5 trace with arbitrary target multiplier F, inverse-sigma scale,
  butterfly twiddle (|wr|, |wi| <= 2^64), sampler z0 in [0, 18], branch b,
  and Newton base x in [2^64, 2^66].
-/

import FixedPoint.GeneralTraceTwiddle

namespace FixedPoint

theorem newtonRecipStep_bounds_gen {x y : Int}
    (hxge : pow2 64 ≤ x) (hy0 : 0 ≤ y) (hyB : y ≤ pow2 62)
    (hres : mulQ64 x (pow2 62) ≤ twoRaw) :
    0 ≤ newtonRecipStep x y ∧ newtonRecipStep x y ≤ pow2 63 := by
  have hx0 : 0 ≤ x := by
    have hp := pow2_pos 64
    omega
  have h62 : (0 : Int) ≤ pow2 62 := Int.le_of_lt (pow2_pos 62)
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
    have hb := newtonRecipStep_bounds hy0 hyB
    rw [hbase] at hmono
    exact Int.le_trans hmono hb.2

theorem mulQ64_pow2_62_eq (x : Int) :
    mulQ64 x (pow2 62) = Int.fdiv (x + 2) 4 := by
  dsimp [mulQ64, mulQ, roundTiesUp]
  have h63 : pow2 (64 - 1) = 2 * pow2 62 := by
    change pow2 63 = 2 * pow2 62
    exact pow2_succ_eq 63 (by decide)
  have h64 : pow2 64 = 4 * pow2 62 := by
    have h64' : pow2 64 = 2 * pow2 63 := pow2_succ_eq 64 (by decide)
    rw [h64', h63]
    have h22 : (2 : Int) * 2 = 4 := by decide
    rw [← Int.mul_assoc, h22]
  rw [h63, h64]
  have hnum : x * pow2 62 + 2 * pow2 62 = (x + 2) * pow2 62 := by
    rw [Int.add_mul]
  rw [hnum]
  have hpos : (0 : Int) < pow2 62 := pow2_pos 62
  have hdenpos : (0 : Int) < 4 * pow2 62 :=
    Int.mul_pos (by decide) hpos
  rw [Int.fdiv_eq_ediv_of_nonneg _ (Int.le_of_lt hdenpos),
    Int.fdiv_eq_ediv_of_nonneg _ (by decide : (0 : Int) ≤ 4)]
  rw [Int.mul_comm (x + 2) (pow2 62), Int.mul_comm (4 : Int) (pow2 62)]
  exact Int.mul_ediv_mul_of_pos (x + 2) 4 hpos

theorem mulQ64_pow2_63_eq (x : Int) :
    mulQ64 x (pow2 63) = Int.fdiv (x + 1) 2 := by
  dsimp [mulQ64, mulQ, roundTiesUp]
  have h63 : pow2 (64 - 1) = pow2 63 := by decide
  have h64 : pow2 64 = 2 * pow2 63 := pow2_succ_eq 64 (by decide)
  rw [h63, h64]
  have hnum : x * pow2 63 + pow2 63 = (x + 1) * pow2 63 := by
    rw [Int.add_mul, Int.one_mul]
  rw [hnum]
  have hpos : (0 : Int) < pow2 63 := pow2_pos 63
  have hdenpos : (0 : Int) < 2 * pow2 63 :=
    Int.mul_pos (by decide) hpos
  rw [Int.fdiv_eq_ediv_of_nonneg _ (Int.le_of_lt hdenpos),
    Int.fdiv_eq_ediv_of_nonneg _ (by decide : (0 : Int) ≤ 2)]
  rw [Int.mul_comm (x + 1) (pow2 63), Int.mul_comm (2 : Int) (pow2 63)]
  exact Int.mul_ediv_mul_of_pos (x + 1) 2 hpos

theorem mulQ64_x_pow2_62_le_twoRaw_iff (x : Int) :
    mulQ64 x (pow2 62) ≤ twoRaw ↔ x ≤ pow2 67 + 1 := by
  have hform := mulQ64_pow2_62_eq x
  have hpow65 : twoRaw = pow2 65 := by
    dsimp [twoRaw]
    rw [pow2_succ_eq 65 (by decide)]
  have hpow67 : pow2 67 = 4 * pow2 65 := by
    have h4 : (4 : Int) = pow2 2 := by decide
    rw [h4, ← pow2_mul_pow2 2 65]
  rw [hform, hpow65, hpow67]
  let q := Int.fdiv (x + 2) 4
  let r := Int.fmod (x + 2) 4
  have hdec : q * 4 + r = x + 2 := by
    dsimp [q, r]
    exact Int.fdiv_mul_add_fmod (x + 2) 4
  have hr0 : 0 ≤ r := by
    dsimp [r]
    exact Int.fmod_nonneg_of_pos (x + 2) (by decide)
  have hrlt : r < 4 := by
    dsimp [r]
    exact Int.fmod_lt_of_pos (x + 2) (by decide)
  constructor <;> intro h <;> omega

theorem mulQ64_x_pow2_63_le_twoRaw_iff (x : Int) :
    mulQ64 x (pow2 63) ≤ twoRaw ↔ x ≤ pow2 66 := by
  have hform := mulQ64_pow2_63_eq x
  have hpow65 : twoRaw = pow2 65 := by
    dsimp [twoRaw]
    rw [pow2_succ_eq 65 (by decide)]
  have hpow66 : pow2 66 = 2 * pow2 65 := pow2_succ_eq 66 (by decide)
  rw [hform, hpow65, hpow66]
  let q := Int.fdiv (x + 1) 2
  let r := Int.fmod (x + 1) 2
  have hdec : q * 2 + r = x + 1 := by
    dsimp [q, r]
    exact Int.fdiv_mul_add_fmod (x + 1) 2
  have hr0 : 0 ≤ r := by
    dsimp [r]
    exact Int.fmod_nonneg_of_pos (x + 1) (by decide)
  have hrlt : r < 2 := by
    dsimp [r]
    exact Int.fmod_lt_of_pos (x + 1) (by decide)
  constructor <;> intro h <;> omega

theorem mulQ64_x_pow2_62_le_twoRaw {x : Int} (hxhi : x ≤ pow2 67 + 1) :
    mulQ64 x (pow2 62) ≤ twoRaw :=
  (mulQ64_x_pow2_62_le_twoRaw_iff x).2 hxhi

theorem m_newton_transition_gen {F x : Int}
    (hlo : 0 ≤ mulQ64 2 F) (hhi : mulQ64 3 F ≤ pow2 62)
    (hxge : pow2 64 ≤ x) (hres : mulQ64 x (pow2 62) ≤ twoRaw) :
    BoxStep (m3Lo F) (m3Hi F)
      (liftScalar (newtonRecipStep x)) (m4Lo F) (m4Hi F) := by
  apply BoxStep_liftScalar
  · intro y h0 h1
    have h0' : 0 ≤ y := by dsimp [m3Lo] at h0; omega
    have hB : y ≤ pow2 62 := by dsimp [m3Hi] at h1; omega
    exact newtonRecipStep_bounds_gen hxge h0' hB hres
  all_goals rfl

theorem newton_trace_safe5 {w : Nat} {F x invSigma wr wi z0 : Int}
    {s0 : State5} {b : Bool}
    (hs0 : InBox g0Lo g0Hi s0)
    (hF0 : 0 ≤ F) (hhi : mulQ64 3 F ≤ pow2 62)
    (hxge : pow2 64 ≤ x) (hxhi : x ≤ pow2 67 + 1)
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
      (completePinnedChainSteps F x invSigma wr wi z0 b) := by
  have hres : mulQ64 x (pow2 62) ≤ twoRaw := mulQ64_x_pow2_62_le_twoRaw hxhi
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
      (liftScalar (newtonRecipStep x)
        (butterflyStep wr wi
          (liftScalar (fun v => mulQ64 v F) (liftScalar divQRaw s0)))) :=
    m_newton_transition_gen hlo hhi hxge hres _ hs3
  have hs5 : InBox (m5Lo F) (m5Hi F)
      (liftScalar sqrtNewtonModel
        (liftScalar (newtonRecipStep x)
          (butterflyStep wr wi
            (liftScalar (fun v => mulQ64 v F) (liftScalar divQRaw s0))))) :=
    m_sqrt_transition F _ hs4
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

theorem newton_trace_safe5_96 {F x invSigma wr wi z0 : Int}
    {s0 : State5} {b : Bool}
    (hs0 : InBox g0Lo g0Hi s0)
    (hF0 : 0 ≤ F) (hhi : mulQ64 3 F ≤ pow2 62)
    (hxge : pow2 64 ≤ x) (hxhi : x ≤ pow2 67 + 1)
    (hInv0 : 0 ≤ invSigma) (hInvLe : invSigma ≤ pow2 58)
    (hwrlo : -pow2 64 ≤ wr) (hwrhi : wr ≤ pow2 64)
    (hwilo : -pow2 64 ≤ wi) (hwihi : wi ≤ pow2 64)
    (hz0lo : 0 ≤ z0) (hz0hi : z0 ≤ 18) :
    Safe5 96 s0
      (completePinnedChainSteps F x invSigma wr wi z0 b) := by
  have hb := m_boxWithin 96 (by decide) hF0 hhi
  exact newton_trace_safe5 hs0 hF0 hhi hxge hxhi hInv0 hInvLe
    hwrlo hwrhi hwilo hwihi hz0lo hz0hi hb.1 hb.2.1 hb.2.2.1
    hb.2.2.2.1 hb.2.2.2.2.1 hb.2.2.2.2.2.1 hb.2.2.2.2.2.2

theorem newton_trace_safe5_128 {F x invSigma wr wi z0 : Int}
    {s0 : State5} {b : Bool}
    (hs0 : InBox g0Lo g0Hi s0)
    (hF0 : 0 ≤ F) (hhi : mulQ64 3 F ≤ pow2 62)
    (hxge : pow2 64 ≤ x) (hxhi : x ≤ pow2 67 + 1)
    (hInv0 : 0 ≤ invSigma) (hInvLe : invSigma ≤ pow2 58)
    (hwrlo : -pow2 64 ≤ wr) (hwrhi : wr ≤ pow2 64)
    (hwilo : -pow2 64 ≤ wi) (hwihi : wi ≤ pow2 64)
    (hz0lo : 0 ≤ z0) (hz0hi : z0 ≤ 18) :
    Safe5 128 s0
      (completePinnedChainSteps F x invSigma wr wi z0 b) := by
  have hb := m_boxWithin 128 (by decide) hF0 hhi
  exact newton_trace_safe5 hs0 hF0 hhi hxge hxhi hInv0 hInvLe
    hwrlo hwrhi hwilo hwihi hz0lo hz0hi hb.1 hb.2.1 hb.2.2.1
    hb.2.2.2.1 hb.2.2.2.2.1 hb.2.2.2.2.2.1 hb.2.2.2.2.2.2

theorem newton_trace_width_independent {F x invSigma wr wi z0 : Int}
    {s0 : State5} {b : Bool}
    (hs0 : InBox g0Lo g0Hi s0)
    (hF0 : 0 ≤ F) (hhi : mulQ64 3 F ≤ pow2 62)
    (hxge : pow2 64 ≤ x) (hxhi : x ≤ pow2 67 + 1)
    (hInv0 : 0 ≤ invSigma) (hInvLe : invSigma ≤ pow2 58)
    (hwrlo : -pow2 64 ≤ wr) (hwrhi : wr ≤ pow2 64)
    (hwilo : -pow2 64 ≤ wi) (hwihi : wi ≤ pow2 64)
    (hz0lo : 0 ≤ z0) (hz0hi : z0 ≤ 18) :
    runWrapped5 96
        (completePinnedChainSteps F x invSigma wr wi z0 b) s0 =
      runWrapped5 128
        (completePinnedChainSteps F x invSigma wr wi z0 b) s0 :=
  completePinnedChain_width_independent
    (newton_trace_safe5_96 hs0 hF0 hhi hxge hxhi hInv0 hInvLe
      hwrlo hwrhi hwilo hwihi hz0lo hz0hi)
    (newton_trace_safe5_128 hs0 hF0 hhi hxge hxhi hInv0 hInvLe
      hwrlo hwrhi hwilo hwihi hz0lo hz0hi)

end FixedPoint
