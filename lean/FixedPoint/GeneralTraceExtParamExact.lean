/-
  FixedPoint/GeneralTraceExtParamExact.lean

  Exact numerical boundary for the negative square-root Newton branch.
  Monotonicity in x reduces the worst case to x = -sqrtNExact, where
  the eight-step value is nonnegative by evaluation, extending Safe5 to
  DmaxExact = 948263730712256507.
-/

import FixedPoint.GeneralTraceExtParamScale120

namespace FixedPoint


def sqrtNExact : Int := 2844791192136769521

theorem fdiv_mul_le_self (z y : Int) (hy : 0 < y) : Int.fdiv z y * y ≤ z := by
  have hdec := Int.fdiv_mul_add_fmod z y
  have hr := Int.fmod_nonneg_of_pos z hy
  omega

theorem sqrtNewtonStep_mono_neg {x1 x2 y1 y2 : Int}
    (hx1 : x1 ≤ 0) (_hx2 : x2 ≤ 0) (hx : x1 ≤ x2)
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy : y1 ≤ y2) :
    sqrtNewtonStep x1 y1 ≤ sqrtNewtonStep x2 y2 := by
  let q1 := Int.fdiv (x1 * pow2 64) y1
  let q2 := Int.fdiv (x2 * pow2 64) y2
  have h64 : (0 : Int) ≤ pow2 64 := Int.le_of_lt (pow2_pos 64)
  have hnum1 : x1 * pow2 64 ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg hx1 h64
  have hq1_nonpos : q1 ≤ 0 := fdiv_le_zero_of_nonpos hnum1 hy1
  have hq1_mul : q1 * y1 ≤ x1 * pow2 64 := fdiv_mul_le_self _ _ hy1
  have hxmul : x1 * pow2 64 ≤ x2 * pow2 64 :=
    Int.mul_le_mul_of_nonneg_right hx h64
  have hq1_le_q2 : q1 ≤ q2 := by
    apply fdiv_ge_of_mul_le hy2
    have hmul : q1 * y2 ≤ q1 * y1 := by
      exact Int.mul_le_mul_of_nonpos_left hq1_nonpos hy
    omega
  have hsum : y1 + q1 ≤ y2 + q2 := by omega
  unfold sqrtNewtonStep
  exact fdiv_le_fdiv (by decide : (0 : Int) < 2) hsum

theorem sqrtNewtonIter_succ (k : Nat) (x y : Int) :
    sqrtNewtonIter (k + 1) x y = sqrtNewtonStep x (sqrtNewtonIter k x y) := by
  induction k generalizing y with
  | zero => rfl
  | succ k ih =>
      simpa [sqrtNewtonIter] using ih (sqrtNewtonStep x y)

theorem sqrtNewtonIter_mono_neg {k : Nat} {x1 x2 y1 y2 : Int}
    (hx1 : x1 ≤ 0) (hx2 : x2 ≤ 0) (hx : x1 ≤ x2)
    (hy1 : 0 < y1) (hy : y1 ≤ y2)
    (hpos : ∀ i : Nat, i < k → 0 < sqrtNewtonIter i x1 y1) :
    sqrtNewtonIter k x1 y1 ≤ sqrtNewtonIter k x2 y2 := by
  revert x1 x2 y1 y2
  induction k with
  | zero =>
      intro x1 x2 y1 y2 hx1 hx2 hx hy1 hy hpos
      simpa [sqrtNewtonIter] using hy
  | succ k ih =>
      intro x1 x2 y1 y2 hx1 hx2 hx hy1 hy hpos
      have hposk : 0 < sqrtNewtonIter k x1 y1 :=
        hpos k (Nat.lt_succ_self k)
      have hposlt : ∀ i : Nat, i < k → 0 < sqrtNewtonIter i x1 y1 :=
        fun i hi => hpos i (Nat.lt_trans hi (Nat.lt_succ_self k))
      have hmono_k := ih hx1 hx2 hx hy1 hy hposlt
      have hpos2k : 0 < sqrtNewtonIter k x2 y2 :=
        Int.lt_of_lt_of_le hposk hmono_k
      have hstep := sqrtNewtonStep_mono_neg hx1 hx2 hx hposk hpos2k hmono_k
      rw [sqrtNewtonIter_succ, sqrtNewtonIter_succ]
      exact hstep

theorem sqrtNExact_pos0 : (0 : Int) ≤ sqrtNExact := by native_decide
theorem sqrtNExact_pos : 0 ≤ sqrtNewtonModel (-sqrtNExact) := by native_decide

theorem sqrtNExact_pos_lt8 :
    ∀ i : Nat, i < 8 → 0 < sqrtNewtonIter i (-sqrtNExact) (pow2 70) := by
  intro i hi
  have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> native_decide

theorem sqrtNewtonIter_upper_neg (x : Int) (hx0 : x ≤ 0) :
    ∀ k : Nat, k ≤ 8 →
      (∀ i : Nat, i < k → 0 < sqrtNewtonIter i x (pow2 70)) →
      sqrtNewtonIter k x (pow2 70) ≤ pow2 (70 - k) := by
  intro k
  revert x
  induction k with
  | zero =>
      intro x hx0 hk hpos; simp [sqrtNewtonIter]
  | succ k ih =>
      intro x hx0 hk hpos
      have hkk : k ≤ 8 := by omega
      have hklt : k < 8 := by omega
      have hposk : 0 < sqrtNewtonIter k x (pow2 70) := hpos k (Nat.lt_succ_self k)
      have hposlt : ∀ i : Nat, i < k → 0 < sqrtNewtonIter i x (pow2 70) :=
        fun i hi => hpos i (Nat.lt_trans hi (Nat.lt_succ_self k))
      have hIH := ih x hx0 hkk hposlt
      have h64 : (0 : Int) ≤ pow2 64 := Int.le_of_lt (pow2_pos 64)
      have hnum : x * pow2 64 ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg hx0 h64
      have hqnp : Int.fdiv (x * pow2 64) (sqrtNewtonIter k x (pow2 70)) ≤ 0 :=
        fdiv_le_zero_of_nonpos hnum hposk
      have hstep_le_half :
          sqrtNewtonStep x (sqrtNewtonIter k x (pow2 70)) ≤
            Int.fdiv (sqrtNewtonIter k x (pow2 70)) 2 := by
        unfold sqrtNewtonStep
        apply fdiv_le_fdiv (by decide : (0 : Int) < 2)
        omega
      have hhalf_le := fdiv_le_fdiv (by decide : (0 : Int) < 2) hIH
      have hpowdiv : Int.fdiv (pow2 (70 - k)) 2 = pow2 (69 - k) := by
        have hpsucc : pow2 (70 - k) = 2 * pow2 ((70 - k) - 1) :=
          pow2_succ_eq (70 - k) (by omega)
        have hidx : (70 - k) - 1 = 69 - k := by omega
        rw [hpsucc, hidx]
        exact Int.mul_fdiv_cancel_left (b := pow2 (69 - k)) (by decide : (2 : Int) ≠ 0)
      have hidx2 : 70 - (k + 1) = 69 - k := by omega
      have hhalf_pow : Int.fdiv (pow2 (70 - k)) 2 ≤ pow2 (69 - k) :=
        Int.le_of_eq hpowdiv
      have hres := Int.le_trans hstep_le_half (Int.le_trans hhalf_le hhalf_pow)
      rw [sqrtNewtonIter_succ, hidx2]
      exact hres

theorem sqrtNewtonModel_normalized_exact {x : Int} (hxlo : -sqrtNExact ≤ x) (hxnp : x ≤ 0) :
    0 ≤ sqrtNewtonModel x ∧ sqrtNewtonModel x ≤ pow2 62 := by
  have hx0 : -sqrtNExact ≤ 0 := by
    have hp := sqrtNExact_pos0; omega
  have hxle0 : x ≤ 0 := hxnp
  have hmono := sqrtNewtonIter_mono_neg (k := 8) (x1 := -sqrtNExact) (x2 := x)
    (y1 := pow2 70) (y2 := pow2 70) hx0 hxle0 hxlo (pow2_pos 70) (Int.le_refl _)
    sqrtNExact_pos_lt8
  have hlow : 0 ≤ sqrtNewtonModel (-sqrtNExact) := sqrtNExact_pos
  have hlowx : 0 ≤ sqrtNewtonModel x := by
    dsimp [sqrtNewtonModel] at hlow ⊢
    omega
  have hposx : ∀ i : Nat, i < 8 → 0 < sqrtNewtonIter i x (pow2 70) := by
    intro i hi
    have hpmin := sqrtNewtonIter_mono_neg (k := i) (x1 := -sqrtNExact) (x2 := x)
      (y1 := pow2 70) (y2 := pow2 70) hx0 hxle0 hxlo (pow2_pos 70) (Int.le_refl _)
      (fun j hj => sqrtNExact_pos_lt8 j (Nat.lt_trans hj hi))
    have hposp := sqrtNExact_pos_lt8 i hi
    omega
  have hup := sqrtNewtonIter_upper_neg x hxle0 8 (by decide) hposx
  have hup' : sqrtNewtonModel x ≤ pow2 62 := by simpa [sqrtNewtonModel] using hup
  exact ⟨hlowx, hup'⟩


theorem sqrtNewtonModel_bounds_param_exact {x N : Int}
    (hN0 : 0 ≤ N) (hNle : N ≤ sqrtNExact)
    (hxlo : -N ≤ x) (hxU : x ≤ pow2 69) :
    0 ≤ sqrtNewtonModel x ∧ sqrtNewtonModel x ≤ pow2 70 := by
  by_cases hx0 : 0 ≤ x
  · have h := sqrtNewtonModel_bounds hx0 hxU
    constructor
    · have hp := pow2_pos 62
      omega
    · exact h.2
  · have hxnp : x ≤ 0 := by omega
    have hxloE : -sqrtNExact ≤ x := by omega
    have h := sqrtNewtonModel_normalized_exact hxloE hxnp
    constructor
    · exact h.1
    · have hle : pow2 62 ≤ pow2 70 := pow2_le_pow2 (by decide)
      omega

def DmaxExact : Int := 948263730712256507

theorem DmaxExact_nonneg : (0 : Int) ≤ DmaxExact := by native_decide
theorem DmaxExact_le : DmaxExact ≤ pow2 64 := by native_decide
theorem DmaxExact_sharp :
    0 ≤ sqrtNewtonModel (-(3 * DmaxExact)) ∧
      sqrtNewtonModel (-(3 * (DmaxExact + 1))) < 0 := by
  constructor <;> native_decide

theorem three_mul_DmaxExact : 3 * DmaxExact = sqrtNExact := by native_decide

theorem param_sqrt_transition_exact {F D : Int}
    (hD0 : 0 ≤ D) (hD : D ≤ DmaxExact) :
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
    have hNle : 3 * D ≤ sqrtNExact := by
      have := three_mul_DmaxExact
      omega
    exact sqrtNewtonModel_bounds_param_exact hN0 hNle hxlo hxU
  all_goals rfl

theorem trace_paramD_safe5_exact {w : Nat}
    {F x Xmax Ymax D invSigma wr wi z0 : Int}
    {s0 : State5} {b : Bool}
    (hs0 : InBox g0Lo g0Hi s0)
    (hF0 : 0 ≤ F) (hhi : mulQ64 3 F ≤ Ymax)
    (hxge : pow2 64 ≤ x) (hxhi : x ≤ Xmax)
    (hD0 : 0 ≤ D) (hDle : D ≤ pow2 64)
    (hD : D ≤ DmaxExact)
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
    param_sqrt_transition_exact (F := F) (D := D) hD0 hD _ hs4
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







-- Maximal integer D for the exact negative Newton branch.

theorem paramDmaxExact_trace_safe5 {w : Nat}
    {F x Xmax Ymax invSigma wr wi z0 : Int}
    {s0 : State5} {b : Bool}
    (hs0 : InBox g0Lo g0Hi s0)
    (hF0 : 0 ≤ F) (hhi : mulQ64 3 F ≤ Ymax)
    (hxge : pow2 64 ≤ x) (hxhi : x ≤ Xmax)
    (hres : mulQ64 Xmax Ymax ≤ twoRaw + DmaxExact)
    (hY0 : 0 ≤ Ymax) (hYlt : Ymax < pow2 95)
    (hInv0 : 0 ≤ invSigma) (hInvLe : invSigma ≤ pow2 58)
    (hwrlo : -pow2 64 ≤ wr) (hwrhi : wr ≤ pow2 64)
    (hwilo : -pow2 64 ≤ wi) (hwihi : wi ≤ pow2 64)
    (hz0lo : 0 ≤ z0) (hz0hi : z0 ≤ 18)
    (hb1 : BoxWithin w g1Lo g1Hi)
    (hb2 : BoxWithin w (h2Lo F) (h2Hi F))
    (hb3 : BoxWithin w (m3Lo F) (m3Hi F))
    (hb4 : BoxWithin w (n4ParamLo DmaxExact F) (n4Hi F))
    (hb5 : BoxWithin w (m5ExtLo F) (m5Hi F))
    (hb6 : BoxWithin w (m6Lo F) (m6Hi F))
    (hb7 : BoxWithin w (m7Lo F) (m7Hi F)) :
    Safe5 w s0
      (completePinnedChainSteps F x invSigma wr wi z0 b) :=
  trace_paramD_safe5_exact hs0 hF0 hhi hxge hxhi DmaxExact_nonneg DmaxExact_le
    (Int.le_refl DmaxExact) hres hY0 hYlt hInv0 hInvLe hwrlo hwrhi hwilo hwihi hz0lo hz0hi
    hb1 hb2 hb3 hb4 hb5 hb6 hb7

theorem paramDmaxExact_trace_safe5_96 {F x Xmax Ymax invSigma wr wi z0 : Int}
    {s0 : State5} {b : Bool}
    (hs0 : InBox g0Lo g0Hi s0)
    (hF0 : 0 ≤ F) (hhi : mulQ64 3 F ≤ Ymax)
    (hxge : pow2 64 ≤ x) (hxhi : x ≤ Xmax)
    (hres : mulQ64 Xmax Ymax ≤ twoRaw + DmaxExact)
    (hY0 : 0 ≤ Ymax) (hYlt : Ymax < pow2 95)
    (hInv0 : 0 ≤ invSigma) (hInvLe : invSigma ≤ pow2 58)
    (hwrlo : -pow2 64 ≤ wr) (hwrhi : wr ≤ pow2 64)
    (hwilo : -pow2 64 ≤ wi) (hwihi : wi ≤ pow2 64)
    (hz0lo : 0 ≤ z0) (hz0hi : z0 ≤ 18) :
    Safe5 96 s0
      (completePinnedChainSteps F x invSigma wr wi z0 b) := by
  have hb := param_boxWithin 96 (by decide) hF0 hhi hY0 hYlt DmaxExact_le
  exact paramDmaxExact_trace_safe5 hs0 hF0 hhi hxge hxhi hres hY0 hYlt
    hInv0 hInvLe hwrlo hwrhi hwilo hwihi hz0lo hz0hi
    hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1 hb.2.2.2.2.1 hb.2.2.2.2.2.1 hb.2.2.2.2.2.2

theorem paramDmaxExact_trace_safe5_128 {F x Xmax Ymax invSigma wr wi z0 : Int}
    {s0 : State5} {b : Bool}
    (hs0 : InBox g0Lo g0Hi s0)
    (hF0 : 0 ≤ F) (hhi : mulQ64 3 F ≤ Ymax)
    (hxge : pow2 64 ≤ x) (hxhi : x ≤ Xmax)
    (hres : mulQ64 Xmax Ymax ≤ twoRaw + DmaxExact)
    (hY0 : 0 ≤ Ymax) (hYlt : Ymax < pow2 95)
    (hInv0 : 0 ≤ invSigma) (hInvLe : invSigma ≤ pow2 58)
    (hwrlo : -pow2 64 ≤ wr) (hwrhi : wr ≤ pow2 64)
    (hwilo : -pow2 64 ≤ wi) (hwihi : wi ≤ pow2 64)
    (hz0lo : 0 ≤ z0) (hz0hi : z0 ≤ 18) :
    Safe5 128 s0
      (completePinnedChainSteps F x invSigma wr wi z0 b) := by
  have hb := param_boxWithin 128 (by decide) hF0 hhi hY0 hYlt DmaxExact_le
  exact paramDmaxExact_trace_safe5 hs0 hF0 hhi hxge hxhi hres hY0 hYlt
    hInv0 hInvLe hwrlo hwrhi hwilo hwihi hz0lo hz0hi
    hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1 hb.2.2.2.2.1 hb.2.2.2.2.2.1 hb.2.2.2.2.2.2

theorem paramDmaxExact_trace_width_independent
    {F x Xmax Ymax invSigma wr wi z0 : Int} {s0 : State5} {b : Bool}
    (hs0 : InBox g0Lo g0Hi s0)
    (hF0 : 0 ≤ F) (hhi : mulQ64 3 F ≤ Ymax)
    (hxge : pow2 64 ≤ x) (hxhi : x ≤ Xmax)
    (hres : mulQ64 Xmax Ymax ≤ twoRaw + DmaxExact)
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
    (paramDmaxExact_trace_safe5_96 hs0 hF0 hhi hxge hxhi hres hY0 hYlt
      hInv0 hInvLe hwrlo hwrhi hwilo hwihi hz0lo hz0hi)
    (paramDmaxExact_trace_safe5_128 hs0 hF0 hhi hxge hxhi hres hY0 hYlt
      hInv0 hInvLe hwrlo hwrhi hwilo hwihi hz0lo hz0hi)

end FixedPoint
