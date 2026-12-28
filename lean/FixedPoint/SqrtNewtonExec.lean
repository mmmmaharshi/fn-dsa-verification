/-
  FixedPoint/SqrtNewtonExec.lean

  Executable branch version of the safe square-root Newton transition.
  The explicit Boolean branch selects the proved eight-step iteration on
  the certified interval and the zero fallback below `-sqrtNExact`.
  This module proves equality with `sqrtNewtonSafe` and connects the
  executable branch into the Safe5 96/128 chain theorems.
-/

import FixedPoint.GeneralTraceExtParamAll

namespace FixedPoint

def sqrtNewtonBranchTaken (x : Int) : Bool :=
  decide (x < -sqrtNExact)

def sqrtNewtonIterExec (x : Int) : Int :=
  sqrtNewtonIter 8 x (pow2 70)

def sqrtNewtonExec (x : Int) : Int :=
  if sqrtNewtonBranchTaken x then 0 else sqrtNewtonIterExec x

theorem sqrtNewtonExec_eq_safe (x : Int) :
    sqrtNewtonExec x = sqrtNewtonSafe x := by
  unfold sqrtNewtonExec sqrtNewtonBranchTaken sqrtNewtonIterExec
  unfold sqrtNewtonSafe sqrtNewtonModel
  by_cases h : x < -sqrtNExact <;> simp [h]

theorem sqrtNewtonExec_eq_fun : sqrtNewtonExec = sqrtNewtonSafe :=
  funext sqrtNewtonExec_eq_safe

theorem sqrtNewtonBranchTaken_iff (x : Int) :
    sqrtNewtonBranchTaken x = true ↔ x < -sqrtNExact := by
  unfold sqrtNewtonBranchTaken
  constructor
  · intro h
    exact of_decide_eq_true h
  · intro h
    exact decide_eq_true h

theorem sqrtNewtonExec_eq_zero_of_branch {x : Int}
    (h : sqrtNewtonBranchTaken x = true) :
    sqrtNewtonExec x = 0 := by
  unfold sqrtNewtonExec
  rw [h]
  rfl

theorem sqrtNewtonExec_eq_model_of_not_branch {x : Int}
    (h : sqrtNewtonBranchTaken x = false) :
    sqrtNewtonExec x = sqrtNewtonModel x := by
  unfold sqrtNewtonExec sqrtNewtonIterExec sqrtNewtonModel
  rw [h]
  rfl

theorem sqrtNewtonExec_bounds {x : Int} (hxU : x ≤ pow2 69) :
    0 ≤ sqrtNewtonExec x ∧ sqrtNewtonExec x ≤ pow2 70 := by
  rw [sqrtNewtonExec_eq_safe]
  exact sqrtNewtonSafe_bounds hxU

theorem sqrtNewtonExec_branch_past_sharp :
    sqrtNewtonBranchTaken (-(3 * (DmaxExact + 1))) = true := by
  unfold sqrtNewtonBranchTaken
  native_decide

theorem sqrtNewtonExec_past_sharp :
    sqrtNewtonExec (-(3 * (DmaxExact + 1))) = 0 :=
  sqrtNewtonExec_eq_zero_of_branch sqrtNewtonExec_branch_past_sharp

theorem sqrtNewtonExec_past_sharp_raw_negative :
    sqrtNewtonModel (-(3 * (DmaxExact + 1))) < 0 :=
  DmaxExact_sharp.2

def completePinnedChainExecSteps (F x invSigma wr wi z0 : Int) (b : Bool) :
    List (State5 → State5) :=
  [liftScalar divQRaw,
   liftScalar (fun v => mulQ64 v F),
   butterflyStep wr wi,
   liftScalar (newtonRecipStep x),
   liftScalar sqrtNewtonExec,
   liftScalar (fun v => mulQ64 v invSigma),
   samplerStep z0 b]

theorem completePinnedChainExecSteps_eq_safe
    (F x invSigma wr wi z0 : Int) (b : Bool) :
    completePinnedChainExecSteps F x invSigma wr wi z0 b =
      completePinnedChainSafeSteps F x invSigma wr wi z0 b := by
  unfold completePinnedChainExecSteps completePinnedChainSafeSteps
  rw [sqrtNewtonExec_eq_fun]

theorem paramAll_trace_safe5Exec_96
    {F x Xmax Ymax D invSigma wr wi z0 : Int} {s0 : State5} {b : Bool}
    (hs0 : InBox g0Lo g0Hi s0)
    (hF0 : 0 ≤ F) (hhi : mulQ64 3 F ≤ Ymax)
    (hxge : pow2 64 ≤ x) (hxhi : x ≤ Xmax)
    (hD0 : 0 ≤ D) (hDle : D ≤ pow2 64)
    (hres : mulQ64 Xmax Ymax ≤ twoRaw + D)
    (hY0 : 0 ≤ Ymax) (hYlt : Ymax < pow2 95)
    (hInv0 : 0 ≤ invSigma) (hInvLe : invSigma ≤ pow2 58)
    (hwrlo : -pow2 64 ≤ wr) (hwrhi : wr ≤ pow2 64)
    (hwilo : -pow2 64 ≤ wi) (hwihi : wi ≤ pow2 64)
    (hz0lo : 0 ≤ z0) (hz0hi : z0 ≤ 18) :
    Safe5 96 s0
      (completePinnedChainExecSteps F x invSigma wr wi z0 b) := by
  rw [completePinnedChainExecSteps_eq_safe]
  exact paramAll_trace_safe5_96 hs0 hF0 hhi hxge hxhi hD0 hDle hres
    hY0 hYlt hInv0 hInvLe hwrlo hwrhi hwilo hwihi hz0lo hz0hi

theorem paramAll_trace_safe5Exec_128
    {F x Xmax Ymax D invSigma wr wi z0 : Int} {s0 : State5} {b : Bool}
    (hs0 : InBox g0Lo g0Hi s0)
    (hF0 : 0 ≤ F) (hhi : mulQ64 3 F ≤ Ymax)
    (hxge : pow2 64 ≤ x) (hxhi : x ≤ Xmax)
    (hD0 : 0 ≤ D) (hDle : D ≤ pow2 64)
    (hres : mulQ64 Xmax Ymax ≤ twoRaw + D)
    (hY0 : 0 ≤ Ymax) (hYlt : Ymax < pow2 95)
    (hInv0 : 0 ≤ invSigma) (hInvLe : invSigma ≤ pow2 58)
    (hwrlo : -pow2 64 ≤ wr) (hwrhi : wr ≤ pow2 64)
    (hwilo : -pow2 64 ≤ wi) (hwihi : wi ≤ pow2 64)
    (hz0lo : 0 ≤ z0) (hz0hi : z0 ≤ 18) :
    Safe5 128 s0
      (completePinnedChainExecSteps F x invSigma wr wi z0 b) := by
  rw [completePinnedChainExecSteps_eq_safe]
  exact paramAll_trace_safe5_128 hs0 hF0 hhi hxge hxhi hD0 hDle hres
    hY0 hYlt hInv0 hInvLe hwrlo hwrhi hwilo hwihi hz0lo hz0hi

theorem paramAll_trace_width_independentExec
    {F x Xmax Ymax D invSigma wr wi z0 : Int} {s0 : State5} {b : Bool}
    (hs0 : InBox g0Lo g0Hi s0)
    (hF0 : 0 ≤ F) (hhi : mulQ64 3 F ≤ Ymax)
    (hxge : pow2 64 ≤ x) (hxhi : x ≤ Xmax)
    (hD0 : 0 ≤ D) (hDle : D ≤ pow2 64)
    (hres : mulQ64 Xmax Ymax ≤ twoRaw + D)
    (hY0 : 0 ≤ Ymax) (hYlt : Ymax < pow2 95)
    (hInv0 : 0 ≤ invSigma) (hInvLe : invSigma ≤ pow2 58)
    (hwrlo : -pow2 64 ≤ wr) (hwrhi : wr ≤ pow2 64)
    (hwilo : -pow2 64 ≤ wi) (hwihi : wi ≤ pow2 64)
    (hz0lo : 0 ≤ z0) (hz0hi : z0 ≤ 18) :
    runWrapped5 96
        (completePinnedChainExecSteps F x invSigma wr wi z0 b) s0 =
      runWrapped5 128
        (completePinnedChainExecSteps F x invSigma wr wi z0 b) s0 := by
  rw [completePinnedChainExecSteps_eq_safe]
  exact paramAll_trace_width_independent hs0 hF0 hhi hxge hxhi hD0 hDle hres
    hY0 hYlt hInv0 hInvLe hwrlo hwrhi hwilo hwihi hz0lo hz0hi

end FixedPoint
