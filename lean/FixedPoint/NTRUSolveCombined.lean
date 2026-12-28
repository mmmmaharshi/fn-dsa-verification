/-
  FixedPoint/NTRUSolveCombined.lean

  Single theorem combining the Safe5 width-specific traces at Dmax, their
  width independence, the register-level AVX2 word-model equality bundle,
  and the bound-based division-rounding bridge.
-/

import FixedPoint.GeneralTraceExtParam
import FixedPoint.NTRUSolveAVX2Pipeline

namespace FixedPoint

theorem avx2Safe5Pipeline_combined
    {F x Xmax Ymax invSigma wr wi z0 : Int} {s0 : State5} {b : Bool}
    (hs0 : InBox g0Lo g0Hi s0)
    (hF0 : 0 ≤ F) (hhi : mulQ64 3 F ≤ Ymax)
    (hxge : pow2 64 ≤ x) (hxhi : x ≤ Xmax)
    (hres : mulQ64 Xmax Ymax ≤ twoRaw + Dmax)
    (hY0 : 0 ≤ Ymax) (hYlt : Ymax < pow2 95)
    (hInv0 : 0 ≤ invSigma) (hInvLe : invSigma ≤ pow2 58)
    (hwrlo : -pow2 64 ≤ wr) (hwrhi : wr ≤ pow2 64)
    (hwilo : -pow2 64 ≤ wi) (hwihi : wi ≤ pow2 64)
    (hz0lo : 0 ≤ z0) (hz0hi : z0 ≤ 18)
    (px py are aim bre bim : Vec4) (m : Nat)
    (aRe aIm bArr : Fin (4 * m) → Fxr) (i : Fin (4 * m))
    (hbd_x : ∀ j : Fin 4, raw (px j) ≠ 9223372036854775807)
    (hmul : ∀ j : Fin 4,
      (signedRaw (px j)).natAbs * (signedRaw (py j)).natAbs < 2 ^ 95)
    (hsqr : ∀ j : Fin 4,
      (signedRaw (px j)).natAbs * (signedRaw (px j)).natAbs < 2 ^ 95)
    (hdiv : ∀ j : Fin 4,
      (signedRaw (px j)).natAbs * 2 ^ 32 <
        2 ^ 62 * (signedRaw (py j)).natAbs)
    (hround_re : (signedRaw (aRe i)).natAbs * 2 ^ 32 <
      2 ^ 62 * (signedRaw (bArr i)).natAbs)
    (hround_im : (signedRaw (aIm i)).natAbs * 2 ^ 32 <
      2 ^ 62 * (signedRaw (bArr i)).natAbs) :
    Safe5 96 s0 (completePinnedChainSteps F x invSigma wr wi z0 b) ∧
    Safe5 128 s0 (completePinnedChainSteps F x invSigma wr wi z0 b) ∧
    (runWrapped5 96 (completePinnedChainSteps F x invSigma wr wi z0 b) s0 =
      runWrapped5 128 (completePinnedChainSteps F x invSigma wr wi z0 b) s0) ∧
    ((fun j : Fin 4 => raw (avx2FxrMulX4 px py j)) =
        regFxrMulX4 (fun j => raw (px j)) (fun j => raw (py j))) ∧
    ((fun j : Fin 4 => raw (avx2FxrSqrX4 px j)) =
        regFxrSqrX4 (fun j => raw (px j))) ∧
    ((fun j : Fin 4 => raw (avx2FxrHalfX4 px j)) =
        regFxrHalfX4 (fun j => raw (px j))) ∧
    ((fun j : Fin 4 => raw ((avx2FxcMulX4 are aim bre bim).1 j)) =
        (fxcMulX4Reg (fun j => raw (are j)) (fun j => raw (aim j))
          (fun j => raw (bre j)) (fun j => raw (bim j))).1) ∧
    ((fun j : Fin 4 => raw ((avx2FxcMulX4 are aim bre bim).2 j)) =
        (fxcMulX4Reg (fun j => raw (are j)) (fun j => raw (aim j))
          (fun j => raw (bre j)) (fun j => raw (bim j))).2) ∧
    (∀ j : Fin 4, signedRaw (avx2FxrDivX4 px py j) =
        innerFxrDivModel (signedRaw (px j)) (signedRaw (py j))) ∧
    (fxrRoundLimbs ((avx2VectDivSelfadjFFT aRe aIm bArr).1 i) =
      innerFxrRoundDivArray (fun k => signedRaw (aRe k))
        (fun k => signedRaw (bArr k)) i) ∧
    (fxrRoundLimbs ((avx2VectDivSelfadjFFT aRe aIm bArr).2 i) =
      innerFxrRoundDivArray (fun k => signedRaw (aIm k))
        (fun k => signedRaw (bArr k)) i) := by
  have h96 := paramDmax_trace_safe5_96 (b := b) hs0 hF0 hhi hxge hxhi hres hY0 hYlt
    hInv0 hInvLe hwrlo hwrhi hwilo hwihi hz0lo hz0hi
  have h128 := paramDmax_trace_safe5_128 (b := b) hs0 hF0 hhi hxge hxhi hres hY0 hYlt
    hInv0 hInvLe hwrlo hwrhi hwilo hwihi hz0lo hz0hi
  have hwidth := paramDmax_trace_width_independent (b := b) hs0 hF0 hhi hxge hxhi hres
    hY0 hYlt hInv0 hInvLe hwrlo hwrhi hwilo hwihi hz0lo hz0hi
  have hp := avx2RegisterPipeline_correct px py are aim bre bim m aRe aIm bArr i
    hbd_x hmul hsqr hdiv hround_re hround_im
  refine ⟨h96, h128, hwidth, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hp.1
  · exact hp.2.1
  · exact hp.2.2.1
  · exact hp.2.2.2.1
  · exact hp.2.2.2.2.1
  · exact hp.2.2.2.2.2.1
  · exact hp.2.2.2.2.2.2.1
  · exact hp.2.2.2.2.2.2.2

end FixedPoint

namespace FixedPoint

def pipelinePx : Vec4 := fun _ => fxrOfNat 3
def pipelinePy : Vec4 := fun _ => fxrOfNat (2 ^ 34)
def pipelineAre : Vec4 := fun _ => fxrOfNat 7
def pipelineAim : Vec4 := fun _ => fxrOfNat 11
def pipelineBre : Vec4 := fun _ => fxrOfNat 13
def pipelineBim : Vec4 := fun _ => fxrOfNat 17
def pipelineArr : Fin (4 * 1) → Fxr := fun _ => fxrOfNat (2 ^ 34)
def pipelineIdx : Fin (4 * 1) := ⟨0, by decide⟩

/-- Concrete call-site instance: every register/pipeline bound hypothesis is
discharged by evaluation; only the Safe5 parameter hypotheses remain explicit. -/
theorem avx2Safe5Pipeline_combined_concrete
    {F x Xmax Ymax invSigma wr wi z0 : Int} {s0 : State5} {b : Bool}
    (hs0 : InBox g0Lo g0Hi s0)
    (hF0 : 0 ≤ F) (hhi : mulQ64 3 F ≤ Ymax)
    (hxge : pow2 64 ≤ x) (hxhi : x ≤ Xmax)
    (hres : mulQ64 Xmax Ymax ≤ twoRaw + Dmax)
    (hY0 : 0 ≤ Ymax) (hYlt : Ymax < pow2 95)
    (hInv0 : 0 ≤ invSigma) (hInvLe : invSigma ≤ pow2 58)
    (hwrlo : -pow2 64 ≤ wr) (hwrhi : wr ≤ pow2 64)
    (hwilo : -pow2 64 ≤ wi) (hwihi : wi ≤ pow2 64)
    (hz0lo : 0 ≤ z0) (hz0hi : z0 ≤ 18) :
    Safe5 96 s0 (completePinnedChainSteps F x invSigma wr wi z0 b) ∧
    Safe5 128 s0 (completePinnedChainSteps F x invSigma wr wi z0 b) ∧
    (runWrapped5 96 (completePinnedChainSteps F x invSigma wr wi z0 b) s0 =
      runWrapped5 128 (completePinnedChainSteps F x invSigma wr wi z0 b) s0) ∧
    ((fun j : Fin 4 => raw (avx2FxrMulX4 pipelinePx pipelinePy j)) =
        regFxrMulX4 (fun j => raw (pipelinePx j)) (fun j => raw (pipelinePy j))) ∧
    ((fun j : Fin 4 => raw (avx2FxrSqrX4 pipelinePx j)) =
        regFxrSqrX4 (fun j => raw (pipelinePx j))) ∧
    ((fun j : Fin 4 => raw (avx2FxrHalfX4 pipelinePx j)) =
        regFxrHalfX4 (fun j => raw (pipelinePx j))) ∧
    ((fun j : Fin 4 => raw ((avx2FxcMulX4 pipelineAre pipelineAim pipelineBre pipelineBim).1 j)) =
        (fxcMulX4Reg (fun j => raw (pipelineAre j)) (fun j => raw (pipelineAim j))
          (fun j => raw (pipelineBre j)) (fun j => raw (pipelineBim j))).1) ∧
    ((fun j : Fin 4 => raw ((avx2FxcMulX4 pipelineAre pipelineAim pipelineBre pipelineBim).2 j)) =
        (fxcMulX4Reg (fun j => raw (pipelineAre j)) (fun j => raw (pipelineAim j))
          (fun j => raw (pipelineBre j)) (fun j => raw (pipelineBim j))).2) ∧
    (∀ j : Fin 4, signedRaw (avx2FxrDivX4 pipelinePx pipelinePy j) =
        innerFxrDivModel (signedRaw (pipelinePx j)) (signedRaw (pipelinePy j))) ∧
    (fxrRoundLimbs ((avx2VectDivSelfadjFFT pipelineArr pipelineArr pipelineArr).1 pipelineIdx) =
      innerFxrRoundDivArray (fun k => signedRaw (pipelineArr k))
        (fun k => signedRaw (pipelineArr k)) pipelineIdx) ∧
    (fxrRoundLimbs ((avx2VectDivSelfadjFFT pipelineArr pipelineArr pipelineArr).2 pipelineIdx) =
      innerFxrRoundDivArray (fun k => signedRaw (pipelineArr k))
        (fun k => signedRaw (pipelineArr k)) pipelineIdx) := by
  refine avx2Safe5Pipeline_combined (b := b)
    hs0 hF0 hhi hxge hxhi hres hY0 hYlt hInv0 hInvLe hwrlo hwrhi hwilo hwihi hz0lo hz0hi
    pipelinePx pipelinePy pipelineAre pipelineAim pipelineBre pipelineBim 1
    pipelineArr pipelineArr pipelineArr pipelineIdx ?_ ?_ ?_ ?_ ?_ ?_
  · intro j; dsimp [pipelinePx]; native_decide
  · intro j; dsimp [pipelinePx, pipelinePy]; native_decide
  · intro j; dsimp [pipelinePx]; native_decide
  · intro j; dsimp [pipelinePx, pipelinePy]; native_decide
  · dsimp [pipelineArr, pipelineIdx]; native_decide
  · dsimp [pipelineArr, pipelineIdx]; native_decide

end FixedPoint

namespace FixedPoint

theorem avx2Safe5Pipeline_combined_den
    {F x Xmax Ymax invSigma wr wi z0 : Int} {s0 : State5} {b : Bool}
    (hs0 : InBox g0Lo g0Hi s0)
    (hF0 : 0 ≤ F) (hhi : mulQ64 3 F ≤ Ymax)
    (hxge : pow2 64 ≤ x) (hxhi : x ≤ Xmax)
    (hres : mulQ64 Xmax Ymax ≤ twoRaw + Dmax)
    (hY0 : 0 ≤ Ymax) (hYlt : Ymax < pow2 95)
    (hInv0 : 0 ≤ invSigma) (hInvLe : invSigma ≤ pow2 58)
    (hwrlo : -pow2 64 ≤ wr) (hwrhi : wr ≤ pow2 64)
    (hwilo : -pow2 64 ≤ wi) (hwihi : wi ≤ pow2 64)
    (hz0lo : 0 ≤ z0) (hz0hi : z0 ≤ 18)
    (px py are aim bre bim : Vec4) (m : Nat)
    (aRe aIm bArr : Fin (4 * m) → Fxr) (i : Fin (4 * m))
    (hmul : ∀ j : Fin 4,
      (signedRaw (px j)).natAbs * (signedRaw (py j)).natAbs < 2 ^ 95)
    (hsqr : ∀ j : Fin 4,
      (signedRaw (px j)).natAbs * (signedRaw (px j)).natAbs < 2 ^ 95)
    (hden_py : ∀ j : Fin 4, 2 ^ 33 < (signedRaw (py j)).natAbs)
    (hden_b : 2 ^ 33 < (signedRaw (bArr i)).natAbs) :
    Safe5 96 s0 (completePinnedChainSteps F x invSigma wr wi z0 b) ∧
    Safe5 128 s0 (completePinnedChainSteps F x invSigma wr wi z0 b) ∧
    (runWrapped5 96 (completePinnedChainSteps F x invSigma wr wi z0 b) s0 =
      runWrapped5 128 (completePinnedChainSteps F x invSigma wr wi z0 b) s0) ∧
    ((fun j : Fin 4 => raw (avx2FxrMulX4 px py j)) =
        regFxrMulX4 (fun j => raw (px j)) (fun j => raw (py j))) ∧
    ((fun j : Fin 4 => raw (avx2FxrSqrX4 px j)) =
        regFxrSqrX4 (fun j => raw (px j))) ∧
    ((fun j : Fin 4 => raw (avx2FxrHalfCX4 px j)) =
        regFxrHalfX4 (fun j => raw (px j))) ∧
    ((fun j : Fin 4 => raw ((avx2FxcMulX4 are aim bre bim).1 j)) =
        (fxcMulX4Reg (fun j => raw (are j)) (fun j => raw (aim j))
          (fun j => raw (bre j)) (fun j => raw (bim j))).1) ∧
    ((fun j : Fin 4 => raw ((avx2FxcMulX4 are aim bre bim).2 j)) =
        (fxcMulX4Reg (fun j => raw (are j)) (fun j => raw (aim j))
          (fun j => raw (bre j)) (fun j => raw (bim j))).2) ∧
    (∀ j : Fin 4, signedRaw (avx2FxrDivX4 px py j) =
        innerFxrDivModel (signedRaw (px j)) (signedRaw (py j))) ∧
    (fxrRoundLimbs ((avx2VectDivSelfadjFFT aRe aIm bArr).1 i) =
      innerFxrRoundDivArray (fun k => signedRaw (aRe k))
        (fun k => signedRaw (bArr k)) i) ∧
    (fxrRoundLimbs ((avx2VectDivSelfadjFFT aRe aIm bArr).2 i) =
      innerFxrRoundDivArray (fun k => signedRaw (aIm k))
        (fun k => signedRaw (bArr k)) i) := by
  have h96 := paramDmax_trace_safe5_96 (b := b) hs0 hF0 hhi hxge hxhi hres hY0 hYlt
    hInv0 hInvLe hwrlo hwrhi hwilo hwihi hz0lo hz0hi
  have h128 := paramDmax_trace_safe5_128 (b := b) hs0 hF0 hhi hxge hxhi hres hY0 hYlt
    hInv0 hInvLe hwrlo hwrhi hwilo hwihi hz0lo hz0hi
  have hwidth := paramDmax_trace_width_independent (b := b) hs0 hF0 hhi hxge hxhi hres
    hY0 hYlt hInv0 hInvLe hwrlo hwrhi hwilo hwihi hz0lo hz0hi
  refine ⟨h96, h128, hwidth, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact raw_avx2FxrMulX4 px py
  · exact raw_avx2FxrSqrX4 px
  · exact raw_avx2FxrHalfC px
  · funext j
    exact raw_avx2FxcMulX4_re are aim bre bim j
  · funext j
    exact raw_avx2FxcMulX4_im are aim bre bim j
  · intro j
    exact avx2FxrDivX4_signedRaw_of_den_ge px py hden_py j
  · exact avx2VectDivSelfadjFFT_roundReal_eq_innerRoundDiv_of_den_ge
      aRe aIm bArr i hden_b
  · exact avx2VectDivSelfadjFFT_roundImag_eq_innerRoundDiv_of_den_ge
      aRe aIm bArr i hden_b

end FixedPoint
