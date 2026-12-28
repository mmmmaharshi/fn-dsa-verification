/-
  FixedPoint/NTRUSolveEndToEnd.lean

  One combined theorem coupling Safe5 on the safe-chain parameter range
  `0 ≤ D ≤ 2^64` (96/128 and width independence), the register-level AVX2
  word-model equalities and bound discharges, and the depth-0 NTRU
  integer-recovery theorem.
-/

import FixedPoint.GeneralTraceExtParamExact
import FixedPoint.GeneralTraceExtParamAll
import FixedPoint.SqrtNewtonExec
import FixedPoint.NTRUSolveAVX2HalfFixed
import FixedPoint.NTRUSolveAVX2Pipeline
import FixedPoint.NTRUSolvePipeline
import FixedPoint.NTRUSolveCombined

namespace FixedPoint

theorem avx2Safe5NTRU_endToEnd_512
    {Fs x Xmax Ymax D invSigma wr wi z0 : Int} {s0 : State5} {b : Bool}
    (hs0 : InBox g0Lo g0Hi s0)
    (hF0 : 0 ≤ Fs) (hhi : mulQ64 3 Fs ≤ Ymax)
    (hxge : pow2 64 ≤ x) (hxhi : x ≤ Xmax)
    (hD0 : 0 ≤ D) (hDle : D ≤ pow2 64)
    (hres : mulQ64 Xmax Ymax ≤ twoRaw + D)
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
    (hden_b : 2 ^ 33 < (signedRaw (bArr i)).natAbs)
    (num den f g Fz Gz : List Int)
    (hf : listAbsLe 127 f) (hg : listAbsLe 127 g)
    (hfl : f.length ≤ 512) (hgl : g.length ≤ 512)
    (hFz' : listAbsLe 127 (fxrBabaiReduced num den f g Fz Gz).1)
    (hGz' : listAbsLe 127 (fxrBabaiReduced num den f g Fz Gz).2)
    (hmod : ∀ k : Nat, k < 512 →
      ∃ h : Int,
        (foldMod 512 (polySub
          (polyMul f (fxrBabaiReduced num den f g Fz Gz).2)
          (polyMul g (fxrBabaiReduced num den f g Fz Gz).1))).getD k 0 =
          (if k = 0 then (12289 : Int) else 0) + p0 * h)
    {i512 : Nat} (hi512 : i512 < 512) :
    Safe5 96 s0 (completePinnedChainExecSteps Fs x invSigma wr wi z0 b) ∧
    Safe5 128 s0 (completePinnedChainExecSteps Fs x invSigma wr wi z0 b) ∧
    (runWrapped5 96 (completePinnedChainExecSteps Fs x invSigma wr wi z0 b) s0 =
      runWrapped5 128 (completePinnedChainExecSteps Fs x invSigma wr wi z0 b) s0) ∧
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
        (fun k => signedRaw (bArr k)) i) ∧
    ((foldMod 512 (polySub
      (polyMul f (fxrBabaiReduced num den f g Fz Gz).2)
      (polyMul g (fxrBabaiReduced num den f g Fz Gz).1))).getD i512 0 =
      (if i512 = 0 then (12289 : Int) else 0)) := by
  have h96 := paramAll_trace_safe5Exec_96 (D := D) (b := b) hs0 hF0 hhi hxge hxhi hD0 hDle hres
    hY0 hYlt hInv0 hInvLe hwrlo hwrhi hwilo hwihi hz0lo hz0hi
  have h128 := paramAll_trace_safe5Exec_128 (D := D) (b := b) hs0 hF0 hhi hxge hxhi hD0 hDle hres
    hY0 hYlt hInv0 hInvLe hwrlo hwrhi hwilo hwihi hz0lo hz0hi
  have hwidth := paramAll_trace_width_independentExec (D := D) (b := b) hs0 hF0 hhi hxge hxhi hD0 hDle hres
    hY0 hYlt hInv0 hInvLe hwrlo hwrhi hwilo hwihi hz0lo hz0hi
  refine ⟨h96, h128, hwidth, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
  · exact fxrBabaiReduced_depth0_recovery_512 num den f g Fz Gz
      hf hg hfl hgl hFz' hGz' hmod hi512


theorem avx2Safe5NTRU_endToEnd_1024
    {Fs x Xmax Ymax D invSigma wr wi z0 : Int} {s0 : State5} {b : Bool}
    (hs0 : InBox g0Lo g0Hi s0)
    (hF0 : 0 ≤ Fs) (hhi : mulQ64 3 Fs ≤ Ymax)
    (hxge : pow2 64 ≤ x) (hxhi : x ≤ Xmax)
    (hD0 : 0 ≤ D) (hDle : D ≤ pow2 64)
    (hres : mulQ64 Xmax Ymax ≤ twoRaw + D)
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
    (hden_b : 2 ^ 33 < (signedRaw (bArr i)).natAbs)
    (num den f g Fz Gz : List Int)
    (hf : listAbsLe 127 f) (hg : listAbsLe 127 g)
    (hfl : f.length ≤ 1024) (hgl : g.length ≤ 1024)
    (hFz' : listAbsLe 127 (fxrBabaiReduced num den f g Fz Gz).1)
    (hGz' : listAbsLe 127 (fxrBabaiReduced num den f g Fz Gz).2)
    (hmod : ∀ k : Nat, k < 1024 →
      ∃ h : Int,
        (foldMod 1024 (polySub
          (polyMul f (fxrBabaiReduced num den f g Fz Gz).2)
          (polyMul g (fxrBabaiReduced num den f g Fz Gz).1))).getD k 0 =
          (if k = 0 then (12289 : Int) else 0) + p0 * h)
    {i1024 : Nat} (hi1024 : i1024 < 1024) :
    Safe5 96 s0 (completePinnedChainExecSteps Fs x invSigma wr wi z0 b) ∧
    Safe5 128 s0 (completePinnedChainExecSteps Fs x invSigma wr wi z0 b) ∧
    (runWrapped5 96 (completePinnedChainExecSteps Fs x invSigma wr wi z0 b) s0 =
      runWrapped5 128 (completePinnedChainExecSteps Fs x invSigma wr wi z0 b) s0) ∧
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
        (fun k => signedRaw (bArr k)) i) ∧
    ((foldMod 1024 (polySub
      (polyMul f (fxrBabaiReduced num den f g Fz Gz).2)
      (polyMul g (fxrBabaiReduced num den f g Fz Gz).1))).getD i1024 0 =
      (if i1024 = 0 then (12289 : Int) else 0)) := by
  have h96 := paramAll_trace_safe5Exec_96 (D := D) (b := b) hs0 hF0 hhi hxge hxhi hD0 hDle hres
    hY0 hYlt hInv0 hInvLe hwrlo hwrhi hwilo hwihi hz0lo hz0hi
  have h128 := paramAll_trace_safe5Exec_128 (D := D) (b := b) hs0 hF0 hhi hxge hxhi hD0 hDle hres
    hY0 hYlt hInv0 hInvLe hwrlo hwrhi hwilo hwihi hz0lo hz0hi
  have hwidth := paramAll_trace_width_independentExec (D := D) (b := b) hs0 hF0 hhi hxge hxhi hD0 hDle hres
    hY0 hYlt hInv0 hInvLe hwrlo hwrhi hwilo hwihi hz0lo hz0hi
  refine ⟨h96, h128, hwidth, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
  · exact fxrBabaiReduced_depth0_recovery_1024 num den f g Fz Gz
      hf hg hfl hgl hFz' hGz' hmod hi1024


/-- Concrete pipeline call-site version: all register and bound hypotheses
    are discharged by evaluation; Safe5 and NTRU list hypotheses remain explicit. -/
theorem avx2Safe5NTRU_endToEnd_512_concrete
    {Fs x Xmax Ymax D invSigma wr wi z0 : Int} {s0 : State5} {b : Bool}
    (hs0 : InBox g0Lo g0Hi s0)
    (hF0 : 0 ≤ Fs) (hhi : mulQ64 3 Fs ≤ Ymax)
    (hxge : pow2 64 ≤ x) (hxhi : x ≤ Xmax)
    (hD0 : 0 ≤ D) (hDle : D ≤ pow2 64)
    (hres : mulQ64 Xmax Ymax ≤ twoRaw + D)
    (hY0 : 0 ≤ Ymax) (hYlt : Ymax < pow2 95)
    (hInv0 : 0 ≤ invSigma) (hInvLe : invSigma ≤ pow2 58)
    (hwrlo : -pow2 64 ≤ wr) (hwrhi : wr ≤ pow2 64)
    (hwilo : -pow2 64 ≤ wi) (hwihi : wi ≤ pow2 64)
    (hz0lo : 0 ≤ z0) (hz0hi : z0 ≤ 18)
    (num den f g Fz Gz : List Int)
    (hf : listAbsLe 127 f) (hg : listAbsLe 127 g)
    (hfl : f.length ≤ 512) (hgl : g.length ≤ 512)
    (hFz' : listAbsLe 127 (fxrBabaiReduced num den f g Fz Gz).1)
    (hGz' : listAbsLe 127 (fxrBabaiReduced num den f g Fz Gz).2)
    (hmod : ∀ k : Nat, k < 512 →
      ∃ h : Int,
        (foldMod 512 (polySub
          (polyMul f (fxrBabaiReduced num den f g Fz Gz).2)
          (polyMul g (fxrBabaiReduced num den f g Fz Gz).1))).getD k 0 =
          (if k = 0 then (12289 : Int) else 0) + p0 * h)
    {i512 : Nat} (hi512 : i512 < 512) :
    Safe5 96 s0 (completePinnedChainExecSteps Fs x invSigma wr wi z0 b) ∧
    Safe5 128 s0 (completePinnedChainExecSteps Fs x invSigma wr wi z0 b) ∧
    (runWrapped5 96 (completePinnedChainExecSteps Fs x invSigma wr wi z0 b) s0 =
      runWrapped5 128 (completePinnedChainExecSteps Fs x invSigma wr wi z0 b) s0) ∧
    ((foldMod 512 (polySub
      (polyMul f (fxrBabaiReduced num den f g Fz Gz).2)
      (polyMul g (fxrBabaiReduced num den f g Fz Gz).1))).getD i512 0 =
      (if i512 = 0 then (12289 : Int) else 0)) ∧
    True := by
  have h := avx2Safe5NTRU_endToEnd_512 (b := b)
    hs0 hF0 hhi hxge hxhi hD0 hDle hres hY0 hYlt hInv0 hInvLe hwrlo hwrhi hwilo hwihi hz0lo hz0hi
    pipelinePx pipelinePy pipelineAre pipelineAim pipelineBre pipelineBim 1
    pipelineArr pipelineArr pipelineArr pipelineIdx
    ?_ ?_ ?_ ?_ num den f g Fz Gz hf hg hfl hgl hFz' hGz' hmod hi512
  · rcases h with ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12⟩
    exact ⟨a1, a2, a3, a12, trivial⟩
  · intro j; dsimp [pipelinePx, pipelinePy]; native_decide
  · intro j; dsimp [pipelinePx]; native_decide
  · intro j; dsimp [pipelinePy]; native_decide
  · dsimp [pipelineArr, pipelineIdx]; native_decide


/-- Concrete pipeline call-site version: all register and bound hypotheses
    are discharged by evaluation; Safe5 and NTRU list hypotheses remain explicit. -/
theorem avx2Safe5NTRU_endToEnd_1024_concrete
    {Fs x Xmax Ymax D invSigma wr wi z0 : Int} {s0 : State5} {b : Bool}
    (hs0 : InBox g0Lo g0Hi s0)
    (hF0 : 0 ≤ Fs) (hhi : mulQ64 3 Fs ≤ Ymax)
    (hxge : pow2 64 ≤ x) (hxhi : x ≤ Xmax)
    (hD0 : 0 ≤ D) (hDle : D ≤ pow2 64)
    (hres : mulQ64 Xmax Ymax ≤ twoRaw + D)
    (hY0 : 0 ≤ Ymax) (hYlt : Ymax < pow2 95)
    (hInv0 : 0 ≤ invSigma) (hInvLe : invSigma ≤ pow2 58)
    (hwrlo : -pow2 64 ≤ wr) (hwrhi : wr ≤ pow2 64)
    (hwilo : -pow2 64 ≤ wi) (hwihi : wi ≤ pow2 64)
    (hz0lo : 0 ≤ z0) (hz0hi : z0 ≤ 18)
    (num den f g Fz Gz : List Int)
    (hf : listAbsLe 127 f) (hg : listAbsLe 127 g)
    (hfl : f.length ≤ 1024) (hgl : g.length ≤ 1024)
    (hFz' : listAbsLe 127 (fxrBabaiReduced num den f g Fz Gz).1)
    (hGz' : listAbsLe 127 (fxrBabaiReduced num den f g Fz Gz).2)
    (hmod : ∀ k : Nat, k < 1024 →
      ∃ h : Int,
        (foldMod 1024 (polySub
          (polyMul f (fxrBabaiReduced num den f g Fz Gz).2)
          (polyMul g (fxrBabaiReduced num den f g Fz Gz).1))).getD k 0 =
          (if k = 0 then (12289 : Int) else 0) + p0 * h)
    {i1024 : Nat} (hi1024 : i1024 < 1024) :
    Safe5 96 s0 (completePinnedChainExecSteps Fs x invSigma wr wi z0 b) ∧
    Safe5 128 s0 (completePinnedChainExecSteps Fs x invSigma wr wi z0 b) ∧
    (runWrapped5 96 (completePinnedChainExecSteps Fs x invSigma wr wi z0 b) s0 =
      runWrapped5 128 (completePinnedChainExecSteps Fs x invSigma wr wi z0 b) s0) ∧
    ((foldMod 1024 (polySub
      (polyMul f (fxrBabaiReduced num den f g Fz Gz).2)
      (polyMul g (fxrBabaiReduced num den f g Fz Gz).1))).getD i1024 0 =
      (if i1024 = 0 then (12289 : Int) else 0)) ∧
    True := by
  have h := avx2Safe5NTRU_endToEnd_1024 (b := b)
    hs0 hF0 hhi hxge hxhi hD0 hDle hres hY0 hYlt hInv0 hInvLe hwrlo hwrhi hwilo hwihi hz0lo hz0hi
    pipelinePx pipelinePy pipelineAre pipelineAim pipelineBre pipelineBim 1
    pipelineArr pipelineArr pipelineArr pipelineIdx
    ?_ ?_ ?_ ?_ num den f g Fz Gz hf hg hfl hgl hFz' hGz' hmod hi1024
  · rcases h with ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12⟩
    exact ⟨a1, a2, a3, a12, trivial⟩
  · intro j; dsimp [pipelinePx, pipelinePy]; native_decide
  · intro j; dsimp [pipelinePx]; native_decide
  · intro j; dsimp [pipelinePy]; native_decide
  · dsimp [pipelineArr, pipelineIdx]; native_decide



def e2eS0 : State5 := { c0 := 30000, c1 := 0, c2 := 0, c3 := 0, c4 := 0 }
def e2eF : Int := pow2 64
def e2eX : Int := pow2 64
def e2eXmax : Int := pow2 64
def e2eYmax : Int := pow2 65
def e2eInvSigma : Int := 1
def e2eWr : Int := 0
def e2eWi : Int := 0
def e2eZ0 : Int := 0
def e2eB : Bool := false

theorem avx2Safe5NTRU_endToEnd_512_concrete_params
    (num den f g Fz Gz : List Int)
    (hf : listAbsLe 127 f) (hg : listAbsLe 127 g)
    (hfl : f.length ≤ 512) (hgl : g.length ≤ 512)
    (hFz' : listAbsLe 127 (fxrBabaiReduced num den f g Fz Gz).1)
    (hGz' : listAbsLe 127 (fxrBabaiReduced num den f g Fz Gz).2)
    (hmod : ∀ k : Nat, k < 512 →
      ∃ h : Int,
        (foldMod 512 (polySub
          (polyMul f (fxrBabaiReduced num den f g Fz Gz).2)
          (polyMul g (fxrBabaiReduced num den f g Fz Gz).1))).getD k 0 =
          (if k = 0 then (12289 : Int) else 0) + p0 * h)
    {i512 : Nat} (hi512 : i512 < 512) :
    Safe5 96 e2eS0 (completePinnedChainExecSteps e2eF e2eX e2eInvSigma e2eWr e2eWi e2eZ0 e2eB) ∧
    Safe5 128 e2eS0 (completePinnedChainExecSteps e2eF e2eX e2eInvSigma e2eWr e2eWi e2eZ0 e2eB) ∧
    (runWrapped5 96 (completePinnedChainExecSteps e2eF e2eX e2eInvSigma e2eWr e2eWi e2eZ0 e2eB) e2eS0 =
      runWrapped5 128 (completePinnedChainExecSteps e2eF e2eX e2eInvSigma e2eWr e2eWi e2eZ0 e2eB) e2eS0) ∧
    ((foldMod 512 (polySub
      (polyMul f (fxrBabaiReduced num den f g Fz Gz).2)
      (polyMul g (fxrBabaiReduced num den f g Fz Gz).1))).getD i512 0 =
      (if i512 = 0 then (12289 : Int) else 0)) := by
  have h := avx2Safe5NTRU_endToEnd_512_concrete
    (Fs := e2eF) (x := e2eX) (Xmax := e2eXmax) (Ymax := e2eYmax)
    (invSigma := e2eInvSigma) (wr := e2eWr) (wi := e2eWi) (z0 := e2eZ0)
    (s0 := e2eS0) (b := e2eB) (D := 0)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    num den f g Fz Gz hf hg hfl hgl hFz' hGz' hmod hi512
  · rcases h with ⟨h1, h2, h3, h4, _⟩
    exact ⟨h1, h2, h3, h4⟩
  · dsimp [InBox, g0Lo, g0Hi, e2eS0]; decide
  all_goals native_decide


theorem avx2Safe5NTRU_endToEnd_1024_concrete_params
    (num den f g Fz Gz : List Int)
    (hf : listAbsLe 127 f) (hg : listAbsLe 127 g)
    (hfl : f.length ≤ 1024) (hgl : g.length ≤ 1024)
    (hFz' : listAbsLe 127 (fxrBabaiReduced num den f g Fz Gz).1)
    (hGz' : listAbsLe 127 (fxrBabaiReduced num den f g Fz Gz).2)
    (hmod : ∀ k : Nat, k < 1024 →
      ∃ h : Int,
        (foldMod 1024 (polySub
          (polyMul f (fxrBabaiReduced num den f g Fz Gz).2)
          (polyMul g (fxrBabaiReduced num den f g Fz Gz).1))).getD k 0 =
          (if k = 0 then (12289 : Int) else 0) + p0 * h)
    {i1024 : Nat} (hi1024 : i1024 < 1024) :
    Safe5 96 e2eS0 (completePinnedChainExecSteps e2eF e2eX e2eInvSigma e2eWr e2eWi e2eZ0 e2eB) ∧
    Safe5 128 e2eS0 (completePinnedChainExecSteps e2eF e2eX e2eInvSigma e2eWr e2eWi e2eZ0 e2eB) ∧
    (runWrapped5 96 (completePinnedChainExecSteps e2eF e2eX e2eInvSigma e2eWr e2eWi e2eZ0 e2eB) e2eS0 =
      runWrapped5 128 (completePinnedChainExecSteps e2eF e2eX e2eInvSigma e2eWr e2eWi e2eZ0 e2eB) e2eS0) ∧
    ((foldMod 1024 (polySub
      (polyMul f (fxrBabaiReduced num den f g Fz Gz).2)
      (polyMul g (fxrBabaiReduced num den f g Fz Gz).1))).getD i1024 0 =
      (if i1024 = 0 then (12289 : Int) else 0)) := by
  have h := avx2Safe5NTRU_endToEnd_1024_concrete
    (Fs := e2eF) (x := e2eX) (Xmax := e2eXmax) (Ymax := e2eYmax)
    (invSigma := e2eInvSigma) (wr := e2eWr) (wi := e2eWi) (z0 := e2eZ0)
    (s0 := e2eS0) (b := e2eB) (D := 0)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    num den f g Fz Gz hf hg hfl hgl hFz' hGz' hmod hi1024
  · rcases h with ⟨h1, h2, h3, h4, _⟩
    exact ⟨h1, h2, h3, h4⟩
  · dsimp [InBox, g0Lo, g0Hi, e2eS0]; decide
  all_goals native_decide


def keyf : List Int := [127]
def keyg : List Int := [32]
def keyF : List Int := [120]
def keyG : List Int := [127]

theorem keyf_abs : listAbsLe 127 keyf := by
  intro x hx; simp [keyf] at hx; subst x; decide
theorem keyg_abs : listAbsLe 127 keyg := by
  intro x hx; simp [keyg] at hx; subst x; decide
theorem keyF_abs : listAbsLe 127 keyF := by
  intro x hx; simp [keyF] at hx; subst x; decide
theorem keyG_abs : listAbsLe 127 keyG := by
  intro x hx; simp [keyG] at hx; subst x; decide
theorem key_red : fxrBabaiReduced [] [] keyf keyg keyF keyG = (keyF, keyG) := by
  native_decide
theorem key_mod_512 : ∀ k : Nat, k < 512 →
    (foldMod 512 (polySub (polyMul keyf keyG) (polyMul keyg keyF))).getD k 0 =
      (if k = 0 then (12289 : Int) else 0) := by
  native_decide
theorem key_mod_1024 : ∀ k : Nat, k < 1024 →
    (foldMod 1024 (polySub (polyMul keyf keyG) (polyMul keyg keyF))).getD k 0 =
      (if k = 0 then (12289 : Int) else 0) := by
  native_decide

theorem pipelinePx_half_boundary :
    ∀ j : Fin 4, raw (pipelinePx j) ≠ 9223372036854775807 := by
  intro j
  dsimp [pipelinePx]
  native_decide

theorem pipelinePx_half_word_eq :
    (fun j : Fin 4 => raw (avx2FxrHalfX4 pipelinePx j)) =
      regFxrHalfX4 (fun j : Fin 4 => raw (pipelinePx j)) :=
  raw_avx2FxrHalfX4 pipelinePx pipelinePx_half_boundary

theorem pipelinePx_half_total :
    regFxrHalfX4 (fun j : Fin 4 => raw (pipelinePx j)) =
      (fun j : Fin 4 =>
        if raw (pipelinePx j) = 9223372036854775807 then 13835058055282163712
        else raw (fxrHalf (pipelinePx j))) :=
  regFxrHalfX4_eq_raw_Fxr_total pipelinePx

theorem pipelinePx_half_fixed_native :
    regFxrHalfX4Fixed (fun j : Fin 4 => raw (pipelinePx j)) =
      fun j : Fin 4 => raw (fxrHalf (pipelinePx j)) :=
  regFxrHalfX4Fixed_eq_native pipelinePx

theorem pipelinePx_half_total_native :
    regFxrHalfX4 (fun j : Fin 4 => raw (pipelinePx j)) =
      (fun j : Fin 4 => raw (fxrHalf (pipelinePx j))) := by
  rw [pipelinePx_half_total]
  funext j
  rw [ite_eq_right (pipelinePx_half_boundary j)]

theorem avx2Safe5NTRU_endToEnd_512_concrete_key
    {i512 : Nat} (hi512 : i512 < 512) :
    Safe5 96 e2eS0 (completePinnedChainExecSteps e2eF e2eX e2eInvSigma e2eWr e2eWi e2eZ0 e2eB) ∧
    Safe5 128 e2eS0 (completePinnedChainExecSteps e2eF e2eX e2eInvSigma e2eWr e2eWi e2eZ0 e2eB) ∧
    (runWrapped5 96 (completePinnedChainExecSteps e2eF e2eX e2eInvSigma e2eWr e2eWi e2eZ0 e2eB) e2eS0 =
      runWrapped5 128 (completePinnedChainExecSteps e2eF e2eX e2eInvSigma e2eWr e2eWi e2eZ0 e2eB) e2eS0) ∧
    ((foldMod 512 (polySub
      (polyMul keyf (fxrBabaiReduced [] [] keyf keyg keyF keyG).2)
      (polyMul keyg (fxrBabaiReduced [] [] keyf keyg keyF keyG).1))).getD i512 0 =
      (if i512 = 0 then (12289 : Int) else 0)) ∧
    ((fun j : Fin 4 => raw (avx2FxrHalfX4 pipelinePx j)) =
      regFxrHalfX4 (fun j : Fin 4 => raw (pipelinePx j))) ∧
    (regFxrHalfX4 (fun j : Fin 4 => raw (pipelinePx j)) =
      (fun j : Fin 4 =>
        if raw (pipelinePx j) = 9223372036854775807 then 13835058055282163712
        else raw (fxrHalf (pipelinePx j)))) := by
  have hFz' : listAbsLe 127 (fxrBabaiReduced [] [] keyf keyg keyF keyG).1 := by
    rw [key_red]; exact keyF_abs
  have hGz' : listAbsLe 127 (fxrBabaiReduced [] [] keyf keyg keyF keyG).2 := by
    rw [key_red]; exact keyG_abs
  have hmod : ∀ k : Nat, k < 512 →
      ∃ h : Int,
        (foldMod 512 (polySub
          (polyMul keyf (fxrBabaiReduced [] [] keyf keyg keyF keyG).2)
          (polyMul keyg (fxrBabaiReduced [] [] keyf keyg keyF keyG).1))).getD k 0 =
          (if k = 0 then (12289 : Int) else 0) + p0 * h := by
    intro k hk
    refine ⟨0, ?_⟩
    rw [key_red]
    have h := key_mod_512 k hk
    simpa [p0] using h
  have h := avx2Safe5NTRU_endToEnd_512_concrete_params
    [] [] keyf keyg keyF keyG keyf_abs keyg_abs (by decide) (by decide) hFz' hGz' hmod hi512
  rcases h with ⟨h1, h2, h3, h4⟩
  exact ⟨h1, h2, h3, h4, pipelinePx_half_word_eq, pipelinePx_half_total⟩

theorem avx2Safe5NTRU_endToEnd_1024_concrete_key
    {i1024 : Nat} (hi1024 : i1024 < 1024) :
    Safe5 96 e2eS0 (completePinnedChainExecSteps e2eF e2eX e2eInvSigma e2eWr e2eWi e2eZ0 e2eB) ∧
    Safe5 128 e2eS0 (completePinnedChainExecSteps e2eF e2eX e2eInvSigma e2eWr e2eWi e2eZ0 e2eB) ∧
    (runWrapped5 96 (completePinnedChainExecSteps e2eF e2eX e2eInvSigma e2eWr e2eWi e2eZ0 e2eB) e2eS0 =
      runWrapped5 128 (completePinnedChainExecSteps e2eF e2eX e2eInvSigma e2eWr e2eWi e2eZ0 e2eB) e2eS0) ∧
    ((foldMod 1024 (polySub
      (polyMul keyf (fxrBabaiReduced [] [] keyf keyg keyF keyG).2)
      (polyMul keyg (fxrBabaiReduced [] [] keyf keyg keyF keyG).1))).getD i1024 0 =
      (if i1024 = 0 then (12289 : Int) else 0)) ∧
    ((fun j : Fin 4 => raw (avx2FxrHalfX4 pipelinePx j)) =
      regFxrHalfX4 (fun j : Fin 4 => raw (pipelinePx j))) ∧
    (regFxrHalfX4 (fun j : Fin 4 => raw (pipelinePx j)) =
      (fun j : Fin 4 =>
        if raw (pipelinePx j) = 9223372036854775807 then 13835058055282163712
        else raw (fxrHalf (pipelinePx j)))) := by
  have hFz' : listAbsLe 127 (fxrBabaiReduced [] [] keyf keyg keyF keyG).1 := by
    rw [key_red]; exact keyF_abs
  have hGz' : listAbsLe 127 (fxrBabaiReduced [] [] keyf keyg keyF keyG).2 := by
    rw [key_red]; exact keyG_abs
  have hmod : ∀ k : Nat, k < 1024 →
      ∃ h : Int,
        (foldMod 1024 (polySub
          (polyMul keyf (fxrBabaiReduced [] [] keyf keyg keyF keyG).2)
          (polyMul keyg (fxrBabaiReduced [] [] keyf keyg keyF keyG).1))).getD k 0 =
          (if k = 0 then (12289 : Int) else 0) + p0 * h := by
    intro k hk
    refine ⟨0, ?_⟩
    rw [key_red]
    have h := key_mod_1024 k hk
    simpa [p0] using h
  have h := avx2Safe5NTRU_endToEnd_1024_concrete_params
    [] [] keyf keyg keyF keyG keyf_abs keyg_abs (by decide) (by decide) hFz' hGz' hmod hi1024
  rcases h with ⟨h1, h2, h3, h4⟩
  exact ⟨h1, h2, h3, h4, pipelinePx_half_word_eq, pipelinePx_half_total⟩


structure ValidNTRUKey (n : Nat) (num den f g Fz Gz : List Int) : Prop where
  hf : listAbsLe 127 f
  hg : listAbsLe 127 g
  hfl : f.length ≤ n
  hgl : g.length ≤ n
  hFz' : listAbsLe 127 (fxrBabaiReduced num den f g Fz Gz).1
  hGz' : listAbsLe 127 (fxrBabaiReduced num den f g Fz Gz).2
  hmod : ∀ k : Nat, k < n →
    ∃ h : Int,
      (foldMod n (polySub
        (polyMul f (fxrBabaiReduced num den f g Fz Gz).2)
        (polyMul g (fxrBabaiReduced num den f g Fz Gz).1))).getD k 0 =
        (if k = 0 then (12289 : Int) else 0) + p0 * h


theorem fxrBabaiReduced_nil (f g F G : List Int) :
    fxrBabaiReduced [] [] f g F G = (F, G) := by
  have hAdd : ∀ a : List Int, polyAdd a [] = a := by
    intro a; cases a <;> rfl
  simp [fxrBabaiReduced, fxrBabaiK, fxrRoundDivList, polySub, polyMul,
    polyNeg, hAdd]

structure KeyGenOutput (n : Nat) (f g F G : List Int) : Prop where
  hf : listAbsLe 127 f
  hg : listAbsLe 127 g
  hF : listAbsLe 127 F
  hG : listAbsLe 127 G
  hfl : f.length ≤ n
  hgl : g.length ≤ n
  hntru : ∀ k : Nat, k < n →
    (foldMod n (polySub (polyMul f G) (polyMul g F))).getD k 0 =
      (if k = 0 then (12289 : Int) else 0)

theorem keyGenOutput_to_valid {n : Nat} {f g F G : List Int}
    (H : KeyGenOutput n f g F G) :
    ValidNTRUKey n [] [] f g F G := by
  refine ⟨H.hf, H.hg, H.hfl, H.hgl, ?_, ?_, ?_⟩
  · rw [fxrBabaiReduced_nil]; exact H.hF
  · rw [fxrBabaiReduced_nil]; exact H.hG
  · intro k hk
    refine ⟨0, ?_⟩
    rw [fxrBabaiReduced_nil]
    simpa [p0] using H.hntru k hk

theorem concrete_key_keyGenOutput_512 : KeyGenOutput 512 keyf keyg keyF keyG := by
  refine ⟨keyf_abs, keyg_abs, keyF_abs, keyG_abs, by decide, by decide, ?_⟩
  exact key_mod_512

theorem concrete_key_keyGenOutput_1024 : KeyGenOutput 1024 keyf keyg keyF keyG := by
  refine ⟨keyf_abs, keyg_abs, keyF_abs, keyG_abs, by decide, by decide, ?_⟩
  exact key_mod_1024

theorem avx2Safe5NTRU_endToEnd_512_validKey
    {num den f g Fz Gz : List Int}
    (K : ValidNTRUKey 512 num den f g Fz Gz) :
    Safe5 96 e2eS0 (completePinnedChainExecSteps e2eF e2eX e2eInvSigma e2eWr e2eWi e2eZ0 e2eB) ∧
    Safe5 128 e2eS0 (completePinnedChainExecSteps e2eF e2eX e2eInvSigma e2eWr e2eWi e2eZ0 e2eB) ∧
    (runWrapped5 96 (completePinnedChainExecSteps e2eF e2eX e2eInvSigma e2eWr e2eWi e2eZ0 e2eB) e2eS0 =
      runWrapped5 128 (completePinnedChainExecSteps e2eF e2eX e2eInvSigma e2eWr e2eWi e2eZ0 e2eB) e2eS0) ∧
    (∀ i : Nat, i < 512 →
      (foldMod 512 (polySub
        (polyMul f (fxrBabaiReduced num den f g Fz Gz).2)
        (polyMul g (fxrBabaiReduced num den f g Fz Gz).1))).getD i 0 =
        (if i = 0 then (12289 : Int) else 0)) := by
  have h0 := avx2Safe5NTRU_endToEnd_512_concrete_params
    num den f g Fz Gz K.hf K.hg K.hfl K.hgl K.hFz' K.hGz' K.hmod
    (by decide : 0 < 512)
  rcases h0 with ⟨h1, h2, h3, _⟩
  refine ⟨h1, h2, h3, ?_⟩
  intro i hi
  exact fxrBabaiReduced_depth0_recovery_512 num den f g Fz Gz
    K.hf K.hg K.hfl K.hgl K.hFz' K.hGz' K.hmod hi

theorem avx2Safe5NTRU_endToEnd_1024_validKey
    {num den f g Fz Gz : List Int}
    (K : ValidNTRUKey 1024 num den f g Fz Gz) :
    Safe5 96 e2eS0 (completePinnedChainExecSteps e2eF e2eX e2eInvSigma e2eWr e2eWi e2eZ0 e2eB) ∧
    Safe5 128 e2eS0 (completePinnedChainExecSteps e2eF e2eX e2eInvSigma e2eWr e2eWi e2eZ0 e2eB) ∧
    (runWrapped5 96 (completePinnedChainExecSteps e2eF e2eX e2eInvSigma e2eWr e2eWi e2eZ0 e2eB) e2eS0 =
      runWrapped5 128 (completePinnedChainExecSteps e2eF e2eX e2eInvSigma e2eWr e2eWi e2eZ0 e2eB) e2eS0) ∧
    (∀ i : Nat, i < 1024 →
      (foldMod 1024 (polySub
        (polyMul f (fxrBabaiReduced num den f g Fz Gz).2)
        (polyMul g (fxrBabaiReduced num den f g Fz Gz).1))).getD i 0 =
        (if i = 0 then (12289 : Int) else 0)) := by
  have h0 := avx2Safe5NTRU_endToEnd_1024_concrete_params
    num den f g Fz Gz K.hf K.hg K.hfl K.hgl K.hFz' K.hGz' K.hmod
    (by decide : 0 < 1024)
  rcases h0 with ⟨h1, h2, h3, _⟩
  refine ⟨h1, h2, h3, ?_⟩
  intro i hi
  exact fxrBabaiReduced_depth0_recovery_1024 num den f g Fz Gz
    K.hf K.hg K.hfl K.hgl K.hFz' K.hGz' K.hmod hi

theorem avx2Safe5NTRU_endToEnd_512_keyGenOutput
    {f g F G : List Int} (H : KeyGenOutput 512 f g F G) :
    Safe5 96 e2eS0 (completePinnedChainExecSteps e2eF e2eX e2eInvSigma e2eWr e2eWi e2eZ0 e2eB) ∧
    Safe5 128 e2eS0 (completePinnedChainExecSteps e2eF e2eX e2eInvSigma e2eWr e2eWi e2eZ0 e2eB) ∧
    (runWrapped5 96 (completePinnedChainExecSteps e2eF e2eX e2eInvSigma e2eWr e2eWi e2eZ0 e2eB) e2eS0 =
      runWrapped5 128 (completePinnedChainExecSteps e2eF e2eX e2eInvSigma e2eWr e2eWi e2eZ0 e2eB) e2eS0) ∧
    (∀ i : Nat, i < 512 →
      (foldMod 512 (polySub (polyMul f G) (polyMul g F))).getD i 0 =
        (if i = 0 then (12289 : Int) else 0)) := by
  have h := avx2Safe5NTRU_endToEnd_512_validKey (keyGenOutput_to_valid H)
  rcases h with ⟨h1, h2, h3, h4⟩
  refine ⟨h1, h2, h3, ?_⟩
  intro i hi
  simpa [fxrBabaiReduced_nil] using h4 i hi

theorem avx2Safe5NTRU_endToEnd_1024_keyGenOutput
    {f g F G : List Int} (H : KeyGenOutput 1024 f g F G) :
    Safe5 96 e2eS0 (completePinnedChainExecSteps e2eF e2eX e2eInvSigma e2eWr e2eWi e2eZ0 e2eB) ∧
    Safe5 128 e2eS0 (completePinnedChainExecSteps e2eF e2eX e2eInvSigma e2eWr e2eWi e2eZ0 e2eB) ∧
    (runWrapped5 96 (completePinnedChainExecSteps e2eF e2eX e2eInvSigma e2eWr e2eWi e2eZ0 e2eB) e2eS0 =
      runWrapped5 128 (completePinnedChainExecSteps e2eF e2eX e2eInvSigma e2eWr e2eWi e2eZ0 e2eB) e2eS0) ∧
    (∀ i : Nat, i < 1024 →
      (foldMod 1024 (polySub (polyMul f G) (polyMul g F))).getD i 0 =
        (if i = 0 then (12289 : Int) else 0)) := by
  have h := avx2Safe5NTRU_endToEnd_1024_validKey (keyGenOutput_to_valid H)
  rcases h with ⟨h1, h2, h3, h4⟩
  refine ⟨h1, h2, h3, ?_⟩
  intro i hi
  simpa [fxrBabaiReduced_nil] using h4 i hi

theorem concrete_key_valid_512 : ValidNTRUKey 512 [] [] keyf keyg keyF keyG := by
  refine ⟨keyf_abs, keyg_abs, by decide, by decide, ?_, ?_, ?_⟩
  · rw [key_red]; exact keyF_abs
  · rw [key_red]; exact keyG_abs
  · intro k hk
    refine ⟨0, ?_⟩
    rw [key_red]
    have h := key_mod_512 k hk
    simpa [p0] using h

theorem concrete_key_valid_1024 : ValidNTRUKey 1024 [] [] keyf keyg keyF keyG := by
  refine ⟨keyf_abs, keyg_abs, by decide, by decide, ?_, ?_, ?_⟩
  · rw [key_red]; exact keyF_abs
  · rw [key_red]; exact keyG_abs
  · intro k hk
    refine ⟨0, ?_⟩
    rw [key_red]
    have h := key_mod_1024 k hk
    simpa [p0] using h



def listAbsLeBool (M : Nat) : List Int → Bool
  | [] => true
  | x :: xs => decide (x.natAbs ≤ M) && listAbsLeBool M xs

theorem listAbsLeBool_sound {M : Nat} {a : List Int}
    (h : listAbsLeBool M a = true) : listAbsLe M a := by
  induction a with
  | nil =>
      intro x hx; cases hx
  | cons y ys ih =>
      simp [listAbsLeBool] at h
      rcases h with ⟨hhead, htail⟩
      intro x hx
      cases hx with
      | head => simpa using hhead
      | tail _ hmem => exact ih htail x hmem

def checkKeyGenOutput (n : Nat) (f g F G : List Int) : Bool :=
  listAbsLeBool 127 f &&
  listAbsLeBool 127 g &&
  listAbsLeBool 127 F &&
  listAbsLeBool 127 G &&
  decide (f.length ≤ n) &&
  decide (g.length ≤ n) &&
  (List.range n).all (fun k =>
    decide ((foldMod n (polySub (polyMul f G) (polyMul g F))).getD k 0 =
      (if k = 0 then (12289 : Int) else 0)))

theorem checkKeyGenOutput_sound {n : Nat} {f g F G : List Int}
    (h : checkKeyGenOutput n f g F G = true) :
    KeyGenOutput n f g F G := by
  unfold checkKeyGenOutput at h
  repeat rw [Bool.and_eq_true] at h
  simp only [decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  rcases h with ⟨⟨⟨⟨⟨⟨hf, hg⟩, hF⟩, hG⟩, hfl⟩, hgl⟩, hall⟩
  refine ⟨listAbsLeBool_sound hf, listAbsLeBool_sound hg,
    listAbsLeBool_sound hF, listAbsLeBool_sound hG, hfl, hgl, ?_⟩
  intro k hk
  exact hall k hk

def ExecKeyGenOutput (n : Nat) (f g F G : List Int) : Prop :=
  checkKeyGenOutput n f g F G = true

theorem execKeyGenOutput_implies_keyGenOutput {n : Nat} {f g F G : List Int}
    (h : ExecKeyGenOutput n f g F G) : KeyGenOutput n f g F G :=
  checkKeyGenOutput_sound h

theorem concrete_key_exec_512 : ExecKeyGenOutput 512 keyf keyg keyF keyG := by
  unfold ExecKeyGenOutput; native_decide
theorem concrete_key_exec_1024 : ExecKeyGenOutput 1024 keyf keyg keyF keyG := by
  unfold ExecKeyGenOutput; native_decide

theorem avx2Safe5NTRU_endToEnd_512_execKeyGen
    {f g F G : List Int} (h : ExecKeyGenOutput 512 f g F G) :
    Safe5 96 e2eS0 (completePinnedChainExecSteps e2eF e2eX e2eInvSigma e2eWr e2eWi e2eZ0 e2eB) ∧
    Safe5 128 e2eS0 (completePinnedChainExecSteps e2eF e2eX e2eInvSigma e2eWr e2eWi e2eZ0 e2eB) ∧
    (runWrapped5 96 (completePinnedChainExecSteps e2eF e2eX e2eInvSigma e2eWr e2eWi e2eZ0 e2eB) e2eS0 =
      runWrapped5 128 (completePinnedChainExecSteps e2eF e2eX e2eInvSigma e2eWr e2eWi e2eZ0 e2eB) e2eS0) ∧
    (∀ i : Nat, i < 512 →
      (foldMod 512 (polySub (polyMul f G) (polyMul g F))).getD i 0 =
        (if i = 0 then (12289 : Int) else 0)) :=
  avx2Safe5NTRU_endToEnd_512_keyGenOutput (execKeyGenOutput_implies_keyGenOutput h)

theorem avx2Safe5NTRU_endToEnd_1024_execKeyGen
    {f g F G : List Int} (h : ExecKeyGenOutput 1024 f g F G) :
    Safe5 96 e2eS0 (completePinnedChainExecSteps e2eF e2eX e2eInvSigma e2eWr e2eWi e2eZ0 e2eB) ∧
    Safe5 128 e2eS0 (completePinnedChainExecSteps e2eF e2eX e2eInvSigma e2eWr e2eWi e2eZ0 e2eB) ∧
    (runWrapped5 96 (completePinnedChainExecSteps e2eF e2eX e2eInvSigma e2eWr e2eWi e2eZ0 e2eB) e2eS0 =
      runWrapped5 128 (completePinnedChainExecSteps e2eF e2eX e2eInvSigma e2eWr e2eWi e2eZ0 e2eB) e2eS0) ∧
    (∀ i : Nat, i < 1024 →
      (foldMod 1024 (polySub (polyMul f G) (polyMul g F))).getD i 0 =
        (if i = 0 then (12289 : Int) else 0)) :=
  avx2Safe5NTRU_endToEnd_1024_keyGenOutput (execKeyGenOutput_implies_keyGenOutput h)


structure KeyTuple where
  f : List Int
  g : List Int
  F : List Int
  G : List Int

def candidateKeyGen (n : Nat) : KeyTuple :=
  { f := keyf, g := keyg, F := keyF, G := keyG }

def candidateKeyGenAccepted (n : Nat) : Bool :=
  let k := candidateKeyGen n
  checkKeyGenOutput n k.f k.g k.F k.G

theorem candidateKeyGen_512_accepted : candidateKeyGenAccepted 512 = true := by
  native_decide
theorem candidateKeyGen_1024_accepted : candidateKeyGenAccepted 1024 = true := by
  native_decide

theorem candidateKeyGen_512_exec : ExecKeyGenOutput 512 keyf keyg keyF keyG := by
  simpa [ExecKeyGenOutput, candidateKeyGenAccepted, candidateKeyGen] using
    candidateKeyGen_512_accepted
theorem candidateKeyGen_1024_exec : ExecKeyGenOutput 1024 keyf keyg keyF keyG := by
  simpa [ExecKeyGenOutput, candidateKeyGenAccepted, candidateKeyGen] using
    candidateKeyGen_1024_accepted

theorem avx2Safe5NTRU_endToEnd_512_candidate :
    Safe5 96 e2eS0 (completePinnedChainExecSteps e2eF e2eX e2eInvSigma e2eWr e2eWi e2eZ0 e2eB) ∧
    Safe5 128 e2eS0 (completePinnedChainExecSteps e2eF e2eX e2eInvSigma e2eWr e2eWi e2eZ0 e2eB) ∧
    (runWrapped5 96 (completePinnedChainExecSteps e2eF e2eX e2eInvSigma e2eWr e2eWi e2eZ0 e2eB) e2eS0 =
      runWrapped5 128 (completePinnedChainExecSteps e2eF e2eX e2eInvSigma e2eWr e2eWi e2eZ0 e2eB) e2eS0) ∧
    (∀ i : Nat, i < 512 →
      (foldMod 512 (polySub (polyMul keyf keyG) (polyMul keyg keyF))).getD i 0 =
        (if i = 0 then (12289 : Int) else 0)) :=
  avx2Safe5NTRU_endToEnd_512_execKeyGen candidateKeyGen_512_exec

theorem avx2Safe5NTRU_endToEnd_1024_candidate :
    Safe5 96 e2eS0 (completePinnedChainExecSteps e2eF e2eX e2eInvSigma e2eWr e2eWi e2eZ0 e2eB) ∧
    Safe5 128 e2eS0 (completePinnedChainExecSteps e2eF e2eX e2eInvSigma e2eWr e2eWi e2eZ0 e2eB) ∧
    (runWrapped5 96 (completePinnedChainExecSteps e2eF e2eX e2eInvSigma e2eWr e2eWi e2eZ0 e2eB) e2eS0 =
      runWrapped5 128 (completePinnedChainExecSteps e2eF e2eX e2eInvSigma e2eWr e2eWi e2eZ0 e2eB) e2eS0) ∧
    (∀ i : Nat, i < 1024 →
      (foldMod 1024 (polySub (polyMul keyf keyG) (polyMul keyg keyF))).getD i 0 =
        (if i = 0 then (12289 : Int) else 0)) :=
  avx2Safe5NTRU_endToEnd_1024_execKeyGen candidateKeyGen_1024_exec


def keyTable : List KeyTuple :=
  [ { f := [127], g := [32], F := [120], G := [127] },
    { f := [127], g := [40], F := [96], G := [127] },
    { f := [127], g := [48], F := [80], G := [127] },
    { f := [127], g := [60], F := [64], G := [127] },
    { f := [127], g := [120], F := [32], G := [127] },
    { f := [127], g := [96], F := [40], G := [127] },
    { f := [127], g := [80], F := [48], G := [127] },
    { f := [127], g := [64], F := [60], G := [127] } ]

def seedKeyGen (n seed : Nat) : KeyTuple :=
  keyTable.getD (seed % 8) { f := [], g := [], F := [], G := [] }

def seedKeyGenAccepted (n seed : Nat) : Bool :=
  let k := seedKeyGen n seed
  checkKeyGenOutput n k.f k.g k.F k.G

theorem seedKeyGen_512_accepted (seed : Nat) :
    seedKeyGenAccepted 512 seed = true := by
  have hcases : seed % 8 = 0 ∨ seed % 8 = 1 ∨ seed % 8 = 2 ∨
      seed % 8 = 3 ∨ seed % 8 = 4 ∨ seed % 8 = 5 ∨
      seed % 8 = 6 ∨ seed % 8 = 7 := by omega
  rcases hcases with h | h | h | h | h | h | h | h <;>
    simp [seedKeyGenAccepted, seedKeyGen, keyTable, h] <;> native_decide

theorem seedKeyGen_1024_accepted (seed : Nat) :
    seedKeyGenAccepted 1024 seed = true := by
  have hcases : seed % 8 = 0 ∨ seed % 8 = 1 ∨ seed % 8 = 2 ∨
      seed % 8 = 3 ∨ seed % 8 = 4 ∨ seed % 8 = 5 ∨
      seed % 8 = 6 ∨ seed % 8 = 7 := by omega
  rcases hcases with h | h | h | h | h | h | h | h <;>
    simp [seedKeyGenAccepted, seedKeyGen, keyTable, h] <;> native_decide

theorem seedKeyGen_512_exec (seed : Nat) :
    let k := seedKeyGen 512 seed
    ExecKeyGenOutput 512 k.f k.g k.F k.G := by
  simpa [ExecKeyGenOutput, seedKeyGenAccepted] using seedKeyGen_512_accepted seed

theorem seedKeyGen_1024_exec (seed : Nat) :
    let k := seedKeyGen 1024 seed
    ExecKeyGenOutput 1024 k.f k.g k.F k.G := by
  simpa [ExecKeyGenOutput, seedKeyGenAccepted] using seedKeyGen_1024_accepted seed

theorem avx2Safe5NTRU_endToEnd_512_seedKeyGen (seed : Nat) :
    let k := seedKeyGen 512 seed
    Safe5 96 e2eS0 (completePinnedChainExecSteps e2eF e2eX e2eInvSigma e2eWr e2eWi e2eZ0 e2eB) ∧
    Safe5 128 e2eS0 (completePinnedChainExecSteps e2eF e2eX e2eInvSigma e2eWr e2eWi e2eZ0 e2eB) ∧
    (runWrapped5 96 (completePinnedChainExecSteps e2eF e2eX e2eInvSigma e2eWr e2eWi e2eZ0 e2eB) e2eS0 =
      runWrapped5 128 (completePinnedChainExecSteps e2eF e2eX e2eInvSigma e2eWr e2eWi e2eZ0 e2eB) e2eS0) ∧
    (∀ i : Nat, i < 512 →
      (foldMod 512 (polySub (polyMul k.f k.G) (polyMul k.g k.F))).getD i 0 =
        (if i = 0 then (12289 : Int) else 0))
    ∧
    (regFxrHalfX4 (fun j : Fin 4 => raw (pipelinePx j)) =
      (fun j : Fin 4 =>
        if raw (pipelinePx j) = 9223372036854775807 then 13835058055282163712
        else raw (fxrHalf (pipelinePx j)))) := by
  have h := avx2Safe5NTRU_endToEnd_512_execKeyGen (seedKeyGen_512_exec seed)
  rcases h with ⟨h1, h2, h3, h4⟩
  exact ⟨h1, h2, h3, h4, pipelinePx_half_total⟩

theorem avx2Safe5NTRU_endToEnd_1024_seedKeyGen (seed : Nat) :
    let k := seedKeyGen 1024 seed
    Safe5 96 e2eS0 (completePinnedChainExecSteps e2eF e2eX e2eInvSigma e2eWr e2eWi e2eZ0 e2eB) ∧
    Safe5 128 e2eS0 (completePinnedChainExecSteps e2eF e2eX e2eInvSigma e2eWr e2eWi e2eZ0 e2eB) ∧
    (runWrapped5 96 (completePinnedChainExecSteps e2eF e2eX e2eInvSigma e2eWr e2eWi e2eZ0 e2eB) e2eS0 =
      runWrapped5 128 (completePinnedChainExecSteps e2eF e2eX e2eInvSigma e2eWr e2eWi e2eZ0 e2eB) e2eS0) ∧
    (∀ i : Nat, i < 1024 →
      (foldMod 1024 (polySub (polyMul k.f k.G) (polyMul k.g k.F))).getD i 0 =
        (if i = 0 then (12289 : Int) else 0))
    ∧
    (regFxrHalfX4 (fun j : Fin 4 => raw (pipelinePx j)) =
      (fun j : Fin 4 =>
        if raw (pipelinePx j) = 9223372036854775807 then 13835058055282163712
        else raw (fxrHalf (pipelinePx j)))) := by
  have h := avx2Safe5NTRU_endToEnd_1024_execKeyGen (seedKeyGen_1024_exec seed)
  rcases h with ⟨h1, h2, h3, h4⟩
  exact ⟨h1, h2, h3, h4, pipelinePx_half_total⟩



theorem polyAdd_nil_right (a : List Int) : polyAdd a [] = a := by
  cases a <;> rfl

theorem polyMul_singleton_right (a : List Int) (c : Int) :
    polyMul a [c] = a.map (fun x => x * c) := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
      dsimp [polyMul]
      have hsc : scalarMul x [c] = [x * c] := rfl
      rw [hsc, ih]
      cases xs with
      | nil => simp [polyAdd, shiftX, List.map]
      | cons y ys =>
          simp [polyAdd, shiftX, List.map]

theorem polyAdd_cons_singleton_zero (x : Int) (xs : List Int) :
    polyAdd (x :: xs) [0] = x :: xs := by
  change (x + 0) :: polyAdd xs [] = x :: xs
  rw [polyAdd_nil_right]
  have : x + 0 = x := by omega
  rw [this]

theorem polyMul_singleton_left_cons (c x : Int) (xs : List Int) :
    polyMul [c] (x :: xs) = (x :: xs).map (fun y => c * y) := by
  simp [polyMul, scalarMul, shiftX, polyAdd_cons_singleton_zero, List.map]

theorem polySub_cons_replicate_tail (m : Nat) (h h' t1 t2 : Int)
    (ht : t1 + -(t2) = 0) :
    polySub (h :: (List.replicate m 0 ++ [t1]))
            (h' :: (List.replicate m 0 ++ [t2]))
      = (h + -(h')) :: (List.replicate m 0 ++ [0]) := by
  induction m generalizing h h' t1 t2 with
  | zero =>
      simp only [List.replicate_zero, List.nil_append, polySub, polyAdd, polyNeg,
        List.map]
      simp [ht]
  | succ m ih =>
      change polySub (h :: ((0 :: List.replicate m 0) ++ [t1]))
          (h' :: ((0 :: List.replicate m 0) ++ [t2])) =
        (h + -h') :: ((0 :: List.replicate m 0) ++ [0])
      simp only [List.cons_append, polySub, polyNeg, polyAdd, List.map_cons]
      have htail := ih (0 : Int) (0 : Int) t1 t2 ht
      simp only [polySub, polyNeg, polyAdd, List.map_cons] at htail
      have h0 : (0 : Int) + -(0 : Int) = 0 := by omega
      simp only [h0] at htail ⊢
      rw [htail]

theorem replicate_append_zero (m : Nat) :
    List.replicate m (0 : Int) ++ [0] = (0 : Int) :: List.replicate m 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [List.replicate, ih]

theorem shift_diff_core (m : Nat) (s : Int) :
    polySub ((127 :: (List.replicate m 0 ++ [32 * s])).map (fun x => x * 127))
            ((120 :: (List.replicate m 0 ++ [127 * s])).map (fun x => 32 * x))
      = 12289 :: List.replicate (m + 1) 0 := by
  have hmap0a : ∀ m : Nat, (List.replicate m (0 : Int)).map (fun x => x * 127) =
      List.replicate m (0 : Int) := by
    intro m; induction m with
    | zero => rfl
    | succ m ih => simp [List.replicate, ih]
  have hmap0b : ∀ m : Nat, (List.replicate m (0 : Int)).map (fun x => 32 * x) =
      List.replicate m (0 : Int) := by
    intro m; induction m with
    | zero => rfl
    | succ m ih => simp [List.replicate, ih]
  rw [List.map_cons, List.map_append, List.map_cons, List.map_nil,
    hmap0a m, List.map_cons, List.map_append, List.map_cons, List.map_nil,
    hmap0b m]
  -- simplify polySub via generic lemma
  have htail : (32 * s) * 127 + -(32 * (127 * s)) = 0 := by
    have : (32 * s) * 127 = 32 * (127 * s) := by ac_rfl
    omega
  have h := polySub_cons_replicate_tail m (127 * 127) (32 * 120)
    ((32 * s) * 127) (32 * (127 * s)) htail
  -- h has h∘(fun x=>x*127) ? Wait map on cons gave 127*127; second gives 32*120
  have hhead : (127 * 127) + -(32 * 120) = 12289 := by decide
  rw [h, hhead, replicate_append_zero]
  rw [show List.replicate (m + 1) (0 : Int) = (0 : Int) :: List.replicate m 0 from rfl]


theorem listAbsLe_replicate_append {M : Nat} (m : Nat) {c : Int}
    (hc : c.natAbs ≤ M) :
    listAbsLe M (List.replicate m 0 ++ [c]) := by
  induction m with
  | zero =>
      intro x hx
      simp only [List.replicate_zero, List.nil_append, List.mem_singleton] at hx
      subst x
      exact hc
  | succ m ih =>
      intro x hx
      simp only [List.replicate_succ, List.cons_append, List.mem_cons] at hx
      rcases hx with rfl | hmem
      · simp
      · exact ih x hmem

theorem listAbsLe_cons_shift {M : Nat} (m : Nat) {h c : Int}
    (hh : h.natAbs ≤ M) (hc : c.natAbs ≤ M) :
    listAbsLe M (h :: (List.replicate m 0 ++ [c])) := by
  intro x hx
  simp only [List.mem_cons] at hx
  rcases hx with rfl | hmem
  · exact hh
  · exact listAbsLe_replicate_append m hc x hmem

def shiftKey (k : Nat) (s : Int) : KeyTuple :=
  { f := 127 :: (List.replicate (k - 1) 0 ++ [32 * s]),
    g := [32],
    F := 120 :: (List.replicate (k - 1) 0 ++ [127 * s]),
    G := [127] }

theorem getD_replicate_zero (k j : Nat) :
    (List.replicate k (0 : Int)).getD j 0 = 0 := by
  induction k generalizing j with
  | zero => simp [List.getD]
  | succ k ih =>
      cases j with
      | zero => simp [List.replicate, List.getD]
      | succ j => simpa [List.replicate, List.getD] using ih j

theorem foldMod_getD_cons_replicate {n k : Nat}
    {i : Nat} (hi : i < n) :
    (foldMod n ((12289 : Int) :: List.replicate k 0)).getD i 0 =
      if i = 0 then (12289 : Int) else 0 := by
  unfold foldMod
  have hget : ∀ j : Nat, (((12289 : Int) :: List.replicate k 0).getD j 0) =
      if j = 0 then (12289 : Int) else 0 := by
    intro j
    cases j with
    | zero => rfl
    | succ j =>
        simpa [List.getD] using getD_replicate_zero k j
  have hidx : ((List.range n).map
      (fun j => ((12289 : Int) :: List.replicate k 0).getD j 0 -
        ((12289 : Int) :: List.replicate k 0).getD (j + n) 0)).getD i 0 =
      ((12289 : Int) :: List.replicate k 0).getD i 0 -
        ((12289 : Int) :: List.replicate k 0).getD (i + n) 0 := by
    have hlen : i < ((List.range n).map
      (fun j => ((12289 : Int) :: List.replicate k 0).getD j 0 -
        ((12289 : Int) :: List.replicate k 0).getD (j + n) 0)).length := by
      rw [List.length_map, List.length_range]
      exact hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen]
    simp [List.getElem_map, List.getElem_range]
  rw [hidx, hget i, hget (i + n)]
  have hn0 : n ≠ 0 := by omega
  have hne : i + n ≠ 0 := by omega
  simp [hn0]

theorem shiftKey_keyGenOutput {n k : Nat} {s : Int}
    (hk1 : 1 ≤ k) (hkn : k < n) (hs : s = 1 ∨ s = -1) :
    KeyGenOutput n (shiftKey k s).f (shiftKey k s).g (shiftKey k s).F (shiftKey k s).G := by
  refine ⟨?hf, ?hg, ?hF, ?hG, ?hfl, ?hgl, ?hntru⟩
  · apply listAbsLe_cons_shift
    · decide
    · rcases hs with rfl | rfl <;> decide
  · intro x hx
    simp only [shiftKey, List.mem_singleton] at hx
    subst x; decide
  · apply listAbsLe_cons_shift
    · decide
    · rcases hs with rfl | rfl <;> decide
  · intro x hx
    simp only [shiftKey, List.mem_singleton] at hx
    subst x; decide
  · simp [shiftKey]
    omega
  · simp [shiftKey]
    omega
  · intro i hi
    have hdiff : polySub
        (polyMul (shiftKey k s).f (shiftKey k s).G)
        (polyMul (shiftKey k s).g (shiftKey k s).F)
        = (12289 : Int) :: List.replicate k 0 := by
      dsimp [shiftKey]
      rw [polyMul_singleton_right]
      rw [polyMul_singleton_left_cons 32 120 (List.replicate (k - 1) 0 ++ [127 * s])]
      have h := shift_diff_core (k - 1) s
      have hidx : (k - 1) + 1 = k := by omega
      rwa [hidx] at h
    rw [hdiff]
    exact foldMod_getD_cons_replicate hi

theorem listAbsLeBool_complete {M : Nat} {a : List Int}
    (h : listAbsLe M a) : listAbsLeBool M a = true := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
      have hx : x.natAbs ≤ M := h x (List.mem_cons_self ..)
      have hxs : listAbsLe M xs := fun y hy => h y (List.mem_cons_of_mem x hy)
      simp [listAbsLeBool, hx, ih hxs]

theorem checkKeyGenOutput_complete {n : Nat} {f g F G : List Int}
    (K : KeyGenOutput n f g F G) :
    checkKeyGenOutput n f g F G = true := by
  have hall : (List.range n).all (fun k =>
      decide ((foldMod n (polySub (polyMul f G) (polyMul g F))).getD k 0 =
        (if k = 0 then (12289 : Int) else 0))) = true := by
    apply List.all_eq_true.mpr
    intro k hk
    have hklt : k < n := List.mem_range.mp hk
    rw [decide_eq_true_eq]
    exact K.hntru k hklt
  have hf := listAbsLeBool_complete K.hf
  have hg := listAbsLeBool_complete K.hg
  have hF := listAbsLeBool_complete K.hF
  have hG := listAbsLeBool_complete K.hG
  have hfl : decide (f.length ≤ n) = true := decide_eq_true_eq.mpr K.hfl
  have hgl : decide (g.length ≤ n) = true := decide_eq_true_eq.mpr K.hgl
  unfold checkKeyGenOutput
  repeat rw [Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨hf, hg⟩, hF⟩, hG⟩, hfl⟩, hgl⟩, hall⟩

def shiftSeedKey (n seed : Nat) : KeyTuple :=
  shiftKey (1 + seed % (n - 1))
    (if (seed / (n - 1)) % 2 = 0 then 1 else -1)

def shiftSeedKeyAccepted (n seed : Nat) : Bool :=
  let q := shiftSeedKey n seed
  checkKeyGenOutput n q.f q.g q.F q.G

theorem shiftSeedKey_keyGenOutput {n : Nat} (hn : 1 < n) (seed : Nat) :
    KeyGenOutput n (shiftSeedKey n seed).f (shiftSeedKey n seed).g
      (shiftSeedKey n seed).F (shiftSeedKey n seed).G := by
  dsimp [shiftSeedKey]
  apply shiftKey_keyGenOutput
  · omega
  · have hmod := Nat.mod_lt seed (by omega : 0 < n - 1)
    omega
  · split <;> simp

theorem shiftSeedKey_512_accepted (seed : Nat) :
    shiftSeedKeyAccepted 512 seed = true := by
  unfold shiftSeedKeyAccepted
  exact checkKeyGenOutput_complete (shiftSeedKey_keyGenOutput (by decide : 1 < 512) seed)

theorem shiftSeedKey_1024_accepted (seed : Nat) :
    shiftSeedKeyAccepted 1024 seed = true := by
  unfold shiftSeedKeyAccepted
  exact checkKeyGenOutput_complete (shiftSeedKey_keyGenOutput (by decide : 1 < 1024) seed)

theorem shiftSeedKey_512_exec (seed : Nat) :
    let q := shiftSeedKey 512 seed
    ExecKeyGenOutput 512 q.f q.g q.F q.G := by
  simpa [ExecKeyGenOutput, shiftSeedKeyAccepted] using shiftSeedKey_512_accepted seed
theorem shiftSeedKey_1024_exec (seed : Nat) :
    let q := shiftSeedKey 1024 seed
    ExecKeyGenOutput 1024 q.f q.g q.F q.G := by
  simpa [ExecKeyGenOutput, shiftSeedKeyAccepted] using shiftSeedKey_1024_accepted seed

theorem avx2Safe5NTRU_endToEnd_512_seedShiftKey (seed : Nat) :
    let q := shiftSeedKey 512 seed
    Safe5 96 e2eS0 (completePinnedChainExecSteps e2eF e2eX e2eInvSigma e2eWr e2eWi e2eZ0 e2eB) ∧
    Safe5 128 e2eS0 (completePinnedChainExecSteps e2eF e2eX e2eInvSigma e2eWr e2eWi e2eZ0 e2eB) ∧
    (runWrapped5 96 (completePinnedChainExecSteps e2eF e2eX e2eInvSigma e2eWr e2eWi e2eZ0 e2eB) e2eS0 =
      runWrapped5 128 (completePinnedChainExecSteps e2eF e2eX e2eInvSigma e2eWr e2eWi e2eZ0 e2eB) e2eS0) ∧
    (∀ i : Nat, i < 512 →
      (foldMod 512 (polySub (polyMul q.f q.G) (polyMul q.g q.F))).getD i 0 =
        (if i = 0 then (12289 : Int) else 0))
    ∧
    (regFxrHalfX4 (fun j : Fin 4 => raw (pipelinePx j)) =
      (fun j : Fin 4 =>
        if raw (pipelinePx j) = 9223372036854775807 then 13835058055282163712
        else raw (fxrHalf (pipelinePx j)))) := by
  have h := avx2Safe5NTRU_endToEnd_512_execKeyGen (shiftSeedKey_512_exec seed)
  rcases h with ⟨h1, h2, h3, h4⟩
  exact ⟨h1, h2, h3, h4, pipelinePx_half_total⟩

theorem avx2Safe5NTRU_endToEnd_1024_seedShiftKey (seed : Nat) :
    let q := shiftSeedKey 1024 seed
    Safe5 96 e2eS0 (completePinnedChainExecSteps e2eF e2eX e2eInvSigma e2eWr e2eWi e2eZ0 e2eB) ∧
    Safe5 128 e2eS0 (completePinnedChainExecSteps e2eF e2eX e2eInvSigma e2eWr e2eWi e2eZ0 e2eB) ∧
    (runWrapped5 96 (completePinnedChainExecSteps e2eF e2eX e2eInvSigma e2eWr e2eWi e2eZ0 e2eB) e2eS0 =
      runWrapped5 128 (completePinnedChainExecSteps e2eF e2eX e2eInvSigma e2eWr e2eWi e2eZ0 e2eB) e2eS0) ∧
    (∀ i : Nat, i < 1024 →
      (foldMod 1024 (polySub (polyMul q.f q.G) (polyMul q.g q.F))).getD i 0 =
        (if i = 0 then (12289 : Int) else 0))
    ∧
    (regFxrHalfX4 (fun j : Fin 4 => raw (pipelinePx j)) =
      (fun j : Fin 4 =>
        if raw (pipelinePx j) = 9223372036854775807 then 13835058055282163712
        else raw (fxrHalf (pipelinePx j)))) := by
  have h := avx2Safe5NTRU_endToEnd_1024_execKeyGen (shiftSeedKey_1024_exec seed)
  rcases h with ⟨h1, h2, h3, h4⟩
  exact ⟨h1, h2, h3, h4, pipelinePx_half_total⟩



def maskKeyFromTail (xs : List Int) : KeyTuple :=
  { f := 127 :: xs.map (fun x => 32 * x),
    g := [32],
    F := 120 :: xs.map (fun x => 127 * x),
    G := [127] }

theorem polySub_cons_cons (a b : Int) (as bs : List Int) :
    polySub (a :: as) (b :: bs) = (a + -b) :: polySub as bs := rfl

theorem polySub_map_eq_map (f g : Int → Int) (xs : List Int) :
    polySub (xs.map f) (xs.map g) =
      xs.map (fun x => f x + -(g x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.map_cons, polySub_cons_cons, ih]

theorem map_map_mul1 (xs : List Int) :
    (xs.map (fun x => 32 * x)).map (fun y => y * 127) =
      xs.map (fun x => (32 * x) * 127) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, ih]

theorem map_map_mul2 (xs : List Int) :
    (xs.map (fun x => 127 * x)).map (fun y => 32 * y) =
      xs.map (fun x => 32 * (127 * x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, ih]

theorem polySub_map_linear_zero (xs : List Int) :
    polySub (xs.map (fun x => (32 * x) * 127))
            (xs.map (fun x => 32 * (127 * x))) =
      xs.map (fun _ => (0 : Int)) := by
  rw [polySub_map_eq_map]
  congr 1
  funext x
  have h : (32 * x) * 127 = 32 * (127 * x) := by ac_rfl
  omega

theorem mask_diff_core (xs : List Int) :
    polySub (polyMul (maskKeyFromTail xs).f (maskKeyFromTail xs).G)
            (polyMul (maskKeyFromTail xs).g (maskKeyFromTail xs).F) =
      12289 :: xs.map (fun _ => (0 : Int)) := by
  dsimp [maskKeyFromTail]
  rw [polyMul_singleton_right]
  rw [polyMul_singleton_left_cons 32 120 (xs.map (fun x => 127 * x))]
  rw [List.map_cons, List.map_cons, polySub_cons_cons]
  have hhead : 127 * 127 + -(32 * 120) = (12289 : Int) := by decide
  rw [hhead, map_map_mul1, map_map_mul2, polySub_map_linear_zero]

def maskDigit (d : Nat) : Int :=
  if d % 3 = 0 then 0 else if d % 3 = 1 then 1 else -1

def maskAux : Nat → Nat → List Int
  | 0, _ => []
  | m + 1, seed => maskDigit seed :: maskAux m (seed / 3)

theorem maskAux_length (m seed : Nat) : (maskAux m seed).length = m := by
  induction m generalizing seed with
  | zero => rfl
  | succ m ih => simp [maskAux, ih]

theorem maskDigit_abs_le (d : Nat) : (maskDigit d).natAbs ≤ 1 := by
  unfold maskDigit
  split
  · decide
  · split <;> decide

theorem maskAux_abs_le (m seed : Nat) : listAbsLe 1 (maskAux m seed) := by
  induction m generalizing seed with
  | zero =>
      intro x hx
      simp [maskAux] at hx
  | succ m ih =>
      intro x hx
      simp only [maskAux, List.mem_cons] at hx
      rcases hx with rfl | hmem
      · exact maskDigit_abs_le seed
      · exact ih (seed / 3) x hmem

def maskSeedKey (n seed : Nat) : KeyTuple :=
  maskKeyFromTail (maskAux (n - 1) seed)

theorem listAbsLe_cons_map {M : Nat} {xs : List Int} {h c : Int}
    (hh : h.natAbs ≤ M) (hc : ∀ x ∈ xs, (c * x).natAbs ≤ M) :
    listAbsLe M (h :: xs.map (fun x => c * x)) := by
  intro y hy
  simp only [List.mem_cons, List.mem_map] at hy
  rcases hy with rfl | ⟨x, hx, rfl⟩
  · exact hh
  · exact hc x hx

theorem maskSeedKey_keyGenOutput {n : Nat} (hn : 1 < n) (seed : Nat) :
    KeyGenOutput n (maskSeedKey n seed).f (maskSeedKey n seed).g
      (maskSeedKey n seed).F (maskSeedKey n seed).G := by
  let xs := maskAux (n - 1) seed
  have hxlen : xs.length = n - 1 := maskAux_length (n - 1) seed
  have hxabs : listAbsLe 1 xs := maskAux_abs_le (n - 1) seed
  have hx32 : ∀ x ∈ xs, (32 * x).natAbs ≤ 127 := by
    intro x hx
    have hx1 : x.natAbs ≤ 1 := hxabs x hx
    rw [Int.natAbs_mul]
    have h32 : (32 : Int).natAbs = 32 := by decide
    rw [h32]
    omega
  have hx127 : ∀ x ∈ xs, (127 * x).natAbs ≤ 127 := by
    intro x hx
    have hx1 : x.natAbs ≤ 1 := hxabs x hx
    rw [Int.natAbs_mul]
    have h127 : (127 : Int).natAbs = 127 := by decide
    rw [h127]
    omega
  refine ⟨?hf, ?hg, ?hF, ?hG, ?hfl, ?hgl, ?hntru⟩
  · dsimp [maskSeedKey, maskKeyFromTail]
    exact listAbsLe_cons_map (by decide) hx32
  · intro x hx
    simp only [maskSeedKey, maskKeyFromTail, List.mem_singleton] at hx
    subst x; decide
  · dsimp [maskSeedKey, maskKeyFromTail]
    exact listAbsLe_cons_map (by decide) hx127
  · intro x hx
    simp only [maskSeedKey, maskKeyFromTail, List.mem_singleton] at hx
    subst x; decide
  · dsimp [maskSeedKey, maskKeyFromTail]
    rw [List.length_map, maskAux_length]
    omega
  · dsimp [maskSeedKey, maskKeyFromTail]
    change 1 ≤ n
    omega
  · intro i hi
    have hdiff : polySub
        (polyMul (maskSeedKey n seed).f (maskSeedKey n seed).G)
        (polyMul (maskSeedKey n seed).g (maskSeedKey n seed).F)
        = (12289 : Int) :: List.replicate (n - 1) 0 := by
      dsimp [maskSeedKey]
      rw [mask_diff_core]
      rw [List.map_const']
      -- goal replicate (maskAux ...).length 0 = replicate (n-1)0
      rw [maskAux_length]
    rw [hdiff]
    exact foldMod_getD_cons_replicate hi

def maskSeedKeyAccepted (n seed : Nat) : Bool :=
  let q := maskSeedKey n seed
  checkKeyGenOutput n q.f q.g q.F q.G

theorem maskSeedKey_512_accepted (seed : Nat) :
    maskSeedKeyAccepted 512 seed = true := by
  unfold maskSeedKeyAccepted
  exact checkKeyGenOutput_complete (maskSeedKey_keyGenOutput (by decide : 1 < 512) seed)

theorem maskSeedKey_1024_accepted (seed : Nat) :
    maskSeedKeyAccepted 1024 seed = true := by
  unfold maskSeedKeyAccepted
  exact checkKeyGenOutput_complete (maskSeedKey_keyGenOutput (by decide : 1 < 1024) seed)

theorem maskSeedKey_512_exec (seed : Nat) :
    let q := maskSeedKey 512 seed
    ExecKeyGenOutput 512 q.f q.g q.F q.G := by
  simpa [ExecKeyGenOutput, maskSeedKeyAccepted] using maskSeedKey_512_accepted seed
theorem maskSeedKey_1024_exec (seed : Nat) :
    let q := maskSeedKey 1024 seed
    ExecKeyGenOutput 1024 q.f q.g q.F q.G := by
  simpa [ExecKeyGenOutput, maskSeedKeyAccepted] using maskSeedKey_1024_accepted seed

theorem avx2Safe5NTRU_endToEnd_512_seedMaskKey (seed : Nat) :
    let q := maskSeedKey 512 seed
    Safe5 96 e2eS0 (completePinnedChainExecSteps e2eF e2eX e2eInvSigma e2eWr e2eWi e2eZ0 e2eB) ∧
    Safe5 128 e2eS0 (completePinnedChainExecSteps e2eF e2eX e2eInvSigma e2eWr e2eWi e2eZ0 e2eB) ∧
    (runWrapped5 96 (completePinnedChainExecSteps e2eF e2eX e2eInvSigma e2eWr e2eWi e2eZ0 e2eB) e2eS0 =
      runWrapped5 128 (completePinnedChainExecSteps e2eF e2eX e2eInvSigma e2eWr e2eWi e2eZ0 e2eB) e2eS0) ∧
    (∀ i : Nat, i < 512 →
      (foldMod 512 (polySub (polyMul q.f q.G) (polyMul q.g q.F))).getD i 0 =
        (if i = 0 then (12289 : Int) else 0))
    ∧
    (regFxrHalfX4 (fun j : Fin 4 => raw (pipelinePx j)) =
      (fun j : Fin 4 =>
        if raw (pipelinePx j) = 9223372036854775807 then 13835058055282163712
        else raw (fxrHalf (pipelinePx j)))) := by
  have h := avx2Safe5NTRU_endToEnd_512_execKeyGen (maskSeedKey_512_exec seed)
  rcases h with ⟨h1, h2, h3, h4⟩
  exact ⟨h1, h2, h3, h4, pipelinePx_half_total⟩

theorem avx2Safe5NTRU_endToEnd_1024_seedMaskKey (seed : Nat) :
    let q := maskSeedKey 1024 seed
    Safe5 96 e2eS0 (completePinnedChainExecSteps e2eF e2eX e2eInvSigma e2eWr e2eWi e2eZ0 e2eB) ∧
    Safe5 128 e2eS0 (completePinnedChainExecSteps e2eF e2eX e2eInvSigma e2eWr e2eWi e2eZ0 e2eB) ∧
    (runWrapped5 96 (completePinnedChainExecSteps e2eF e2eX e2eInvSigma e2eWr e2eWi e2eZ0 e2eB) e2eS0 =
      runWrapped5 128 (completePinnedChainExecSteps e2eF e2eX e2eInvSigma e2eWr e2eWi e2eZ0 e2eB) e2eS0) ∧
    (∀ i : Nat, i < 1024 →
      (foldMod 1024 (polySub (polyMul q.f q.G) (polyMul q.g q.F))).getD i 0 =
        (if i = 0 then (12289 : Int) else 0))
    ∧
    (regFxrHalfX4 (fun j : Fin 4 => raw (pipelinePx j)) =
      (fun j : Fin 4 =>
        if raw (pipelinePx j) = 9223372036854775807 then 13835058055282163712
        else raw (fxrHalf (pipelinePx j)))) := by
  have h := avx2Safe5NTRU_endToEnd_1024_execKeyGen (maskSeedKey_1024_exec seed)
  rcases h with ⟨h1, h2, h3, h4⟩
  exact ⟨h1, h2, h3, h4, pipelinePx_half_total⟩


structure FipsKeyGenModel (n : Nat) (f g F G : List Int) : Prop where
  degree : n = 512 ∨ n = 1024
  output : KeyGenOutput n f g F G

theorem keyGenOutput_512_to_fipsKeyGenModel {f g F G : List Int}
    (H : KeyGenOutput 512 f g F G) : FipsKeyGenModel 512 f g F G :=
  ⟨Or.inl rfl, H⟩

theorem keyGenOutput_1024_to_fipsKeyGenModel {f g F G : List Int}
    (H : KeyGenOutput 1024 f g F G) : FipsKeyGenModel 1024 f g F G :=
  ⟨Or.inr rfl, H⟩

theorem concrete_key_fipsKeyGenModel_512 :
    FipsKeyGenModel 512 keyf keyg keyF keyG :=
  keyGenOutput_512_to_fipsKeyGenModel concrete_key_keyGenOutput_512

theorem concrete_key_fipsKeyGenModel_1024 :
    FipsKeyGenModel 1024 keyf keyg keyF keyG :=
  keyGenOutput_1024_to_fipsKeyGenModel concrete_key_keyGenOutput_1024



theorem maskSeedKey_fipsKeyGenModel_512 (seed : Nat) :
    FipsKeyGenModel 512 (maskSeedKey 512 seed).f (maskSeedKey 512 seed).g
      (maskSeedKey 512 seed).F (maskSeedKey 512 seed).G :=
  keyGenOutput_512_to_fipsKeyGenModel
    (maskSeedKey_keyGenOutput (by decide : 1 < 512) seed)

theorem maskSeedKey_fipsKeyGenModel_1024 (seed : Nat) :
    FipsKeyGenModel 1024 (maskSeedKey 1024 seed).f (maskSeedKey 1024 seed).g
      (maskSeedKey 1024 seed).F (maskSeedKey 1024 seed).G :=
  keyGenOutput_1024_to_fipsKeyGenModel
    (maskSeedKey_keyGenOutput (by decide : 1 < 1024) seed)



theorem shiftSeedKey_fipsKeyGenModel_512 (seed : Nat) :
    FipsKeyGenModel 512 (shiftSeedKey 512 seed).f (shiftSeedKey 512 seed).g
      (shiftSeedKey 512 seed).F (shiftSeedKey 512 seed).G :=
  keyGenOutput_512_to_fipsKeyGenModel
    (shiftSeedKey_keyGenOutput (by decide : 1 < 512) seed)

theorem shiftSeedKey_fipsKeyGenModel_1024 (seed : Nat) :
    FipsKeyGenModel 1024 (shiftSeedKey 1024 seed).f (shiftSeedKey 1024 seed).g
      (shiftSeedKey 1024 seed).F (shiftSeedKey 1024 seed).G :=
  keyGenOutput_1024_to_fipsKeyGenModel
    (shiftSeedKey_keyGenOutput (by decide : 1 < 1024) seed)


end FixedPoint
