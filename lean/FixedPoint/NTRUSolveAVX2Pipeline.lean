/-
  FixedPoint/NTRUSolveAVX2Pipeline.lean

  Top-level composition of the register-level AVX2 word-model equalities
  (add/sub/permutations, multiply, square, half, complex multiply, division)
  and the bound-based division-rounding bridge.  Each component is proved in
  its own module; this theorem bundles them under the corresponding lane and
  product bounds.
-/

import FixedPoint.NTRUSolveAVX2Half
import FixedPoint.NTRUSolveFxrMulBounds

namespace FixedPoint

theorem avx2RegisterPipeline_correct
    (x y : Vec4) (are aim bre bim : Vec4)
    (m : Nat) (aRe aIm b : Fin (4 * m) → Fxr) (i : Fin (4 * m))
    (hbd_x : ∀ j : Fin 4, raw (x j) ≠ 9223372036854775807)
    (hmul : ∀ j : Fin 4,
      (signedRaw (x j)).natAbs * (signedRaw (y j)).natAbs < 2 ^ 95)
    (hsqr : ∀ j : Fin 4,
      (signedRaw (x j)).natAbs * (signedRaw (x j)).natAbs < 2 ^ 95)
    (hdiv : ∀ j : Fin 4,
      (signedRaw (x j)).natAbs * 2 ^ 32 <
        2 ^ 62 * (signedRaw (y j)).natAbs)
    (hround_re : (signedRaw (aRe i)).natAbs * 2 ^ 32 <
      2 ^ 62 * (signedRaw (b i)).natAbs)
    (hround_im : (signedRaw (aIm i)).natAbs * 2 ^ 32 <
      2 ^ 62 * (signedRaw (b i)).natAbs) :
    ((fun j : Fin 4 => raw (avx2FxrMulX4 x y j)) =
        regFxrMulX4 (fun j => raw (x j)) (fun j => raw (y j))) ∧
    ((fun j : Fin 4 => raw (avx2FxrSqrX4 x j)) =
        regFxrSqrX4 (fun j => raw (x j))) ∧
    ((fun j : Fin 4 => raw (avx2FxrHalfX4 x j)) =
        regFxrHalfX4 (fun j => raw (x j))) ∧
    ((fun j : Fin 4 => raw ((avx2FxcMulX4 are aim bre bim).1 j)) =
        (fxcMulX4Reg (fun j => raw (are j)) (fun j => raw (aim j))
          (fun j => raw (bre j)) (fun j => raw (bim j))).1) ∧
    ((fun j : Fin 4 => raw ((avx2FxcMulX4 are aim bre bim).2 j)) =
        (fxcMulX4Reg (fun j => raw (are j)) (fun j => raw (aim j))
          (fun j => raw (bre j)) (fun j => raw (bim j))).2) ∧
    (∀ j : Fin 4, signedRaw (avx2FxrDivX4 x y j) =
        innerFxrDivModel (signedRaw (x j)) (signedRaw (y j))) ∧
    (fxrRoundLimbs ((avx2VectDivSelfadjFFT aRe aIm b).1 i) =
      innerFxrRoundDivArray (fun k => signedRaw (aRe k))
        (fun k => signedRaw (b k)) i) ∧
    (fxrRoundLimbs ((avx2VectDivSelfadjFFT aRe aIm b).2 i) =
      innerFxrRoundDivArray (fun k => signedRaw (aIm k))
        (fun k => signedRaw (b k)) i) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact raw_avx2FxrMulX4 x y
  · exact raw_avx2FxrSqrX4 x
  · exact raw_avx2FxrHalfX4 x hbd_x
  · funext j
    exact raw_avx2FxcMulX4_re are aim bre bim j
  · funext j
    exact raw_avx2FxcMulX4_im are aim bre bim j
  · intro j
    exact avx2FxrDivX4_signedRaw_of_mul_bound x y hdiv j
  · exact avx2VectDivSelfadjFFT_roundReal_eq_innerRoundDiv_of_bound
      aRe aIm b i hround_re
  · exact avx2VectDivSelfadjFFT_roundImag_eq_innerRoundDiv_of_bound
      aRe aIm b i hround_im

end FixedPoint
