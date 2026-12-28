/-
  FixedPoint/NTRUSolveFxrMulBounds.lean

  Discharges the fit/no-overflow hypotheses of the limb multiply model:
  if the bit-length product of the signed magnitudes is below `2^95`,
  then `fxrMulModel` lies in the signed 63-bit range, hence
  `fxrMulLimbs` equals `fxrMulModel` (and similarly lane-wise on four-lane
  vectors).  This removes explicit per-call `hlo`/`hhi` hypotheses.
-/

import FixedPoint.NTRUSolveAVX2FFT
import FixedPoint.NTRUSolveFxrBounds

namespace FixedPoint

theorem fxrMulModel_bounds_of_natAbs_mul_lt {x y : Fxr}
    (h : (signedRaw x).natAbs * (signedRaw y).natAbs < 2 ^ 95) :
    -(2 ^ 63 : Int) ≤ fxrMulModel x y ∧ fxrMulModel x y < (2 ^ 63 : Int) := by
  unfold fxrMulModel
  let a := signedRaw x * signedRaw y
  let b : Int := (2 ^ 32 : Nat)
  change -(2 ^ 63 : Int) ≤ a.fdiv b ∧ a.fdiv b < (2 ^ 63 : Int)
  have hbpos : 0 < b := by dsimp [b]; decide
  have hna : a.natAbs < 2 ^ 95 := by
    dsimp [a]
    rw [Int.natAbs_mul]
    exact h
  have ha_abs : -(2 ^ 95 : Int) < a ∧ a < 2 ^ 95 := by
    have hle : (a.natAbs : Int) < (2 ^ 95 : Int) := by exact_mod_cast hna
    constructor
    · by_cases hz : 0 ≤ a
      · omega
      · have := Int.ofNat_natAbs_of_nonpos (by omega : a ≤ 0)
        omega
    · by_cases hz : 0 ≤ a
      · have := Int.natAbs_of_nonneg hz
        omega
      · omega
  have hdec := Int.fdiv_mul_add_fmod a b
  have hf0 : 0 ≤ a.fmod b := Int.fmod_nonneg_of_pos a hbpos
  have hfl : a.fmod b < b := Int.fmod_lt_of_pos a hbpos
  have h2 : (2 ^ 63 : Int) * b = (2 ^ 95 : Int) := by decide
  constructor
  · by_cases hok : -(2 ^ 63 : Int) ≤ a.fdiv b
    · exact hok
    exfalso
    have hle : a.fdiv b ≤ -(2 ^ 63 : Int) - 1 := by omega
    have hmul : (a.fdiv b) * b ≤ (-(2 ^ 63 : Int) - 1) * b :=
      Int.mul_le_mul_of_nonneg_right hle (by omega)
    have hcalc : (-(2 ^ 63 : Int) - 1) * b = -(2 ^ 95 : Int) - b := by
      rw [Int.sub_mul, Int.neg_mul, h2]; omega
    have : a < -(2 ^ 95 : Int) := by
      have : (a.fdiv b) * b + a.fmod b ≤ (-(2 ^ 63 : Int) - 1) * b + a.fmod b := by omega
      have hf : a.fmod b < b := hfl
      rw [← hdec]
      omega
    omega
  · by_cases hok : a.fdiv b < 2 ^ 63
    · exact hok
    exfalso
    have hge' : 2 ^ 63 ≤ a.fdiv b := by omega
    have hmul : (2 ^ 63 : Int) * b ≤ (a.fdiv b) * b :=
      Int.mul_le_mul_of_nonneg_right hge' (by omega)
    have : (2 ^ 95 : Int) ≤ (a.fdiv b) * b := by rw [h2] at hmul; exact hmul
    omega

theorem signedRaw_fxrMulLimbs_of_mul_bound {x y : Fxr}
    (h : (signedRaw x).natAbs * (signedRaw y).natAbs < 2 ^ 95) :
    signedRaw (fxrMulLimbs x y) = fxrMulModel x y := by
  have hb := fxrMulModel_bounds_of_natAbs_mul_lt h
  exact signedRaw_fxrMulLimbs x y hb.1 hb.2

theorem avx2FxrMulX4_signedRaw_of_mul_bound (x y : Vec4)
    (h : ∀ i : Fin 4,
      (signedRaw (x i)).natAbs * (signedRaw (y i)).natAbs < 2 ^ 95)
    (i : Fin 4) :
    signedRaw (avx2FxrMulX4 x y i) = fxrMulModel (x i) (y i) := by
  have hb := fxrMulModel_bounds_of_natAbs_mul_lt (h i)
  exact signedRaw_fxrMulLimbs (x i) (y i) hb.1 hb.2

theorem avx2FxrSqrX4_signedRaw_of_mul_bound (x : Vec4)
    (h : ∀ i : Fin 4,
      (signedRaw (x i)).natAbs * (signedRaw (x i)).natAbs < 2 ^ 95)
    (i : Fin 4) :
    signedRaw (avx2FxrSqrX4 x i) = fxrMulModel (x i) (x i) := by
  have hb := fxrMulModel_bounds_of_natAbs_mul_lt (h i)
  exact signedRaw_fxrSqrLimbs (x i) hb.1 hb.2

end FixedPoint

namespace FixedPoint

theorem avx2FxrDivX4_signedRaw_of_mul_bound (x y : Vec4)
    (h : ∀ i : Fin 4,
      (signedRaw (x i)).natAbs * 2 ^ 32 <
        2 ^ 62 * (signedRaw (y i)).natAbs)
    (i : Fin 4) :
    signedRaw (avx2FxrDivX4 x y i) =
      innerFxrDivModel (signedRaw (x i)) (signedRaw (y i)) := by
  apply avx2FxrDivX4_signedRaw x y ?_ ?_ i
  · intro j
    have hlo := (int_bounds_of_natAbs_le
      (innerFxrDivModel_natAbs_le_of_mul_bound
        (signedRaw (x j)) (signedRaw (y j)) (h j))).1
    have h622 : ((2 ^ 62 : Nat) : Int) = 4611686018427387904 := by decide
    have h632 : (2 ^ 63 : Int) = 9223372036854775808 := by decide
    omega
  · intro j
    have hb := int_bounds_of_natAbs_le
      (innerFxrDivModel_natAbs_le_of_mul_bound
        (signedRaw (x j)) (signedRaw (y j)) (h j))
    have h622 : ((2 ^ 62 : Nat) : Int) = 4611686018427387904 := by decide
    have h632 : (2 ^ 63 : Int) = 9223372036854775808 := by decide
    omega

theorem avx2VectDivSelfadjFFT_roundReal_eq_innerRoundDiv_of_bound {m : Nat}
    (aRe aIm b : Fin (4 * m) → Fxr) (i : Fin (4 * m))
    (hbound : (signedRaw (aRe i)).natAbs * 2 ^ 32 <
      2 ^ 62 * (signedRaw (b i)).natAbs) :
    fxrRoundLimbs ((avx2VectDivSelfadjFFT aRe aIm b).1 i) =
      innerFxrRoundDivArray (fun k => signedRaw (aRe k))
        (fun k => signedRaw (b k)) i := by
  have h1 := (avx2VectDivSelfadjFFT_eq_scalar aRe aIm b i).1
  rw [h1]
  exact fxcRoundReal_div_eq_innerRoundDiv_of_bound (pairedToFxc aRe aIm) b i hbound

theorem avx2VectDivSelfadjFFT_roundImag_eq_innerRoundDiv_of_bound {m : Nat}
    (aRe aIm b : Fin (4 * m) → Fxr) (i : Fin (4 * m))
    (hbound : (signedRaw (aIm i)).natAbs * 2 ^ 32 <
      2 ^ 62 * (signedRaw (b i)).natAbs) :
    fxrRoundLimbs ((avx2VectDivSelfadjFFT aRe aIm b).2 i) =
      innerFxrRoundDivArray (fun k => signedRaw (aIm k))
        (fun k => signedRaw (b k)) i := by
  have h1 := (avx2VectDivSelfadjFFT_eq_scalar aRe aIm b i).2
  rw [h1]
  exact fxcRoundImag_div_eq_innerRoundDiv_of_bound (pairedToFxc aRe aIm) b i hbound

end FixedPoint

namespace FixedPoint

theorem div_bound_of_den_ge {x y : Fxr}
    (hy : 2 ^ 33 < (signedRaw y).natAbs) :
    (signedRaw x).natAbs * 2 ^ 32 <
      2 ^ 62 * (signedRaw y).natAbs := by
  have hx := signedRaw_natAbs_le_two63 x
  have hy' : 2 ^ 33 + 1 ≤ (signedRaw y).natAbs := by omega
  calc
    (signedRaw x).natAbs * 2 ^ 32 ≤ 2 ^ 63 * 2 ^ 32 :=
      Nat.mul_le_mul_right (2 ^ 32) hx
    _ < 2 ^ 62 * (2 ^ 33 + 1) := by decide
    _ ≤ 2 ^ 62 * (signedRaw y).natAbs :=
      Nat.mul_le_mul_left (2 ^ 62) hy'

theorem avx2FxrDivX4_signedRaw_of_den_ge (x y : Vec4)
    (hy : ∀ i : Fin 4, 2 ^ 33 < (signedRaw (y i)).natAbs)
    (i : Fin 4) :
    signedRaw (avx2FxrDivX4 x y i) =
      innerFxrDivModel (signedRaw (x i)) (signedRaw (y i)) :=
  avx2FxrDivX4_signedRaw_of_mul_bound x y
    (fun j => div_bound_of_den_ge (x := x j) (y := y j) (hy j)) i

theorem avx2VectDivSelfadjFFT_roundReal_eq_innerRoundDiv_of_den_ge {m : Nat}
    (aRe aIm b : Fin (4 * m) → Fxr) (i : Fin (4 * m))
    (hy : 2 ^ 33 < (signedRaw (b i)).natAbs) :
    fxrRoundLimbs ((avx2VectDivSelfadjFFT aRe aIm b).1 i) =
      innerFxrRoundDivArray (fun k => signedRaw (aRe k))
        (fun k => signedRaw (b k)) i :=
  avx2VectDivSelfadjFFT_roundReal_eq_innerRoundDiv_of_bound aRe aIm b i
    (div_bound_of_den_ge (x := aRe i) (y := b i) hy)

theorem avx2VectDivSelfadjFFT_roundImag_eq_innerRoundDiv_of_den_ge {m : Nat}
    (aRe aIm b : Fin (4 * m) → Fxr) (i : Fin (4 * m))
    (hy : 2 ^ 33 < (signedRaw (b i)).natAbs) :
    fxrRoundLimbs ((avx2VectDivSelfadjFFT aRe aIm b).2 i) =
      innerFxrRoundDivArray (fun k => signedRaw (aIm k))
        (fun k => signedRaw (b k)) i :=
  avx2VectDivSelfadjFFT_roundImag_eq_innerRoundDiv_of_bound aRe aIm b i
    (div_bound_of_den_ge (x := aIm i) (y := b i) hy)

end FixedPoint
