/-
  FixedPoint/NTRUSolveFxrWrap.lean

  Unconditional two's-complement wrapping facts for the signed raw model,
  plus reduced-hypothesis versions of the FFT frequency-division rounding
  bridge.
-/

import FixedPoint.NTRUSolveFFTLimbs

namespace FixedPoint

-- Signed interpretation of the low 64 bits of an integer.
def wrapSigned64 (z : Int) : Int :=
  let r := Int.toNat (z % (B64 : Int))
  if r < 9223372036854775808 then (r : Int)
  else (r : Int) - (B64 : Int)

theorem wrapSigned64_bounds (z : Int) :
    -(2 ^ 63 : Int) ≤ wrapSigned64 z ∧ wrapSigned64 z < (2 ^ 63 : Int) := by
  have h63 : (2 ^ 63 : Int) = 9223372036854775808 := by decide
  have h64 : (B64 : Int) = 18446744073709551616 := by decide
  have hlt := zMod_lt z
  have hnonneg := Int.emod_nonneg z (by decide : (B64 : Int) ≠ 0)
  have hto : (Int.toNat (z % (B64 : Int)) : Int) = z % (B64 : Int) :=
    Int.toNat_of_nonneg hnonneg
  have hltInt : (Int.toNat (z % (B64 : Int)) : Int) < (B64 : Int) := by
    rw [hto]
    exact Int.emod_lt_of_pos z (by decide : (0 : Int) < (B64 : Int))
  unfold wrapSigned64
  dsimp only
  by_cases h : Int.toNat (z % (B64 : Int)) < 9223372036854775808
  · rw [if_pos h, h63]
    have hcast : (Int.toNat (z % (B64 : Int)) : Int) < 9223372036854775808 :=
      Int.ofNat_lt.mpr h
    have hnn : 0 ≤ (Int.toNat (z % (B64 : Int)) : Int) := Int.ofNat_nonneg _
    omega
  · rw [if_neg h]
    have hge : (9223372036854775808 : Int) ≤ z % (B64 : Int) := by
      have h1 : (9223372036854775808 : Int) ≤
          (Int.toNat (z % (B64 : Int)) : Int) :=
        Int.ofNat_le.mpr (Nat.le_of_not_lt h)
      rwa [hto] at h1
    have hltB : z % (B64 : Int) < (B64 : Int) :=
      Int.emod_lt_of_pos z (by decide : (0 : Int) < (B64 : Int))
    rw [hto]
    rw [h64] at hge hltB
    rw [h63, h64]
    omega

theorem wrapSigned64_eq_self_of_bounds {z : Int}
    (hzlo : -(2 ^ 63 : Int) ≤ z) (hzhi : z < (2 ^ 63 : Int)) :
    wrapSigned64 z = z := by
  have h63 : (2 ^ 63 : Int) = 9223372036854775808 := by decide
  have h64 : (B64 : Int) = 18446744073709551616 := by decide
  rw [h63] at hzlo hzhi
  unfold wrapSigned64
  dsimp only
  by_cases hz : 0 ≤ z
  · have hmod : z % (B64 : Int) = z := by
      apply Int.emod_eq_of_lt hz
      rw [h64]; omega
    have hto : (Int.toNat (z % (B64 : Int)) : Int) = z := by
      rw [hmod]
      exact Int.toNat_of_nonneg hz
    have hcast : (Int.toNat (z % (B64 : Int)) : Int) < 9223372036854775808 := by
      rw [hto]; exact hzhi
    have hlt : Int.toNat (z % (B64 : Int)) < 9223372036854775808 :=
      Int.ofNat_lt.mp hcast
    rw [if_pos hlt, hto]
  · have hneg : z < 0 := by omega
    have hz2 : 0 ≤ z + (B64 : Int) := by rw [h64]; omega
    have hlt2 : z + (B64 : Int) < (B64 : Int) := by rw [h64]; omega
    have hsum_eq : (z + (B64 : Int)) % (B64 : Int) = z + (B64 : Int) :=
      Int.emod_eq_of_lt hz2 hlt2
    have hmod : z % (B64 : Int) = z + (B64 : Int) := by
      have h := Int.add_emod z (B64 : Int) (B64 : Int)
      rw [hsum_eq] at h
      have he : (B64 : Int) % (B64 : Int) = 0 := Int.emod_self
      rw [he, Int.add_zero] at h
      have hrem_nonneg := Int.emod_nonneg z (by decide : (B64 : Int) ≠ 0)
      have hrem_lt := Int.emod_lt_of_pos z (by decide : (0 : Int) < (B64 : Int))
      have hidem : (z % (B64 : Int)) % (B64 : Int) = z % (B64 : Int) :=
        Int.emod_eq_of_lt hrem_nonneg hrem_lt
      rw [hidem] at h
      exact h.symm
    have hto : (Int.toNat (z % (B64 : Int)) : Int) = z + (B64 : Int) := by
      rw [hmod]
      exact Int.toNat_of_nonneg hz2
    have hnot : ¬ Int.toNat (z % (B64 : Int)) < 9223372036854775808 := by
      intro h
      have h1 : (Int.toNat (z % (B64 : Int)) : Int) < 9223372036854775808 :=
        Int.ofNat_lt.mpr h
      rw [hto, h64] at h1
      omega
    rw [if_neg hnot, hto]
    omega

theorem signedRaw_fxrOfSigned_wrap (z : Int) :
    signedRaw (fxrOfSigned z) = wrapSigned64 z := by
  unfold fxrOfSigned wrapSigned64 signedRaw
  dsimp only
  rw [raw_fxrOfNat, Nat.mod_eq_of_lt (zMod_lt z)]

theorem signedRaw_fxrMulLimbs_wrap (x y : Fxr) :
    signedRaw (fxrMulLimbs x y) = wrapSigned64 (fxrMulModel x y) := by
  change signedRaw (fxrOfSigned (fxrMulTerms x y)) =
    wrapSigned64 (fxrMulModel x y)
  rw [signedRaw_fxrOfSigned_wrap, fxrMulModel_eq_terms]

theorem signedRaw_fxrDivFxr_wrap (x y : Fxr) :
    signedRaw (fxrDivFxr x y) =
      wrapSigned64 (innerFxrDivModel (signedRaw x) (signedRaw y)) := by
  unfold fxrDivFxr
  exact signedRaw_fxrOfSigned_wrap _

-- Reduced-hypothesis FFT division/rounding bridge: only the two range
-- bounds of the quotient model are needed (the first also gives the
-- signed raw encoding range).
theorem fxcRoundReal_div_eq_innerRoundDiv' {hn : Nat}
    (a : Fin hn → Fxc) (b : Fin hn → Fxr) (i : Fin hn)
    (hzlo : -(2 ^ 63 : Int) ≤
      innerFxrDivModel (signedRaw (a i).re) (signedRaw (b i)))
    (hzhi : innerFxrDivModel (signedRaw (a i).re) (signedRaw (b i)) +
      2147483648 < (2 ^ 63 : Int)) :
    fxcRoundReal (vectDivSelfadj a b) i =
      innerFxrRoundDivArray (fxcReInts a) (fun k => signedRaw (b k)) i := by
  have hhi : innerFxrDivModel (signedRaw (a i).re) (signedRaw (b i)) <
      (2 ^ 63 : Int) := by omega
  have hrlo : -(2 ^ 63 : Int) ≤
      innerFxrDivModel (signedRaw (a i).re) (signedRaw (b i)) + 2147483648 := by
    omega
  exact fxcRoundReal_div_eq_innerRoundDiv a b i hzlo hhi hrlo hzhi

theorem fxcRoundImag_div_eq_innerRoundDiv' {hn : Nat}
    (a : Fin hn → Fxc) (b : Fin hn → Fxr) (i : Fin hn)
    (hzlo : -(2 ^ 63 : Int) ≤
      innerFxrDivModel (signedRaw (a i).im) (signedRaw (b i)))
    (hzhi : innerFxrDivModel (signedRaw (a i).im) (signedRaw (b i)) +
      2147483648 < (2 ^ 63 : Int)) :
    fxcRoundImag (vectDivSelfadj a b) i =
      innerFxrRoundDivArray (fxcImInts a) (fun k => signedRaw (b k)) i := by
  have hhi : innerFxrDivModel (signedRaw (a i).im) (signedRaw (b i)) <
      (2 ^ 63 : Int) := by omega
  have hrlo : -(2 ^ 63 : Int) ≤
      innerFxrDivModel (signedRaw (a i).im) (signedRaw (b i)) + 2147483648 := by
    omega
  exact fxcRoundImag_div_eq_innerRoundDiv a b i hzlo hhi hrlo hzhi

end FixedPoint
