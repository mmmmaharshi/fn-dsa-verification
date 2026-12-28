/-
  FixedPoint/NTRUSolveAVX2Half.lean

  Register-level word model for `fxr_half_x4`.  It is proved equal to
  `fxrHalf` on raw lanes under the explicit boundary condition
  `raw x != 0x7fffffffffffffff`, with a concrete counterexample at the
  boundary (the C sequence adds 1 then applies the signed-shift sign fill).
-/

import FixedPoint.NTRUSolveAVX2Div
import FixedPoint.NTRUSolveFxrWrap
import FixedPoint.NTRUSolveAVX2FxcMul

namespace FixedPoint


-- copy needed lemmas from half1 and half3 via include? We'll rely on them? They aren't in modules.
-- so paste definitions/lemmas needed:
def fxrHalfX4Word (a : Nat) : Nat :=
  let ya := wordAdd64 a 1
  let yh := 2 ^ 63
  wordOr64 (wordSrli64 ya 1) (wordAnd64 ya yh)

theorem wordAnd_topbit (ya : Nat) (hya : ya < B64) :
    wordAnd64 ya (2 ^ 63) = if 2 ^ 63 ≤ ya then 2 ^ 63 else 0 := by
  rw [wordAnd64_def]
  have hB64 : B64 = 2 ^ 64 := by decide
  have hlt : ya < 2 ^ 64 := by rw [← hB64]; exact hya
  by_cases h : 2 ^ 63 ≤ ya
  · rw [ite_eq_left h]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.testBit_two_pow]
    by_cases hi : i = 63
    · subst hi
      have hbit : ya.testBit 63 = true := by
        rw [Nat.testBit_eq_decide_div_mod_eq]
        have h1 : 1 ≤ ya / 2 ^ 63 :=
          (Nat.le_div_iff_mul_le (by decide : 0 < 2 ^ 63)).mpr (by simpa using h)
        have h2 : ya / 2 ^ 63 < 2 :=
          (Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 63)).mpr (by
            have h2p : 2 * 2 ^ 63 = 2 ^ 64 := by decide
            rw [h2p]; exact hlt)
        have h3 : ya / 2 ^ 63 = 1 := by omega
        rw [h3]
        decide
      simp [hbit]
    · have h63 : ¬ (63 = i) := by omega
      simp [h63]
  · rw [ite_eq_right h]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    by_cases hi : i = 63
    · subst hi
      have hbit : ya.testBit 63 = false := Nat.testBit_lt_two_pow (by omega)
      simp [hbit]
    · have h63 : ¬ (63 = i) := by omega
      rw [Nat.testBit_two_pow]
      simp [h63]

theorem fxrHalfWord_step (ya : Nat) (hya : ya < B64) :
    wordOr64 (wordSrli64 ya 1) (wordAnd64 ya (2 ^ 63)) =
      ya / 2 + (if 2 ^ 63 ≤ ya then 2 ^ 63 else 0) := by
  rw [wordAnd_topbit ya hya]
  have hB64 : B64 = 2 * 2 ^ 63 := by decide
  unfold wordSrli64 wordOr64
  have hxlt : ya / 2 < 2 ^ 63 := by
    have hya' : ya < 2 ^ 63 * 2 := by rw [Nat.mul_comm, ← hB64]; exact hya
    exact Nat.div_lt_of_lt_mul hya'
  by_cases h : 2 ^ 63 ≤ ya
  · rw [ite_eq_left h]
    have heq : ya / 2 ^ 1 = ya / 2 := by rfl
    rw [heq]
    have hor : ya / 2 ||| 2 ^ 63 = ya / 2 + 2 ^ 63 :=
      Nat.or_two_pow_eq_add_of_lt hxlt
    rw [hor]
    have hsumlt : ya / 2 + 2 ^ 63 < B64 := by rw [hB64]; omega
    exact Nat.mod_eq_of_lt hsumlt
  · rw [ite_eq_right h]
    have heq : ya / 2 ^ 1 = ya / 2 := by rfl
    rw [heq]
    have hor : ya / 2 ||| 0 = ya / 2 := Nat.or_zero _
    rw [hor]
    have hlt : ya / 2 < B64 := by
      have : ya / 2 < 2 ^ 63 := hxlt
      rw [hB64]; omega
    exact Nat.mod_eq_of_lt hlt

theorem fxrHalfX4Word_eq_formula (a : Nat) (ha : a < B64) :
    fxrHalfX4Word a =
      wordAdd64 a 1 / 2 +
        (if 2 ^ 63 ≤ wordAdd64 a 1 then 2 ^ 63 else 0) := by
  unfold fxrHalfX4Word
  have hya : wordAdd64 a 1 < B64 := by
    unfold wordAdd64
    exact Nat.mod_lt _ (by decide)
  exact fxrHalfWord_step (wordAdd64 a 1) hya

theorem fdiv_nat_two (n : Nat) : Int.fdiv (n : Int) 2 = ((n / 2 : Nat) : Int) := by
  rw [Int.fdiv_eq_ediv, Int.natCast_ediv]
  simp

theorem fdiv_neg_two (m : Nat) :
    Int.fdiv (-(m : Int)) 2 = -(((m + 1) / 2 : Nat) : Int) := by
  rw [Int.neg_fdiv]
  have hpos : ¬ ((2:Int) = 0) := by decide
  simp only [hpos, false_or]
  have hdiv : (m:Int).fdiv 2 = ((m/2:Nat):Int) := fdiv_nat_two m
  by_cases hdvd : (2:Int) ∣ (m:Int)
  · rw [ite_eq_left hdvd, hdiv]
    have hm : 2 ∣ m := by exact_mod_cast hdvd
    have hmod : m % 2 = 0 := Nat.mod_eq_zero_of_dvd hm
    have heq : (m + 1) / 2 = m / 2 := by omega
    rw [heq]
    omega
  · rw [ite_eq_right hdvd, hdiv]
    have hm : ¬ 2 ∣ m := by
      intro h; apply hdvd; exact_mod_cast h
    have hmod : m % 2 = 1 := by
      have h2 := Nat.mod_two_eq_zero_or_one m
      rcases h2 with h | h
      · exact absurd (Nat.dvd_of_mod_eq_zero h) hm
      · exact h
    have heq : (m + 1) / 2 = m / 2 + 1 := by omega
    rw [heq]
    omega

theorem half_high_ident (Y : Nat) (hY : 2 ^ 63 ≤ Y) (hYlt : Y < B64) :
    Y / 2 + 2 ^ 63 = B64 - ((B64 - Y + 1) / 2) := by
  have hB : B64 = 2 ^ 64 := by decide
  have hB2 : 2 ^ 64 = 2 * 2 ^ 63 := by decide
  omega

theorem raw_fxrOfSigned_eq (z : Int) :
    raw (fxrOfSigned z) = (z % (B64 : Int)).toNat := by
  unfold fxrOfSigned
  rw [raw_fxrOfNat, Nat.mod_eq_of_lt (zMod_lt z)]

theorem signedRaw_fxrOfNat_eq (a : Nat) (ha : a < B64) :
    signedRaw (fxrOfNat a) = signedRawOf a := by
  unfold signedRaw signedRawOf
  have hraw : raw (fxrOfNat a) = a := by
    rw [raw_fxrOfNat, Nat.mod_eq_of_lt ha]
  rw [hraw]

theorem raw_fxrHalf_fxrOfNat (a : Nat) (ha : a < B64) :
    raw (fxrHalf (fxrOfNat a)) =
      (Int.fdiv (signedRawOf a + 1) 2 % (B64 : Int)).toNat := by
  unfold fxrHalf
  rw [raw_fxrOfSigned_eq, signedRaw_fxrOfNat_eq a ha]

theorem fxrHalfX4Word_eq_raw (a : Nat) (ha : a < B64)
    (hbd : a ≠ 9223372036854775807) :
    fxrHalfX4Word a = raw (fxrHalf (fxrOfNat a)) := by
  rw [fxrHalfX4Word_eq_formula a ha, raw_fxrHalf_fxrOfNat a ha]
  have hB : B64 = 18446744073709551616 := by decide
  by_cases hlow : a < 2 ^ 63
  · have hs : signedRawOf a = (a : Int) := by
      unfold signedRawOf
      rw [ite_eq_left hlow]
    have halt : a < 2 ^ 63 - 1 := by
      have : (2:Nat)^63 = 9223372036854775808 := by decide
      omega
    have hY : wordAdd64 a 1 = a + 1 := by
      unfold wordAdd64
      apply Nat.mod_eq_of_lt
      omega
    rw [hY]
    have hif : ¬ (2 ^ 63 ≤ a + 1) := by omega
    rw [ite_eq_right hif, hs]
    have hf : Int.fdiv ((a : Int) + 1) 2 = (((a + 1) / 2 : Nat) : Int) := by
      have := fdiv_nat_two (a + 1)
      have hcast : ((a + 1 : Nat) : Int) = (a : Int) + 1 := by push_cast; omega
      rw [hcast] at this
      exact this
    rw [hf, ← Int.natCast_emod]
    rw [Int.toNat_natCast]
    symm
    apply Nat.mod_eq_of_lt
    omega
  · have hge : 2 ^ 63 ≤ a := by omega
    have hs : signedRawOf a = (a : Int) - (B64 : Int) := by
      unfold signedRawOf
      rw [ite_eq_right (by omega : ¬ a < 2 ^ 63)]
    by_cases htop : a = B64 - 1
    · have hY : wordAdd64 a 1 = 0 := by
        unfold wordAdd64
        have : a + 1 = B64 := by omega
        rw [this, Nat.mod_self]
      rw [hY]
      have hif : ¬ (2 ^ 63 ≤ (0:Nat)) := by omega
      rw [ite_eq_right hif, hs]
      have harg : (a : Int) - (B64 : Int) + 1 = 0 := by omega
      rw [harg]
      simp
    · have hltB : a < B64 - 1 := by omega
      have hY : wordAdd64 a 1 = a + 1 := by
        unfold wordAdd64
        apply Nat.mod_eq_of_lt
        omega
      rw [hY]
      have hYge : 2 ^ 63 ≤ a + 1 := by omega
      rw [ite_eq_left hYge, hs]
      have harg : (a : Int) - (B64 : Int) + 1 = -(((B64 - (a + 1) : Nat)) : Int) := by omega
      rw [harg, fdiv_neg_two (B64 - (a + 1))]
      have hkpos : 0 < ((B64 - (a + 1) + 1) / 2) := by omega
      have hkle : ((B64 - (a + 1) + 1) / 2) ≤ B64 := by
        have : (B64 - (a + 1) + 1) / 2 ≤ B64 - (a + 1) + 1 := Nat.div_le_self _ 2
        omega
      rw [emod_neg_toNat _ hkle]
      have hmod : (B64 - ((B64 - (a + 1) + 1) / 2)) % B64 =
          B64 - ((B64 - (a + 1) + 1) / 2) := by
        apply Nat.mod_eq_of_lt
        omega
      rw [hmod]
      exact half_high_ident (a + 1) hYge (by omega)

theorem raw_fxrHalf_eq (x : Fxr) :
    raw (fxrHalf x) =
      (Int.fdiv (signedRawOf (raw x) + 1) 2 % (B64 : Int)).toNat := by
  unfold fxrHalf
  rw [raw_fxrOfSigned_eq]
  have hs : signedRaw x = signedRawOf (raw x) := by
    unfold signedRaw signedRawOf
    rfl
  rw [hs]

theorem fxrHalfX4Word_eq_raw_Fxr (x : Fxr)
    (hbd : raw x ≠ 9223372036854775807) :
    fxrHalfX4Word (raw x) = raw (fxrHalf x) := by
  rw [fxrHalfX4Word_eq_raw (raw x) (raw_lt x) hbd]
  rw [raw_fxrHalf_fxrOfNat (raw x) (raw_lt x), raw_fxrHalf_eq x]

theorem fxrHalfX4Word_boundary_counterexample :
    fxrHalfX4Word 9223372036854775807 ≠
      raw (fxrHalf (fxrOfNat 9223372036854775807)) := by
  decide

def regFxrHalfX4 (a : Reg256) : Reg256 := fun i => fxrHalfX4Word (a i)

theorem raw_avx2FxrHalfX4 (x : Vec4)
    (hbd : ∀ i : Fin 4, raw (x i) ≠ 9223372036854775807) :
    (fun i => raw (avx2FxrHalfX4 x i)) = regFxrHalfX4 (fun i => raw (x i)) := by
  funext i
  exact (fxrHalfX4Word_eq_raw_Fxr (x i) (hbd i)).symm


def fxrHalfC (x : Fxr) : Fxr :=
  fxrOfSigned (Int.fdiv (wrapSigned64 (signedRaw x + 1)) 2)

theorem raw_fxrHalfC_eq (x : Fxr) :
    raw (fxrHalfC x) =
      (Int.fdiv (wrapSigned64 (signedRaw x + 1)) 2 % (B64 : Int)).toNat := by
  unfold fxrHalfC
  rw [raw_fxrOfSigned_eq]

theorem signedRaw_eq_signedRawOf_raw (x : Fxr) :
    signedRaw x = signedRawOf (raw x) := by
  unfold signedRaw signedRawOf
  rfl

example : fxrHalfX4Word 9223372036854775807 =
    ((Int.fdiv (wrapSigned64 (signedRawOf 9223372036854775807 + 1)) 2 % (B64 : Int))).toNat := by
  decide

theorem fxrHalfC_eq_fxrHalf (x : Fxr)
    (hbd : raw x ≠ 9223372036854775807) :
    fxrHalfC x = fxrHalf x := by
  unfold fxrHalfC fxrHalf
  have hwrap : wrapSigned64 (signedRaw x + 1) = signedRaw x + 1 := by
    apply wrapSigned64_eq_self_of_bounds
    · have hb := signedRaw_bounds x
      omega
    · have hb := signedRaw_bounds x
      have hne : signedRaw x ≠ 2 ^ 63 - 1 := by
        intro h
        apply hbd
        have hs : signedRaw x = signedRawOf (raw x) := signedRaw_eq_signedRawOf_raw x
        unfold signedRawOf at hs
        by_cases hrawlow : raw x < 2 ^ 63
        · rw [ite_eq_left hrawlow] at hs
          have h63 : (2 ^ 63 : Int) = 9223372036854775808 := by decide
          omega
        · rw [ite_eq_right (by omega : ¬ raw x < 2 ^ 63)] at hs
          have hB64 : (B64 : Int) = 18446744073709551616 := by decide
          have hrawltI : (raw x : Int) < (B64 : Int) := by exact_mod_cast raw_lt x
          omega
      have h63 : (2 ^ 63 : Int) = 9223372036854775808 := by decide
      omega
  rw [hwrap]

theorem fxrHalfX4Word_eq_raw_FxrC (x : Fxr) :
    fxrHalfX4Word (raw x) = raw (fxrHalfC x) := by
  by_cases hbd : raw x = 9223372036854775807
  · rw [raw_fxrHalfC_eq x, signedRaw_eq_signedRawOf_raw x, hbd]
    decide
  · rw [fxrHalfC_eq_fxrHalf x hbd]
    exact fxrHalfX4Word_eq_raw_Fxr x hbd


def avx2FxrHalfCX4 (x : Vec4) : Vec4 := fun i => fxrHalfC (x i)

theorem raw_avx2FxrHalfC (x : Vec4) :
    (fun i : Fin 4 => raw (avx2FxrHalfCX4 x i)) =
      regFxrHalfX4 (fun i => raw (x i)) := by
  funext i
  exact (fxrHalfX4Word_eq_raw_FxrC (x i)).symm


theorem fxrHalfX4Word_eq_raw_Fxr_total (x : Fxr) :
    fxrHalfX4Word (raw x) =
      if raw x = 9223372036854775807 then 13835058055282163712
      else raw (fxrHalf x) := by
  by_cases h : raw x = 9223372036854775807
  · rw [ite_eq_left h, h]
    decide
  · rw [ite_eq_right h]
    exact fxrHalfX4Word_eq_raw_Fxr x h

theorem fxrHalfX4Word_eq_raw_FxrC_total (x : Fxr) :
    fxrHalfX4Word (raw x) =
      if raw x = 9223372036854775807 then 13835058055282163712
      else raw (fxrHalfC x) := by
  rw [fxrHalfX4Word_eq_raw_Fxr_total]
  by_cases h : raw x = 9223372036854775807
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h]
    rw [fxrHalfC_eq_fxrHalf x h]

theorem fxrHalfC_boundary_raw (x : Fxr) (h : raw x = 9223372036854775807) :
    raw (fxrHalfC x) = 13835058055282163712 := by
  rw [← fxrHalfX4Word_eq_raw_FxrC x, h]
  decide

theorem regFxrHalfX4_eq_raw_Fxr_total (x : Vec4) :
    regFxrHalfX4 (fun i => raw (x i)) =
      (fun i : Fin 4 =>
        if raw (x i) = 9223372036854775807 then 13835058055282163712
        else raw (fxrHalf (x i))) := by
  funext i
  exact fxrHalfX4Word_eq_raw_Fxr_total (x i)

theorem regFxrHalfX4_eq_raw_FxrC_total (x : Vec4) :
    regFxrHalfX4 (fun i => raw (x i)) =
      (fun i : Fin 4 =>
        if raw (x i) = 9223372036854775807 then 13835058055282163712
        else raw (fxrHalfC (x i))) := by
  funext i
  exact fxrHalfX4Word_eq_raw_FxrC_total (x i)

end FixedPoint
