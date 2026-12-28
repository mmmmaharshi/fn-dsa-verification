import FixedPoint.NTRUSolveFxrWrap
namespace FixedPoint

theorem innerFxrDivModel_natAbs_le_of_mul_bound (n d : Int)
    (hbound : n.natAbs * 2 ^ 32 < 2 ^ 62 * d.natAbs) :
    (innerFxrDivModel n d).natAbs ≤ 2 ^ 62 := by
  by_cases hd : d = 0
  · simp [innerFxrDivModel, hd]
  · unfold innerFxrDivModel
    simp only [hd]
    let ad := d.natAbs
    let N := n.natAbs * 2 ^ 32
    let q0 := N / ad
    let r := N % ad
    let qr := if 2 * r ≥ ad then q0 + 1 else q0
    have had : 0 < ad := Int.natAbs_pos.mpr hd
    have hN : N < 2 ^ 62 * ad := by simpa [N, ad] using hbound
    have hq0 : q0 < 2 ^ 62 := (Nat.div_lt_iff_lt_mul had).mpr hN
    have hqr_le : qr ≤ 2 ^ 62 := by
      dsimp [qr]
      split
      · omega
      · omega
    have hsign : (if (n < 0) = (d < 0) then (qr : Int) else -(qr : Int)).natAbs = qr := by
      split
      · exact Int.natCast_inj.mp
          (Int.natAbs_of_nonneg (Int.natCast_nonneg qr))
      · rw [Int.natAbs_neg]
        exact Int.natCast_inj.mp
          (Int.natAbs_of_nonneg (Int.natCast_nonneg qr))
    dsimp [ad, N, q0, r, qr] at hsign hqr_le ⊢
    rw [hsign]
    exact hqr_le

theorem innerFxrDivFromFxr_eq_model_of_natAbs_lt (x y : Fxr)
    (hbound : (signedRaw x).natAbs <
      2 ^ 31 * (2 * (signedRaw y).natAbs)) :
    innerFxrDivFromFxr x y =
      innerFxrDivModel (signedRaw x) (signedRaw y) := by
  apply innerFxrDivFromFxr_eq_model
  apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 31)).mpr
  rw [Nat.mul_comm (2 * (signedRaw y).natAbs) (2 ^ 31)]
  exact hbound

theorem signedRaw_natAbs_le_two63 (x : Fxr) :
    (signedRaw x).natAbs ≤ 2 ^ 63 := by
  have hb := signedRaw_bounds x
  apply Int.ofNat_le.mp
  have h63 : ((2 ^ 63 : Nat) : Int) = (2 ^ 63 : Int) := by decide
  rw [h63]
  by_cases h : 0 ≤ signedRaw x
  · rw [Int.natAbs_of_nonneg h]
    omega
  · rw [Int.ofNat_natAbs_of_nonpos (by omega)]
    omega

theorem int_bounds_of_natAbs_le {z : Int} {B : Nat}
    (h : z.natAbs ≤ B) :
    -(B : Int) ≤ z ∧ z ≤ (B : Int) := by
  have hb : (z.natAbs : Int) ≤ (B : Int) := by exact_mod_cast h
  constructor
  · by_cases hz : 0 ≤ z
    · have hz' : (z.natAbs : Int) = z := Int.natAbs_of_nonneg hz
      omega
    · have hz' : (z.natAbs : Int) = -z := Int.ofNat_natAbs_of_nonpos (by omega)
      omega
  · by_cases hz : 0 ≤ z
    · have hz' : (z.natAbs : Int) = z := Int.natAbs_of_nonneg hz
      omega
    · have hz' : (z.natAbs : Int) = -z := Int.ofNat_natAbs_of_nonpos (by omega)
      omega

theorem innerFxrDivFromFxr_eq_model_of_den_ge (x y : Fxr)
    (hy : 2 ^ 31 < (signedRaw y).natAbs) :
    innerFxrDivFromFxr x y =
      innerFxrDivModel (signedRaw x) (signedRaw y) := by
  apply innerFxrDivFromFxr_eq_model_of_natAbs_lt
  have hx := signedRaw_natAbs_le_two63 x
  have hy' : 2 ^ 31 + 1 ≤ (signedRaw y).natAbs := by omega
  calc
    (signedRaw x).natAbs ≤ 2 ^ 63 := hx
    _ < 2 ^ 31 * (2 * (2 ^ 31 + 1)) := by decide
    _ ≤ 2 ^ 31 * (2 * (signedRaw y).natAbs) :=
      Nat.mul_le_mul_left (2 ^ 31) (Nat.mul_le_mul_left 2 hy')

theorem fxcRoundReal_div_eq_innerRoundDiv_of_bound {hn : Nat}
    (a : Fin hn → Fxc) (b : Fin hn → Fxr) (i : Fin hn)
    (hbound : (signedRaw (a i).re).natAbs * 2 ^ 32 <
      2 ^ 62 * (signedRaw (b i)).natAbs) :
    fxcRoundReal (vectDivSelfadj a b) i =
      innerFxrRoundDivArray (fxcReInts a) (fun k => signedRaw (b k)) i := by
  let q := innerFxrDivModel (signedRaw (a i).re) (signedRaw (b i))
  have hq : q.natAbs ≤ 2 ^ 62 :=
    innerFxrDivModel_natAbs_le_of_mul_bound
      (signedRaw (a i).re) (signedRaw (b i)) hbound
  have hqint := int_bounds_of_natAbs_le hq
  have hqlo : -(2 ^ 63 : Int) ≤ q := by omega
  have hqhi : q + 2147483648 < (2 ^ 63 : Int) := by
    have h622 : (2 ^ 62 : Int) = 4611686018427387904 := by decide
    have h632 : (2 ^ 63 : Int) = 9223372036854775808 := by decide
    omega
  exact fxcRoundReal_div_eq_innerRoundDiv' a b i hqlo hqhi


theorem fxcRoundImag_div_eq_innerRoundDiv_of_bound {hn : Nat}
    (a : Fin hn → Fxc) (b : Fin hn → Fxr) (i : Fin hn)
    (hbound : (signedRaw (a i).im).natAbs * 2 ^ 32 <
      2 ^ 62 * (signedRaw (b i)).natAbs) :
    fxcRoundImag (vectDivSelfadj a b) i =
      innerFxrRoundDivArray (fxcImInts a) (fun k => signedRaw (b k)) i := by
  let q := innerFxrDivModel (signedRaw (a i).im) (signedRaw (b i))
  have hq : q.natAbs ≤ 2 ^ 62 :=
    innerFxrDivModel_natAbs_le_of_mul_bound
      (signedRaw (a i).im) (signedRaw (b i)) hbound
  have hqint := int_bounds_of_natAbs_le hq
  have hqlo : -(2 ^ 63 : Int) ≤ q := by omega
  have hqhi : q + 2147483648 < (2 ^ 63 : Int) := by
    have h622 : (2 ^ 62 : Int) = 4611686018427387904 := by decide
    have h632 : (2 ^ 63 : Int) = 9223372036854775808 := by decide
    omega
  exact fxcRoundImag_div_eq_innerRoundDiv' a b i hqlo hqhi

end FixedPoint
