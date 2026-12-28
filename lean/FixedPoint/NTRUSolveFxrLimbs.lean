/-
  FixedPoint/NTRUSolveFxrLimbs.lean

  Two-limb (32+32 bit) representation of the compiled `fxr` fixed-point
  type from `kgen_inner.h` / `kgen_fxp.c`.  A value has a low and high
  32-bit limb and a signed 64-bit raw value; this module models the scalar
  operations `fxr_add`, `fxr_sub`, `fxr_neg`, `fxr_double`, `fxr_mul2e`,
  `fxr_round`, and the depth-0 conversion
  `fxr_of_scaled32((uint64_t)t3[i] << 22)`, together with fixed-size array
  operations (`vect_add`, `vect_neg`, `vect_mul2e`, `vect_adj_fft`).
  The abstract rounded division contract is tied to the array view and to
  `fxrRoundDivList` / `fxrBabaiK`.
-/

import FixedPoint.NTRUSolveFXR
import FixedPoint.LimbOps

namespace FixedPoint

abbrev B32 : Nat := 4294967296
abbrev B64 : Nat := 18446744073709551616

structure Fxr where
  lo : Nat
  hi : Nat
  lo_lt : lo < B32
  hi_lt : hi < B32

def raw (x : Fxr) : Nat := x.lo + x.hi * B32

theorem raw_lt (x : Fxr) : raw x < B64 := by
  have hlo := x.lo_lt
  have hhi := x.hi_lt
  have hB : B32 * B32 = B64 := by decide
  dsimp [raw]
  have hle : x.hi ≤ B32 - 1 := by omega
  have hmul : x.hi * B32 ≤ (B32 - 1) * B32 :=
    Nat.mul_le_mul_right B32 hle
  have hconst : (B32 - 1) * B32 + B32 = B64 := by decide
  omega

def signedRaw (x : Fxr) : Int :=
  if raw x < 9223372036854775808 then (raw x : Int)
  else (raw x : Int) - (B64 : Int)

def fxrOfNat (v : Nat) : Fxr :=
  let u := v % B64
  { lo := u % B32
    hi := u / B32
    lo_lt := Nat.mod_lt u (by decide)
    hi_lt := by
      rw [Nat.div_lt_iff_lt_mul (by decide : 0 < B32)]
      have hu : u < B64 := Nat.mod_lt v (by decide)
      have hB : B32 * B32 = B64 := by decide
      omega }

theorem raw_fxrOfNat (v : Nat) : raw (fxrOfNat v) = v % B64 := by
  unfold fxrOfNat raw
  dsimp only
  have hdiv := Nat.div_add_mod (v % B64) B32
  have hmul : (v % B64) / B32 * B32 =
      B32 * ((v % B64) / B32) := Nat.mul_comm _ _
  omega

theorem dvd_cast_mod_B64 (v : Nat) :
    (B64 : Int) ∣ (v : Int) - (((v % B64 : Nat)) : Int) := by
  have h := Int.mul_ediv_add_emod (v : Int) (B64 : Int)
  rw [← Int.natCast_emod] at h
  have hB : (B64 : Int) = 18446744073709551616 := by decide
  rw [hB] at h ⊢
  refine ⟨(v : Int) / 18446744073709551616, ?_⟩
  omega

theorem natAbs_lt_B64_of_bounds {u : Int}
    (hlo : -(B64 : Int) < u) (hhi : u < (B64 : Int)) :
    u.natAbs < B64 := by
  apply Int.ofNat_lt.mp
  have hB : (B64 : Int) = 18446744073709551616 := by decide
  rw [hB] at hlo hhi ⊢
  by_cases h : 0 ≤ u
  · have hcast : (u.natAbs : Int) = u := Int.natAbs_of_nonneg h
    omega
  · have hcast : (u.natAbs : Int) = -u :=
      Int.ofNat_natAbs_of_nonpos (by omega)
    omega

theorem raw_ofNat_cong (v : Nat) :
    (B64 : Int) ∣ (v : Int) - (raw (fxrOfNat v) : Int) := by
  have h := dvd_cast_mod_B64 v
  rw [raw_fxrOfNat]
  exact h

theorem signedRaw_cong_raw (x : Fxr) :
    (B64 : Int) ∣ (raw x : Int) - signedRaw x := by
  unfold signedRaw
  split
  · refine ⟨0, ?_⟩; grind
  · refine ⟨1, ?_⟩; grind

theorem signedRaw_eq_of_dvd {x : Fxr} {z : Int}
    (hzlo : -(2 ^ 63 : Int) ≤ z) (hzhi : z < (2 ^ 63 : Int))
    (hdvd : (B64 : Int) ∣ (raw x : Int) - z) :
    signedRaw x = z := by
  have h63 : (2 ^ 63 : Int) = 9223372036854775808 := by decide
  have hB : (B64 : Int) = 18446744073709551616 := by decide
  have hrawInt : (raw x : Int) < 18446744073709551616 := by
    have h := raw_lt x
    have hBn : B64 = 18446744073709551616 := by decide
    rw [hBn] at h
    omega
  rw [h63] at hzlo hzhi
  rw [hB] at hdvd
  unfold signedRaw
  by_cases h : raw x < 9223372036854775808
  · rw [if_pos h]
    have hlt : ((raw x : Int) - z).natAbs < B64 := by
      apply natAbs_lt_B64_of_bounds
      · omega
      · omega
    have hzero := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
      (d := (B64 : Int)) hdvd (by simpa only [Int.natAbs_natCast] using hlt)
    omega
  · rw [if_neg h]
    rcases hdvd with ⟨k, hk⟩
    have hu : ((raw x : Int) - (B64 : Int)) - z =
        (B64 : Int) * (k - 1) := by grind
    have hlt : (((raw x : Int) - (B64 : Int)) - z).natAbs < B64 := by
      apply natAbs_lt_B64_of_bounds
      · omega
      · omega
    have hzero := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
      (d := (B64 : Int)) ⟨k - 1, hu⟩
      (by simpa only [Int.natAbs_natCast] using hlt)
    omega

def fxrAdd (x y : Fxr) : Fxr := fxrOfNat (raw x + raw y)
def fxrSub (x y : Fxr) : Fxr := fxrOfNat (raw x + B64 - raw y)
def fxrNeg (x : Fxr) : Fxr := fxrOfNat (B64 - raw x)
def fxrDouble (x : Fxr) : Fxr := fxrOfNat (raw x * 2)
def fxrMul2e (x : Fxr) (e : Nat) : Fxr := fxrOfNat (raw x * 2 ^ e)

theorem fxrAdd_cong (x y : Fxr) :
    (B64 : Int) ∣ (raw (fxrAdd x y) : Int) -
      (signedRaw x + signedRaw y) := by
  unfold fxrAdd
  have hmod := raw_ofNat_cong (raw x + raw y)
  have hx := signedRaw_cong_raw x
  have hy := signedRaw_cong_raw y
  rcases hmod with ⟨a, ha⟩
  rcases hx with ⟨b, hb⟩
  rcases hy with ⟨c, hc⟩
  have hcast : ((raw x + raw y : Nat) : Int) =
      (raw x : Int) + (raw y : Int) := by simp
  rw [hcast] at ha
  refine ⟨b + c - a, ?_⟩
  grind

theorem signedRaw_fxrAdd {x y : Fxr}
    (hlo : -(2 ^ 63 : Int) ≤ signedRaw x + signedRaw y)
    (hhi : signedRaw x + signedRaw y < (2 ^ 63 : Int)) :
    signedRaw (fxrAdd x y) = signedRaw x + signedRaw y :=
  signedRaw_eq_of_dvd hlo hhi (fxrAdd_cong x y)

theorem fxrSub_cong (x y : Fxr) :
    (B64 : Int) ∣ (raw (fxrSub x y) : Int) -
      (signedRaw x - signedRaw y) := by
  unfold fxrSub
  have hmod := raw_ofNat_cong (raw x + B64 - raw y)
  have hx := signedRaw_cong_raw x
  have hy := signedRaw_cong_raw y
  have hraw := raw_lt y
  rcases hmod with ⟨a, ha⟩
  rcases hx with ⟨b, hb⟩
  rcases hy with ⟨c, hc⟩
  have hcast : ((raw x + B64 - raw y : Nat) : Int) =
      (raw x : Int) + (B64 : Int) - (raw y : Int) := by
    have hB : (B64 : Int) = 18446744073709551616 := by decide
    omega
  rw [hcast] at ha
  refine ⟨b - c + 1 - a, ?_⟩
  grind

theorem signedRaw_fxrSub {x y : Fxr}
    (hlo : -(2 ^ 63 : Int) ≤ signedRaw x - signedRaw y)
    (hhi : signedRaw x - signedRaw y < (2 ^ 63 : Int)) :
    signedRaw (fxrSub x y) = signedRaw x - signedRaw y :=
  signedRaw_eq_of_dvd hlo hhi (fxrSub_cong x y)

theorem fxrNeg_cong (x : Fxr) :
    (B64 : Int) ∣ (raw (fxrNeg x) : Int) - (-signedRaw x) := by
  unfold fxrNeg
  have hmod := raw_ofNat_cong (B64 - raw x)
  have hx := signedRaw_cong_raw x
  have hraw := raw_lt x
  rcases hmod with ⟨a, ha⟩
  rcases hx with ⟨b, hb⟩
  have hcast : ((B64 - raw x : Nat) : Int) =
      (B64 : Int) - (raw x : Int) := by
    have hB : (B64 : Int) = 18446744073709551616 := by decide
    omega
  rw [hcast] at ha
  refine ⟨1 - b - a, ?_⟩
  grind

theorem signedRaw_fxrNeg {x : Fxr}
    (hlo : -(2 ^ 63 : Int) < -signedRaw x)
    (hhi : -signedRaw x < (2 ^ 63 : Int)) :
    signedRaw (fxrNeg x) = -signedRaw x :=
  signedRaw_eq_of_dvd (by omega) hhi (fxrNeg_cong x)

theorem fxrDouble_cong (x : Fxr) :
    (B64 : Int) ∣ (raw (fxrDouble x) : Int) - (2 * signedRaw x) := by
  unfold fxrDouble
  have hmod := raw_ofNat_cong (raw x * 2)
  have hx := signedRaw_cong_raw x
  rcases hmod with ⟨a, ha⟩
  rcases hx with ⟨b, hb⟩
  have hcast : ((raw x * 2 : Nat) : Int) = (raw x : Int) * 2 := by simp
  rw [hcast] at ha
  refine ⟨2 * b - a, ?_⟩
  grind

theorem signedRaw_fxrDouble {x : Fxr}
    (hlo : -(2 ^ 63 : Int) ≤ 2 * signedRaw x)
    (hhi : 2 * signedRaw x < (2 ^ 63 : Int)) :
    signedRaw (fxrDouble x) = 2 * signedRaw x :=
  signedRaw_eq_of_dvd hlo hhi (fxrDouble_cong x)

theorem fxrMul2e_cong (x : Fxr) (e : Nat) :
    (B64 : Int) ∣ (raw (fxrMul2e x e) : Int) -
      ((2 : Int) ^ e * signedRaw x) := by
  unfold fxrMul2e
  have hmod := raw_ofNat_cong (raw x * 2 ^ e)
  have hx := signedRaw_cong_raw x
  rcases hmod with ⟨a, ha⟩
  rcases hx with ⟨b, hb⟩
  have hcast : ((raw x * 2 ^ e : Nat) : Int) =
      (raw x : Int) * (2 : Int) ^ e := by simp
  rw [hcast] at ha
  refine ⟨(2 : Int) ^ e * b - a, ?_⟩
  grind

theorem signedRaw_fxrMul2e {x : Fxr} (e : Nat)
    (hlo : -(2 ^ 63 : Int) ≤ (2 : Int) ^ e * signedRaw x)
    (hhi : (2 : Int) ^ e * signedRaw x < (2 ^ 63 : Int)) :
    signedRaw (fxrMul2e x e) = (2 : Int) ^ e * signedRaw x :=
  signedRaw_eq_of_dvd hlo hhi (fxrMul2e_cong x e)

def signExtend32To64 (a : Int) : Nat :=
  if a < 0 then Int.toNat ((B64 : Int) + a) else Int.toNat a

theorem signExtend32To64_cong (a : Int)
    (ha : -2147483648 ≤ a) (hah : a < 2147483648) :
    (B64 : Int) ∣ (signExtend32To64 a : Int) - a := by
  unfold signExtend32To64
  split
  · rename_i hneg
    have h0 : 0 ≤ (B64 : Int) + a := by
      have h64 : (B64 : Int) = 18446744073709551616 := by decide
      omega
    rw [Int.toNat_of_nonneg h0]
    refine ⟨1, ?_⟩
    have h64 : (B64 : Int) = 18446744073709551616 := by decide
    omega
  · rename_i hnneg
    have h0 : 0 ≤ a := by omega
    rw [Int.toNat_of_nonneg h0]
    refine ⟨0, ?_⟩
    omega

def fxrOfScaled32 (t : Nat) : Fxr := fxrOfNat t

def fxrDownscale32 (a : Int) (sh : Nat) : Fxr :=
  fxrOfNat ((signExtend32To64 a * 2 ^ sh) % B64)

theorem signedRaw_fxrDownscale32_22 (a : Int)
    (ha : -2147483648 ≤ a) (hah : a < 2147483648) :
    signedRaw (fxrDownscale32 a 22) = a * 2 ^ 22 := by
  unfold fxrDownscale32
  let u := signExtend32To64 a * 2 ^ 22
  have hcong := signExtend32To64_cong a ha hah
  have hmod := dvd_cast_mod_B64 u
  have hx : (B64 : Int) ∣ (u : Int) - a * (2 : Int) ^ 22 := by
    rcases hcong with ⟨k, hk⟩
    refine ⟨k * 2 ^ 22, ?_⟩
    have hcast : (u : Int) = (signExtend32To64 a : Int) * 2 ^ 22 := by
      simp [u]
    rw [hcast]
    grind
  have hdvd : (B64 : Int) ∣ (raw (fxrOfNat (u % B64)) : Int) -
      a * 2 ^ 22 := by
    rw [raw_fxrOfNat]
    rcases hmod with ⟨p, hp⟩
    rcases hx with ⟨q, hq⟩
    refine ⟨-p + q, ?_⟩
    grind
  apply signedRaw_eq_of_dvd _ _ hdvd
  · have h64 : (2 ^ 63 : Int) = 9223372036854775808 := by decide
    have hpow : (2 : Int) ^ 22 = 4194304 := by decide
    rw [h64, hpow]
    omega
  · have h64 : (2 ^ 63 : Int) = 9223372036854775808 := by decide
    have hpow : (2 : Int) ^ 22 = 4194304 := by decide
    rw [h64, hpow]
    omega

def fxrRoundLimbs (x : Fxr) : Int :=
  let w := fxrOfNat (raw x + 2147483648)
  Int.fdiv (signedRaw w) (B32 : Int)

theorem signedRaw_fxrRound_w (x : Fxr)
    (hlo : -(2 ^ 63 : Int) ≤ signedRaw x + 2147483648)
    (hhi : signedRaw x + 2147483648 < (2 ^ 63 : Int)) :
    signedRaw (fxrOfNat (raw x + 2147483648)) =
      signedRaw x + 2147483648 := by
  have hmod := raw_ofNat_cong (raw x + 2147483648)
  have hx := signedRaw_cong_raw x
  have hdvd : (B64 : Int) ∣
      (raw (fxrOfNat (raw x + 2147483648)) : Int) -
        (signedRaw x + 2147483648) := by
    rcases hmod with ⟨a, ha⟩
    rcases hx with ⟨b, hb⟩
    have hcast : ((raw x + 2147483648 : Nat) : Int) =
        (raw x : Int) + 2147483648 := by simp
    rw [hcast] at ha
    refine ⟨b - a, ?_⟩
    grind
  exact signedRaw_eq_of_dvd hlo hhi hdvd

theorem fxrRoundLimbs_eq_model (x : Fxr)
    (hlo : -(2 ^ 63 : Int) ≤ signedRaw x + 2147483648)
    (hhi : signedRaw x + 2147483648 < (2 ^ 63 : Int)) :
    fxrRoundLimbs x = fxrRoundModel (signedRaw x) := by
  unfold fxrRoundLimbs fxrRoundModel
  dsimp only
  rw [signedRaw_fxrRound_w x hlo hhi]
  have h31 : (2147483648 : Int) = pow2 31 := by decide
  have h32 : (B32 : Int) = pow2 32 := by decide
  rw [h31, h32]

abbrev FxrArray (n : Nat) := Fin n → Fxr

def vectAdd {n : Nat} (a b : FxrArray n) : FxrArray n :=
  fun i => fxrAdd (a i) (b i)

def vectNeg {n : Nat} (a : FxrArray n) : FxrArray n :=
  fun i => fxrNeg (a i)

def vectMul2e {n : Nat} (e : Nat) (a : FxrArray n) : FxrArray n :=
  fun i => fxrMul2e (a i) e

def vectAdj {n : Nat} (a : FxrArray n) : FxrArray n :=
  fun i => if i.val < n / 2 then a i else fxrNeg (a i)

def depth0DownscaleArray {n : Nat} (coeffs : Fin n → Int) : FxrArray n :=
  fun i => fxrDownscale32 (coeffs i) 22

theorem vectAdd_signedRaw {n : Nat} (a b : FxrArray n)
    (hb : ∀ i : Fin n,
      -(2 ^ 63 : Int) ≤ signedRaw (a i) + signedRaw (b i) ∧
      signedRaw (a i) + signedRaw (b i) < (2 ^ 63 : Int)) :
    ∀ i : Fin n,
      signedRaw (vectAdd a b i) = signedRaw (a i) + signedRaw (b i) := by
  intro i
  exact signedRaw_fxrAdd (hb i).1 (hb i).2

theorem vectNeg_signedRaw {n : Nat} (a : FxrArray n)
    (hb : ∀ i : Fin n,
      -(2 ^ 63 : Int) < -signedRaw (a i) ∧
      -signedRaw (a i) < (2 ^ 63 : Int)) :
    ∀ i : Fin n, signedRaw (vectNeg a i) = -signedRaw (a i) := by
  intro i
  exact signedRaw_fxrNeg (hb i).1 (hb i).2

theorem vectMul2e_signedRaw {n : Nat} (e : Nat) (a : FxrArray n)
    (hb : ∀ i : Fin n,
      -(2 ^ 63 : Int) ≤ (2 : Int) ^ e * signedRaw (a i) ∧
      (2 : Int) ^ e * signedRaw (a i) < (2 ^ 63 : Int)) :
    ∀ i : Fin n,
      signedRaw (vectMul2e e a i) = (2 : Int) ^ e * signedRaw (a i) := by
  intro i
  exact signedRaw_fxrMul2e e (hb i).1 (hb i).2

theorem vectAdj_signedRaw {n : Nat} (a : FxrArray n)
    (hb : ∀ i : Fin n, i.val ≥ n / 2 →
      -(2 ^ 63 : Int) < -signedRaw (a i) ∧
      -signedRaw (a i) < (2 ^ 63 : Int)) :
    ∀ i : Fin n,
      signedRaw (vectAdj a i) =
        if i.val < n / 2 then signedRaw (a i) else -signedRaw (a i) := by
  intro i
  unfold vectAdj
  by_cases hi : i.val < n / 2
  · rw [if_pos hi, if_pos hi]
  · rw [if_neg hi, if_neg hi]
    exact signedRaw_fxrNeg (hb i (by omega)).1 (hb i (by omega)).2

theorem depth0DownscaleArray_signedRaw {n : Nat} (coeffs : Fin n → Int)
    (hb : ∀ i : Fin n,
      -2147483648 ≤ coeffs i ∧ coeffs i < 2147483648) :
    ∀ i : Fin n,
      signedRaw (depth0DownscaleArray coeffs i) =
        coeffs i * 2 ^ 22 := by
  intro i
  exact signedRaw_fxrDownscale32_22 (coeffs i) (hb i).1 (hb i).2

def fxrRoundArray {n : Nat} (a : FxrArray n) : Fin n → Int :=
  fun i => fxrRoundLimbs (a i)

theorem fxrRoundArray_eq_model {n : Nat} (a : FxrArray n)
    (hb : ∀ i : Fin n,
      -(2 ^ 63 : Int) ≤ signedRaw (a i) + 2147483648 ∧
      signedRaw (a i) + 2147483648 < (2 ^ 63 : Int)) :
    ∀ i : Fin n,
      fxrRoundArray a i = fxrRoundModel (signedRaw (a i)) := by
  intro i
  exact fxrRoundLimbs_eq_model (a i) (hb i).1 (hb i).2

def arrayToList {n : Nat} (a : Fin n → Int) : List Int := List.ofFn a

def fxrRoundDivArray {n : Nat} (num den : Fin n → Int) : Fin n → Int :=
  fun i => fxrRoundModel (fxrDivModel (num i) (den i))

theorem arrayToList_roundDiv {n : Nat} (num den : Fin n → Int) :
    arrayToList (fxrRoundDivArray num den) =
      fxrRoundDivList (arrayToList num) (arrayToList den) := by
  apply List.ext_getElem
  · simp [arrayToList, fxrRoundDivArray, fxrRoundDivList,
      List.length_zipWith]
  · intro i h1 h2
    simp [arrayToList, fxrRoundDivArray, fxrRoundDivList,
      List.getElem_ofFn, List.getElem_zipWith]

theorem fxrRoundDivArray_contract {n : Nat} (num den : Fin n → Int)
    (hd : ∀ i : Fin n, den i ≠ 0) (i : Fin n) :
    (((fxrRoundModel (fxrDivModel (num i) (den i)) * den i -
        num i) * pow2 32).natAbs) ≤
      (den i).natAbs * (2147483648 + 1) :=
  fxrRoundDivModel_contract (num i) (den i) (hd i)

end FixedPoint
