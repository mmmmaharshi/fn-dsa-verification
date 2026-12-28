/-
  FixedPoint/NTRUSolveAVX2Mul.lean

  Register-level 256-bit word model for the signed 32-bit multiply,
  compare-mask, shift, and bitwise-and intrinsics in `fxr_mul_x4`
  (kgen_inner.h), plus the exact lane equality between that intrinsic
  sequence and the 32-bit-limb model `fxrMulLimbs`.

  The scalar helpers `wordMulEpu32`, `wordSraiEpi32_31`, `mask32`,
  `wordSlli64`, `wordSrli64`, and `wordAnd64` model one 64-bit word of
  `_mm256_mul_epu32`, `_mm256_srai_epi32(...,31)`,
  `_mm256_cmpgt_epi32`-style sign masks, `_mm256_slli_epi64`,
  `_mm256_srli_epi64`, and `_mm256_and_si256`.  `fxrMulX4Word` is the
  literal instruction sequence of `fxr_mul_x4` on one 64-bit element.
  `fxrMulX4Word_eq_raw` proves it equals `fxrMulLimbs` on raw words;
  `regFxrMulX4` lifts it to `Reg256 = Fin 4 -> Nat` and
  `raw_avx2FxrMulX4` connects it to the semantic `avx2FxrMulX4`.

  `fxr_sqr_x4`, `fxr_half_x4`, `fxc_mul_x4`, and `avx2_fxr_div_x4`
  remain outside this module's equality theorems.
-/

import FixedPoint.NTRUSolveAVX2Reg

namespace FixedPoint


def wordSlli64 (a n : Nat) : Nat := (a * 2 ^ n) % B64

def wordSrli64 (a n : Nat) : Nat := a / 2 ^ n

def wordMulEpu32 (a b : Nat) : Nat := (a % B32) * (b % B32)

def mask32 (v : Nat) : Nat :=
  if 2 ^ 31 ≤ v % B32 then B32 - 1 else 0

def wordSraiEpi32_31 (a : Nat) : Nat :=
  mask32 (a % B32) + mask32 ((a / B32) % B32) * B32

def wordAnd64 (a b : Nat) : Nat := a &&& b

theorem wordAnd64_def (a b : Nat) : wordAnd64 a b = a &&& b := rfl

theorem wordAdd64_def (a b : Nat) : wordAdd64 a b = (a + b) % B64 := rfl

theorem wordSub64_def (a b : Nat) : wordSub64 a b = (a + B64 - b) % B64 := rfl

theorem raw_mod_B32 (x : Fxr) : raw x % B32 = x.lo := by
  unfold raw
  rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt x.lo_lt]

theorem raw_div_B32 (x : Fxr) : raw x / B32 = x.hi := by
  unfold raw
  rw [Nat.add_mul_div_right _ _ (by decide : 0 < B32)]
  rw [Nat.div_eq_of_lt x.lo_lt, Nat.zero_add]

theorem B32_eq_two_pow : B32 = 2 ^ 32 := by decide

theorem eq_of_mod_div_B32 {a b : Nat}
    (hmod : a % B32 = b % B32) (hdiv : a / B32 = b / B32) : a = b := by
  have ha := Nat.div_add_mod a B32
  have hb := Nat.div_add_mod b B32
  rw [hmod, hdiv] at ha
  exact ha.symm.trans hb

theorem mask32_lt_B32 (v : Nat) : mask32 v < B32 := by
  unfold mask32
  have hmod := Nat.mod_lt v (by decide : 0 < B32)
  split <;> omega

theorem mask32_of_lt {hi : Nat} (hhi : hi < B32) :
    mask32 hi = if 2 ^ 31 ≤ hi then B32 - 1 else 0 := by
  unfold mask32
  rw [Nat.mod_eq_of_lt hhi]

theorem land_mul_B32_mask32 {bl hi : Nat} :
    (bl * B32) &&& (mask32 hi * B32) = (bl &&& mask32 hi) * B32 := by
  apply eq_of_mod_div_B32
  · have hmod1 : ((bl * B32) &&& (mask32 hi * B32)) % B32 = 0 := by
      rw [B32_eq_two_pow, Nat.and_mod_two_pow]
      simp [B32_eq_two_pow, Nat.mul_mod_left]
    have hmod2 : ((bl &&& mask32 hi) * B32) % B32 = 0 := by
      rw [Nat.mul_mod_left]
    rw [hmod1, hmod2]
  · rw [B32_eq_two_pow, Nat.and_div_two_pow]
    have h1 : bl * 2 ^ 32 / 2 ^ 32 = bl := Nat.mul_div_left bl (by decide)
    have h2 : mask32 hi * 2 ^ 32 / 2 ^ 32 = mask32 hi :=
      Nat.mul_div_left (mask32 hi) (by decide)
    rw [h1, h2]
    rw [Nat.mul_div_left (bl &&& mask32 hi) (by decide : 0 < B32)]

theorem land_mul_B32_mask32_lo {bl lo hi : Nat} :
    (bl * B32) &&& (mask32 lo + mask32 hi * B32) = (bl &&& mask32 hi) * B32 := by
  have hsmall : mask32 lo < B32 := mask32_lt_B32 lo
  have hsplit : (bl * B32) &&& (mask32 lo + mask32 hi * B32) =
      (bl * B32) &&& (mask32 hi * B32) := by
    apply eq_of_mod_div_B32
    · rw [B32_eq_two_pow, Nat.and_mod_two_pow, Nat.and_mod_two_pow]
      have hlo_mod : mask32 lo % B32 = mask32 lo := Nat.mod_eq_of_lt hsmall
      have hadd_mod : (mask32 lo + mask32 hi * B32) % B32 = mask32 lo := by
        rw [Nat.add_mul_mod_self_right]
        exact hlo_mod
      have hx_mod : bl * 2 ^ 32 % 2 ^ 32 = 0 := by
        rw [← B32_eq_two_pow]
        exact Nat.mul_mod_left bl B32
      rw [hx_mod, hadd_mod]
      rw [← B32_eq_two_pow]
      simp [B32_eq_two_pow, Nat.mul_mod_left]
    · rw [B32_eq_two_pow, Nat.and_div_two_pow, Nat.and_div_two_pow]
      have hadd_div : (mask32 lo + mask32 hi * B32) / B32 = mask32 hi := by
        rw [Nat.add_mul_div_right _ _ (by decide : 0 < B32)]
        rw [Nat.div_eq_of_lt hsmall, Nat.zero_add]
      rw [hadd_div]
      have h1 : bl * 2 ^ 32 / 2 ^ 32 = bl := Nat.mul_div_left bl (by decide)
      have h2 : mask32 hi * 2 ^ 32 / 2 ^ 32 = mask32 hi :=
        Nat.mul_div_left (mask32 hi) (by decide)
      rw [h1, h2]
  rw [hsplit]
  exact land_mul_B32_mask32

theorem land_mul_B32_mask32_full {bl lo hi : Nat} (hbl : bl < B32) (hhi : hi < B32) :
    (bl * B32) &&& (mask32 lo + mask32 hi * B32) =
      if 2 ^ 31 ≤ hi then bl * B32 else 0 := by
  rw [land_mul_B32_mask32_lo, mask32_of_lt hhi]
  by_cases h : 2 ^ 31 ≤ hi
  · simp only [h, ite_true]
    have hbl' : bl < 2 ^ 32 := by rw [← B32_eq_two_pow]; exact hbl
    have hmask : B32 - 1 = 2 ^ 32 - 1 := by rw [B32_eq_two_pow]
    rw [hmask, Nat.and_two_pow_sub_one_of_lt_two_pow hbl']
  · simp only [h, ite_false]
    simp


theorem mul_B32_lt_B64 {a : Nat} (ha : a < B32) : a * B32 < B64 := by
  have hBpos : 0 < B32 := by decide
  have hle : a ≤ B32 - 1 := by omega
  calc
    a * B32 ≤ (B32 - 1) * B32 := Nat.mul_le_mul_right B32 hle
    _ = B64 - B32 := by decide
    _ < B64 := by decide

theorem raw_mul_B32_mod (y : Fxr) : raw y * 2 ^ 32 % B64 = y.lo * B32 := by
  rw [← B32_eq_two_pow]
  unfold raw
  have hB : B32 * B32 = B64 := by decide
  calc
    (y.lo + y.hi * B32) * B32 % B64
        = (y.lo * B32 + y.hi * B64) % B64 := by
          rw [Nat.add_mul, Nat.mul_assoc, hB]
    _ = (y.lo * B32) % B64 := by
          rw [Nat.add_mul_mod_self_right]
    _ = y.lo * B32 := Nat.mod_eq_of_lt (mul_B32_lt_B64 y.lo_lt)

theorem corrWord_eq (x y : Fxr) :
    wordAnd64 (wordSlli64 (raw y) 32) (wordSraiEpi32_31 (raw x)) =
      if 2 ^ 31 ≤ x.hi then y.lo * B32 else 0 := by
  rw [wordAnd64_def]
  dsimp only [wordSlli64, wordSraiEpi32_31]
  rw [raw_mod_B32 x, raw_div_B32 x, raw_mul_B32_mod y]
  rw [Nat.mod_eq_of_lt x.hi_lt]
  exact land_mul_B32_mask32_full y.lo_lt x.hi_lt

theorem raw_mulEpu32_self (x y : Fxr) :
    wordMulEpu32 (raw x) (raw y) = x.lo * y.lo := by
  unfold wordMulEpu32
  rw [raw_mod_B32 x, raw_mod_B32 y]

theorem raw_srli32_mul (x y : Fxr) :
    wordSrli64 (wordMulEpu32 (raw x) (raw y)) 32 =
      (x.lo * y.lo) / B32 := by
  unfold wordSrli64
  rw [raw_mulEpu32_self, ← B32_eq_two_pow]

theorem raw_mulEpu32_srli (x y : Fxr) :
    wordMulEpu32 (raw x) (wordSrli64 (raw y) 32) = x.lo * y.hi := by
  unfold wordMulEpu32 wordSrli64
  rw [raw_mod_B32 x, raw_div_B32 y]
  rw [Nat.mod_eq_of_lt y.hi_lt]

theorem raw_slli32_mul (x y : Fxr) :
    wordSlli64 (wordMulEpu32 (wordSrli64 (raw x) 32)
        (wordSrli64 (raw y) 32)) 32 =
      (x.hi * y.hi * B32) % B64 := by
  unfold wordSlli64
  rw [← B32_eq_two_pow]
  unfold wordMulEpu32 wordSrli64
  rw [raw_div_B32 x, raw_div_B32 y]
  rw [Nat.mod_eq_of_lt x.hi_lt, Nat.mod_eq_of_lt y.hi_lt]

def fxrMulX4Word (a b : Nat) : Nat :=
  let ya_hi := wordSrli64 a 32
  let yb_hi := wordSrli64 b 32
  let y1 := wordSrli64 (wordMulEpu32 a b) 32
  let y2 := wordMulEpu32 a yb_hi
  let y3 := wordMulEpu32 ya_hi b
  let y4 := wordSlli64 (wordMulEpu32 ya_hi yb_hi) 32
  let y5 := wordAdd64 (wordAdd64 y1 y2) (wordAdd64 y3 y4)
  let yna := wordSraiEpi32_31 a
  let ynb := wordSraiEpi32_31 b
  let c1 := wordAnd64 (wordSlli64 b 32) yna
  let c2 := wordAnd64 (wordSlli64 a 32) ynb
  wordSub64 y5 (wordAdd64 c1 c2)


theorem raw_srli_mulEpu32 (x y : Fxr) :
    wordMulEpu32 (wordSrli64 (raw x) 32) (raw y) = x.hi * y.lo := by
  unfold wordMulEpu32 wordSrli64
  rw [raw_div_B32 x, Nat.mod_eq_of_lt x.hi_lt, raw_mod_B32 y]

theorem wordAdd64_four (a b c d : Nat) :
    wordAdd64 (wordAdd64 a b) (wordAdd64 c d) = (a + b + c + d) % B64 := by
  simp only [wordAdd64_def]
  calc
    ((a + b) % B64 + (c + d) % B64) % B64
        = (a + b + (c + d) % B64) % B64 :=
          Nat.mod_add_mod (a + b) B64 ((c + d) % B64)
    _ = (a + b + (c + d)) % B64 :=
          Nat.add_mod_mod (a + b) (c + d) B64
    _ = (a + b + c + d) % B64 := by
      congr 1
      omega

theorem nat_eq_toNat_of_dvd {n : Nat} {T : Int} (hn : n < B64)
    (hdvd : (B64 : Int) ∣ (n : Int) - T) :
    n = (T % (B64 : Int)).toNat := by
  have hBpos : (0 : Int) < (B64 : Int) := by decide
  have hzero : (((n : Int) - T) % (B64 : Int)) = 0 :=
    Int.emod_eq_zero_of_dvd hdvd
  have hmod : ((n : Int) % (B64 : Int)) = T % (B64 : Int) :=
    Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr hzero
  have hne : ((n : Int) % (B64 : Int)) = (n : Int) := by
    apply Int.emod_eq_of_lt
    · omega
    · exact_mod_cast hn
  have hnonneg : 0 ≤ T % (B64 : Int) := Int.emod_nonneg T (by decide)
  have hcast : (((T % (B64 : Int)).toNat : Int)) = T % (B64 : Int) :=
    Int.toNat_of_nonneg hnonneg
  have hEq : (((T % (B64 : Int)).toNat : Int)) = (n : Int) := by
    rw [hcast, ← hmod, hne]
  exact_mod_cast hEq.symm

theorem dvd_mod_sub (a b : Nat) (hb : b < B64) :
    (B64 : Int) ∣ (((a + B64 - b) % B64 : Nat) : Int) - ((a : Int) - (b : Int)) := by
  have h1 := dvd_cast_mod_B64 (a + B64 - b)
  have hnat : a + B64 - b + b = a + B64 := by omega
  have hint : ((a + B64 - b : Nat) : Int) + (b : Int) = (a : Int) + (B64 : Int) := by
    exact_mod_cast hnat
  have h2 : (B64 : Int) ∣ ((a + B64 - b : Nat) : Int) - ((a : Int) - (b : Int)) := by
    refine ⟨1, ?_⟩
    rw [Int.mul_one]
    omega
  have hsum := Int.dvd_add h2 (Int.dvd_neg.mpr h1)
  have heq : ((a + B64 - b : Nat) : Int) - ((a : Int) - (b : Int)) +
      -(((a + B64 - b : Nat) : Int) - (((a + B64 - b) % B64 : Nat) : Int)) =
      (((a + B64 - b) % B64 : Nat) : Int) - ((a : Int) - (b : Int)) := by omega
  rw [← heq]
  exact hsum

theorem dvd_raw_mod_sub_of (A c1 c2 : Nat) (T : Int)
    (h : (B64 : Int) ∣ (A : Int) - (c1 : Int) - (c2 : Int) - T) :
    (B64 : Int) ∣
      (((A % B64 + B64 - (c1 + c2) % B64) % B64 : Nat) : Int) - T := by
  have hsub := dvd_mod_sub (A % B64) ((c1 + c2) % B64) (Nat.mod_lt _ (by decide))
  have hA := Int.dvd_neg.mpr (dvd_cast_mod_B64 A)
  have hC := dvd_cast_mod_B64 (c1 + c2)
  have hsum := Int.dvd_add (Int.dvd_add (Int.dvd_add hsub hA) hC) h
  have heq :
      (((((((A % B64 + B64 - (c1 + c2) % B64) % B64 : Nat) : Int)
          - (((A % B64 : Nat) : Int) - (((c1 + c2) % B64 : Nat) : Int)))
        + -((A : Int) - ((A % B64 : Nat) : Int)))
        + (((c1 + c2 : Nat) : Int) - (((c1 + c2) % B64 : Nat) : Int)))
        + ((A : Int) - (c1 : Int) - (c2 : Int) - T)) =
      (((A % B64 + B64 - (c1 + c2) % B64) % B64 : Nat) : Int) - T := by
    simp only [Int.natCast_add]
    grind
  rw [← heq]
  exact hsum

theorem fxrMulX4Word_eq_raw (x y : Fxr) :
    fxrMulX4Word (raw x) (raw y) = raw (fxrMulLimbs x y) := by
  rw [raw_fxrMulLimbs]
  unfold fxrMulX4Word
  dsimp only
  rw [raw_srli32_mul x y, raw_mulEpu32_srli x y, raw_srli_mulEpu32 x y,
      raw_slli32_mul x y, corrWord_eq x y, corrWord_eq y x]
  have hpow31 : (2 : Nat) ^ 31 = 2147483648 := by decide
  have hA : wordAdd64 (wordAdd64 (x.lo * y.lo / B32) (x.lo * y.hi))
      (wordAdd64 (x.hi * y.lo) (x.hi * y.hi * B32 % B64)) =
      (x.lo * y.lo / B32 + x.lo * y.hi + x.hi * y.lo +
        x.hi * y.hi * B32) % B64 := by
    rw [wordAdd64_four, Nat.add_mod_mod]
  rw [hA, wordSub64_def, wordAdd64_def]
  unfold fxrMulTerms hiSigned
  dsimp only
  by_cases hx : x.hi < 2147483648 <;> by_cases hy : y.hi < 2147483648
  · have hx' : ¬ 2 ^ 31 ≤ x.hi := by rw [hpow31]; omega
    have hy' : ¬ 2 ^ 31 ≤ y.hi := by rw [hpow31]; omega
    rw [ite_eq_right hx', ite_eq_right hy', ite_eq_left hx, ite_eq_left hy]
    refine nat_eq_toNat_of_dvd (Nat.mod_lt _ (by decide)) ?_
    refine dvd_raw_mod_sub_of _ 0 0 _ ?_
    simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_zero]
    have hcast0 : ((x.lo * y.lo / B32 : Nat) : Int) = (x.lo * y.lo / B32 : Nat) := rfl
    refine ⟨0, ?_⟩
    simp
  · have hx' : ¬ 2 ^ 31 ≤ x.hi := by rw [hpow31]; omega
    have hy' : 2 ^ 31 ≤ y.hi := by rw [hpow31]; omega
    rw [ite_eq_right hx', ite_eq_left hy', ite_eq_left hx, ite_eq_right hy]
    refine nat_eq_toNat_of_dvd (Nat.mod_lt _ (by decide)) ?_
    refine dvd_raw_mod_sub_of _ 0 (x.lo * B32) _ ?_
    simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_zero]
    refine ⟨(x.hi : Int), ?_⟩
    have hB : (B32 : Int) * (B32 : Int) = (B64 : Int) := by decide
    grind
  · have hx' : 2 ^ 31 ≤ x.hi := by rw [hpow31]; omega
    have hy' : ¬ 2 ^ 31 ≤ y.hi := by rw [hpow31]; omega
    rw [ite_eq_left hx', ite_eq_right hy', ite_eq_right hx, ite_eq_left hy]
    refine nat_eq_toNat_of_dvd (Nat.mod_lt _ (by decide)) ?_
    refine dvd_raw_mod_sub_of _ (y.lo * B32) 0 _ ?_
    simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_zero]
    refine ⟨(y.hi : Int), ?_⟩
    have hB : (B32 : Int) * (B32 : Int) = (B64 : Int) := by decide
    grind
  · have hx' : 2 ^ 31 ≤ x.hi := by rw [hpow31]; omega
    have hy' : 2 ^ 31 ≤ y.hi := by rw [hpow31]; omega
    rw [ite_eq_left hx', ite_eq_left hy', ite_eq_right hx, ite_eq_right hy]
    refine nat_eq_toNat_of_dvd (Nat.mod_lt _ (by decide)) ?_
    refine dvd_raw_mod_sub_of _ (y.lo * B32) (x.lo * B32) _ ?_
    simp only [Int.natCast_add, Int.natCast_mul]
    refine ⟨(x.hi : Int) + (y.hi : Int) - (B32 : Int), ?_⟩
    have hB : (B32 : Int) * (B32 : Int) = (B64 : Int) := by decide
    have hB3 : (B32 : Int) * (B32 : Int) * (B32 : Int) = (B64 : Int) * (B32 : Int) := by
      rw [hB]
    grind

-- Register-level lane models of the scalar intrinsics above.
def regSlli64 (a : Reg256) (n : Nat) : Reg256 :=
  fun i => wordSlli64 (a i) n

def regSrli64 (a : Reg256) (n : Nat) : Reg256 :=
  fun i => wordSrli64 (a i) n

def regMulEpu32 (a b : Reg256) : Reg256 :=
  fun i => wordMulEpu32 (a i) (b i)

def regAnd64 (a b : Reg256) : Reg256 :=
  fun i => wordAnd64 (a i) (b i)

-- `_mm256_srai_epi32(...,31)` per 64-bit word: low and high 32-bit
-- lane sign masks packed back into one 64-bit word.
def regSraiEpi32_31 (a : Reg256) : Reg256 :=
  fun i => wordSraiEpi32_31 (a i)

-- Literal `fxr_mul_x4` instruction sequence, lane-wise on a register.
def regFxrMulX4 (a b : Reg256) : Reg256 :=
  fun i => fxrMulX4Word (a i) (b i)

theorem raw_avx2FxrMulX4 (x y : Vec4) :
    (fun i => raw (avx2FxrMulX4 x y i)) =
      regFxrMulX4 (fun i => raw (x i)) (fun i => raw (y i)) := by
  funext i
  exact (fxrMulX4Word_eq_raw (x i) (y i)).symm

theorem raw_avx2FxrMulX4_apply (x y : Vec4) (i : Fin 4) :
    raw (avx2FxrMulX4 x y i) =
      regFxrMulX4 (fun j => raw (x j)) (fun j => raw (y j)) i :=
  congrFun (raw_avx2FxrMulX4 x y) i

theorem raw_avx2FxrSqrX4_apply (x : Vec4) (i : Fin 4) :
    raw (avx2FxrSqrX4 x i) =
      regFxrMulX4 (fun j => raw (x j)) (fun j => raw (x j)) i :=
  raw_avx2FxrMulX4_apply x x i

end FixedPoint
