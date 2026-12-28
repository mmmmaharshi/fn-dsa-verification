/-
  FixedPoint/NTRUSolveAVX2Sqr.lean

  Register-level word model for `fxr_sqr_x4` (kgen_inner.h).  The literal
  instruction sequence `fxrSqrX4Word` is proved equal on raw lanes to
  `fxrSqrLimbs` (hence to `fxrMulLimbs x x`) via
  `fxrSqrX4Word_eq_raw` and `raw_avx2FxrSqrX4`.
-/

import FixedPoint.NTRUSolveAVX2Mul

namespace FixedPoint


theorem mul_B32_mod (n : Nat) : (n * B32) % B64 = (n % B32) * B32 := by
  have hB : B64 = B32 * B32 := by decide
  rw [hB]
  have hdec : B32 * (n / B32) + n % B32 = n := Nat.div_add_mod n B32
  have hlt : (n % B32) * B32 < B32 * B32 := by
    have := mul_B32_lt_B64 (Nat.mod_lt n (by decide : 0 < B32))
    simpa [hB] using this
  calc
    (n * B32) % (B32 * B32)
        = ((B32 * (n / B32) + n % B32) * B32) % (B32 * B32) := by rw [hdec]
    _ = ((n / B32) * (B32 * B32) + (n % B32) * B32) % (B32 * B32) := by
          have e : (B32 * (n / B32) + n % B32) * B32
              = (n / B32) * (B32 * B32) + (n % B32) * B32 := by
            rw [Nat.add_mul]
            have hfirst : B32 * (n / B32) * B32 = (n / B32) * (B32 * B32) := by ac_rfl
            rw [hfirst]
          rw [e]
    _ = ((n % B32) * B32) % (B32 * B32) := by
          have e2 : (n / B32) * (B32 * B32) + (n % B32) * B32
              = (B32 * B32) * (n / B32) + (n % B32) * B32 := by
            rw [Nat.mul_comm (n / B32) (B32 * B32)]
          rw [e2, Nat.mul_add_mod_self_left]
    _ = (n % B32) * B32 := Nat.mod_eq_of_lt hlt

theorem wordSlli64_double (a : Nat) :
    wordSlli64 a 33 = wordAdd64 (wordSlli64 a 32) (wordSlli64 a 32) := by
  unfold wordSlli64 wordAdd64
  have h33 : (2:Nat)^33 = 2 ^ 32 * 2 := by decide
  rw [h33]
  have hcomm : a * (2 ^ 32 * 2) = (a * 2 ^ 32) * 2 := by ac_rfl
  rw [hcomm, Nat.mul_mod]
  have h2 : (2 : Nat) % B64 = 2 := by decide
  rw [h2]
  have hdouble : (a * 2 ^ 32 % B64) * 2 = (a * 2 ^ 32 % B64) + (a * 2 ^ 32 % B64) := by omega
  rw [hdouble]

theorem slli33_raw (x : Fxr) :
    wordSlli64 (raw x) 33 = ((2 * x.lo) % B32) * B32 := by
  unfold wordSlli64 raw
  have h33 : (2:Nat)^33 = 2 ^ 32 * 2 := by decide
  rw [h33]
  have hB : B32 * 2 ^ 33 = 2 * B64 := by decide
  -- rewrite (lo + hi*B32) * 2^33
  have hsplit : (x.lo + x.hi * B32) * 2 ^ 33
      = x.lo * 2 ^ 33 + x.hi * (B32 * 2 ^ 33) := by
    rw [Nat.add_mul, Nat.mul_assoc]
  rw [hsplit, hB]
  have hval : x.hi * (2 * B64) = (2 * x.hi) * B64 := by ac_rfl
  rw [hval, Nat.add_mul_mod_self_right]
  have hlo : x.lo * 2 ^ 33 = (2 * x.lo) * B32 := by
    -- 2^33 = 2 * 2^32 = 2 * B32
    have : (2:Nat)^33 = 2 * B32 := by decide
    rw [this]; ac_rfl
  rw [hlo, mul_B32_mod]

theorem corrWordSq_eq (x : Fxr) :
    wordAnd64 (wordSlli64 (raw x) 33) (wordSraiEpi32_31 (raw x)) =
      if 2 ^ 31 ≤ x.hi then (2 * x.lo * B32) % B64 else 0 := by
  rw [slli33_raw x, wordAnd64_def]
  dsimp only [wordSraiEpi32_31]
  rw [raw_mod_B32 x, raw_div_B32 x, Nat.mod_eq_of_lt x.hi_lt]
  have hbl : (2 * x.lo) % B32 < B32 := Nat.mod_lt _ (by decide : 0 < B32)
  have h := land_mul_B32_mask32_full (bl := (2 * x.lo) % B32) (lo := x.lo) (hi := x.hi) hbl x.hi_lt
  rw [h]
  by_cases hh : 2 ^ 31 ≤ x.hi
  · rw [if_pos hh, if_pos hh]
    rw [← mul_B32_mod (2 * x.lo)]
  · rw [if_neg hh, if_neg hh]

theorem corrWordSq_add (x : Fxr) :
    wordAnd64 (wordSlli64 (raw x) 33) (wordSraiEpi32_31 (raw x)) =
      wordAdd64 (wordAnd64 (wordSlli64 (raw x) 32) (wordSraiEpi32_31 (raw x)))
                (wordAnd64 (wordSlli64 (raw x) 32) (wordSraiEpi32_31 (raw x))) := by
  rw [corrWordSq_eq x, corrWord_eq x x, wordAdd64_def]
  by_cases hh : 2 ^ 31 ≤ x.hi
  · simp only [if_pos hh]
    have heq : 2 * x.lo * B32 = x.lo * B32 + x.lo * B32 := by
      have h2 : 2 * x.lo = x.lo + x.lo := by omega
      rw [h2, Nat.add_mul]
    rw [heq]
  · simp only [if_neg hh]
    simp

def fxrSqrX4Word (a : Nat) : Nat :=
  let ya_hi := wordSrli64 a 32
  let y1 := wordSrli64 (wordMulEpu32 a a) 32
  let y2 := wordMulEpu32 a ya_hi
  let y3 := wordSlli64 (wordMulEpu32 ya_hi ya_hi) 32
  let y4 := wordAdd64 (wordAdd64 y1 (wordAdd64 y2 y2)) y3
  let yna := wordSraiEpi32_31 a
  let c := wordAnd64 (wordSlli64 a 33) yna
  wordSub64 y4 c

theorem wordAdd64_comm (a b : Nat) : wordAdd64 a b = wordAdd64 b a := by
  simp only [wordAdd64_def, Nat.add_comm]

theorem wordAdd64_assoc (a b c : Nat) :
    wordAdd64 (wordAdd64 a b) c = wordAdd64 a (wordAdd64 b c) := by
  simp only [wordAdd64_def]
  rw [Nat.mod_add_mod, Nat.add_mod_mod]
  congr 1
  omega

theorem wordAdd64_four' (a b c d : Nat) :
    wordAdd64 (wordAdd64 a (wordAdd64 b c)) d = (a + b + c + d) % B64 := by
  simp only [wordAdd64_def]
  rw [Nat.add_mod_mod]
  rw [Nat.mod_add_mod]
  congr 1
  omega

theorem fxrSqrX4Word_eq_mul (x : Fxr) :
    fxrSqrX4Word (raw x) = fxrMulX4Word (raw x) (raw x) := by
  unfold fxrSqrX4Word fxrMulX4Word
  dsimp only
  rw [raw_srli32_mul x x, raw_mulEpu32_srli x x, raw_slli32_mul x x,
      raw_srli_mulEpu32 x x, corrWordSq_add x, corrWord_eq x x]
  have hmulcomm : x.hi * x.lo = x.lo * x.hi := Nat.mul_comm x.hi x.lo
  rw [hmulcomm]
  rw [wordAdd64_four', wordAdd64_four]

theorem fxrSqrX4Word_eq_raw (x : Fxr) :
    fxrSqrX4Word (raw x) = raw (fxrSqrLimbs x) := by
  unfold fxrSqrLimbs
  rw [fxrSqrX4Word_eq_mul x, fxrMulX4Word_eq_raw x x]


def regFxrSqrX4 (a : Reg256) : Reg256 := fun i => fxrSqrX4Word (a i)

theorem raw_avx2FxrSqrX4 (x : Vec4) :
    (fun i => raw (avx2FxrSqrX4 x i)) = regFxrSqrX4 (fun i => raw (x i)) := by
  funext i
  exact (fxrSqrX4Word_eq_raw (x i)).symm

theorem raw_avx2FxrSqrX4_word_apply (x : Vec4) (i : Fin 4) :
    raw (avx2FxrSqrX4 x i) = fxrSqrX4Word (raw (x i)) := by
  exact (fxrSqrX4Word_eq_raw (x i)).symm

end FixedPoint
