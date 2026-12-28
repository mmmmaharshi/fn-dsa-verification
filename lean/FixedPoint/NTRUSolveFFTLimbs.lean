/-
  FixedPoint/NTRUSolveFFTLimbs.lean

  Fused fixed-point FFT butterfly arrays on two-limb `fxr` values from
  `fpr/fxp32.64` / `kgen_fxp.c` (`vect_FFT`, `vect_iFFT`,
  `vect_div_selfadj_fft`).

  * `fxrOfSigned` re-encodes a signed 64-bit raw value into `Fxr` limbs;
    `fxrHalf` models `fxr_div2e(_, 1)`.
  * `Fxc`, `fxcAdd`, `fxcSub`, `fxcHalf`, `fxcMul` (Karatsuba 3-multiply),
    `fxcConj`, and the fused forward/inverse butterflies implement the
    actual C operations with limb `fxr_mul`.
  * `FFTArr m d = Fin m -> Fin 2 -> BitIdx d -> Fxc`, `fftStageForward` /
    `fftStageInverse`, `reshapeFFT`, and `runFFTForward` / `runFFTInverse`
    model the full iterative forward and inverse FFT schedules, with the
    same `m -> 2*m`, `d -> d-1` block reshape as `vect_FFT`/`vect_iFFT`.
  * `fxrDivFxr`, `vectDivSelfadj`, and the round theorems connect the
    frequency-domain division and final component rounding to the inner
    quotient array path `innerFxrRoundDivArray`.
-/

import FixedPoint.NTRUSolveFxrMulDiv

namespace FixedPoint

-- Signed raw re-encoding into two-limb `Fxr`.
def fxrOfSigned (z : Int) : Fxr :=
  fxrOfNat (Int.toNat (z % (B64 : Int)))

theorem signedRaw_fxrOfSigned {z : Int}
    (hzlo : -(2 ^ 63 : Int) ≤ z) (hzhi : z < (2 ^ 63 : Int)) :
    signedRaw (fxrOfSigned z) = z := by
  apply signedRaw_eq_of_dvd hzlo hzhi
  unfold fxrOfSigned
  rw [raw_fxrOfNat, Nat.mod_eq_of_lt (zMod_lt z)]
  exact zMod_sub_cong z

theorem signedRaw_bounds (x : Fxr) :
    -(2 ^ 63 : Int) ≤ signedRaw x ∧ signedRaw x < (2 ^ 63 : Int) := by
  have hraw := raw_lt x
  have h64 : (B64 : Int) = 18446744073709551616 := by decide
  have h63 : (2 ^ 63 : Int) = 9223372036854775808 := by decide
  unfold signedRaw
  rw [h63]
  by_cases h : raw x < 9223372036854775808
  · rw [if_pos h]; omega
  · rw [if_neg h]; omega

-- `fxr_div2e(x, 1)`: add 1 and arithmetic-shift right by 1.
def fxrHalf (x : Fxr) : Fxr :=
  fxrOfSigned (Int.fdiv (signedRaw x + 1) 2)

theorem signedRaw_fxrHalf (x : Fxr) :
    signedRaw (fxrHalf x) = Int.fdiv (signedRaw x + 1) 2 := by
  apply signedRaw_fxrOfSigned
  · have hb := signedRaw_bounds x
    have hdec := Int.fdiv_mul_add_fmod (signedRaw x + 1) 2
    have hr0 : 0 ≤ Int.fmod (signedRaw x + 1) 2 :=
      Int.fmod_nonneg_of_pos _ (by decide)
    have hrlt : Int.fmod (signedRaw x + 1) 2 < 2 :=
      Int.fmod_lt_of_pos _ (by decide)
    omega
  · have hb := signedRaw_bounds x
    have hdec := Int.fdiv_mul_add_fmod (signedRaw x + 1) 2
    have hr0 : 0 ≤ Int.fmod (signedRaw x + 1) 2 :=
      Int.fmod_nonneg_of_pos _ (by decide)
    have hrlt : Int.fmod (signedRaw x + 1) 2 < 2 :=
      Int.fmod_lt_of_pos _ (by decide)
    omega

structure Fxc where
  re : Fxr
  im : Fxr

def fxcAdd (x y : Fxc) : Fxc :=
  ⟨fxrAdd x.re y.re, fxrAdd x.im y.im⟩

def fxcSub (x y : Fxc) : Fxc :=
  ⟨fxrSub x.re y.re, fxrSub x.im y.im⟩

def fxcHalf (x : Fxc) : Fxc :=
  ⟨fxrHalf x.re, fxrHalf x.im⟩

def fxcConj (x : Fxc) : Fxc :=
  ⟨x.re, fxrNeg x.im⟩

-- Karatsuba complex multiply exactly as in `kgen_inner.h`.
def fxcMul (x y : Fxc) : Fxc :=
  let z0 := fxrMulLimbs x.re y.re
  let z1 := fxrMulLimbs x.im y.im
  let z2 := fxrMulLimbs (fxrAdd x.re x.im) (fxrAdd y.re y.im)
  ⟨fxrSub z0 z1, fxrSub z2 (fxrAdd z0 z1)⟩

-- Fused forward and inverse butterflies (`vect_FFT` / `vect_iFFT`).
def fftButterflyForward (s x y : Fxc) : Fxc × Fxc :=
  let y' := fxcMul s y
  (fxcAdd x y', fxcSub x y')

def fftButterflyInverse (s x y : Fxc) : Fxc × Fxc :=
  let z1 := fxcHalf (fxcAdd x y)
  let z2 := fxcMul s (fxcHalf (fxcSub x y))
  (z1, z2)

-- Binary offset-digit trees and the block/quarter array view for FFT.
def BitIdx : Nat → Type
  | 0 => Unit
  | d + 1 => Fin 2 × BitIdx d

abbrev FFTArr (m d : Nat) := Fin m → Fin 2 → BitIdx d → Fxc

def fftStageForward {m d : Nat} (tw : Fin m → Fxc)
    (a : FFTArr m d) : FFTArr m d :=
  fun i b r =>
    let pair := fftButterflyForward (tw i) (a i (0 : Fin 2) r) (a i (1 : Fin 2) r)
    if b = (0 : Fin 2) then pair.1 else pair.2

def fftStageInverse {m d : Nat} (tw : Fin m → Fxc)
    (a : FFTArr m d) : FFTArr m d :=
  fun i b r =>
    let pair := fftButterflyInverse (tw i) (a i (0 : Fin 2) r) (a i (1 : Fin 2) r)
    if b = (0 : Fin 2) then pair.1 else pair.2

def reshapeFFT {m d : Nat} (a : FFTArr m (d + 1)) : FFTArr (2 * m) d :=
  fun i' b r =>
    let oldBlock : Fin m :=
      ⟨i'.val / 2, by
        have hi : i'.val < 2 * m := i'.isLt
        exact Nat.div_lt_of_lt_mul hi⟩
    let oldHalf : Fin 2 := ⟨i'.val % 2, Nat.mod_lt _ (by decide)⟩
    a oldBlock oldHalf (b, r)

def castFFTArr {m m' d : Nat} (hm : m = m') (a : FFTArr m d) : FFTArr m' d :=
  hm ▸ a

theorem mul2_pow2_succ (m d : Nat) :
    (2 * m) * 2 ^ d = m * 2 ^ (d + 1) := by
  rw [Nat.pow_succ]
  calc
    (2 * m) * 2 ^ d = 2 * (m * 2 ^ d) := by rw [Nat.mul_assoc]
    _ = (m * 2 ^ d) * 2 := by rw [Nat.mul_comm 2 (m * 2 ^ d)]
    _ = m * (2 ^ d * 2) := by rw [Nat.mul_assoc]

def runFFTForward (tw : (m d : Nat) → Fin m → Fxc) :
    (m d : Nat) → FFTArr m d → FFTArr (m * 2 ^ d) 0
  | m, 0, a =>
      castFFTArr (by rw [Nat.pow_zero, Nat.mul_one])
        (fftStageForward (tw m 0) a)
  | m, d + 1, a =>
      let a1 := fftStageForward (tw m (d + 1)) a
      let a2 := reshapeFFT a1
      castFFTArr (mul2_pow2_succ m d) (runFFTForward tw (2 * m) d a2)

def runFFTInverse (tw : (m d : Nat) → Fin m → Fxc) :
    (m d : Nat) → FFTArr m d → FFTArr (m * 2 ^ d) 0
  | m, 0, a =>
      castFFTArr (by rw [Nat.pow_zero, Nat.mul_one])
        (fftStageInverse (tw m 0) a)
  | m, d + 1, a =>
      let a1 := fftStageInverse (tw m (d + 1)) a
      let a2 := reshapeFFT a1
      castFFTArr (mul2_pow2_succ m d) (runFFTInverse tw (2 * m) d a2)

-- Component-wise `fxr_div` model used by `vect_div_selfadj_fft`.
def fxrDivFxr (x y : Fxr) : Fxr :=
  fxrOfSigned (innerFxrDivModel (signedRaw x) (signedRaw y))

def vectDivSelfadj {hn : Nat} (a : Fin hn → Fxc) (b : Fin hn → Fxr) :
    Fin hn → Fxc :=
  fun i => ⟨fxrDivFxr (a i).re (b i), fxrDivFxr (a i).im (b i)⟩

def fxcReInts {hn : Nat} (a : Fin hn → Fxc) : Fin hn → Int :=
  fun i => signedRaw (a i).re

def fxcImInts {hn : Nat} (a : Fin hn → Fxc) : Fin hn → Int :=
  fun i => signedRaw (a i).im

def fxcRoundReal {hn : Nat} (a : Fin hn → Fxc) : Fin hn → Int :=
  fun i => fxrRoundLimbs (a i).re

def fxcRoundImag {hn : Nat} (a : Fin hn → Fxc) : Fin hn → Int :=
  fun i => fxrRoundLimbs (a i).im

theorem fxrDivFxr_signedRaw (x y : Fxr)
    (hlo : -(2 ^ 63 : Int) ≤ innerFxrDivModel (signedRaw x) (signedRaw y))
    (hhi : innerFxrDivModel (signedRaw x) (signedRaw y) < (2 ^ 63 : Int)) :
    signedRaw (fxrDivFxr x y) = innerFxrDivModel (signedRaw x) (signedRaw y) :=
  signedRaw_fxrOfSigned hlo hhi

theorem fxcRoundReal_div_eq_innerRoundDiv {hn : Nat}
    (a : Fin hn → Fxc) (b : Fin hn → Fxr) (i : Fin hn)
    (hlo : -(2 ^ 63 : Int) ≤
      innerFxrDivModel (signedRaw (a i).re) (signedRaw (b i)))
    (hhi : innerFxrDivModel (signedRaw (a i).re) (signedRaw (b i)) < (2 ^ 63 : Int))
    (hrlo : -(2 ^ 63 : Int) ≤
      innerFxrDivModel (signedRaw (a i).re) (signedRaw (b i)) + 2147483648)
    (hrhi : innerFxrDivModel (signedRaw (a i).re) (signedRaw (b i)) + 2147483648 <
      (2 ^ 63 : Int)) :
    fxcRoundReal (vectDivSelfadj a b) i =
      innerFxrRoundDivArray (fxcReInts a) (fun k => signedRaw (b k)) i := by
  unfold fxcRoundReal vectDivSelfadj innerFxrRoundDivArray fxcReInts
  dsimp only
  have hsig := fxrDivFxr_signedRaw (a i).re (b i) hlo hhi
  have hrlo' : -(2 ^ 63 : Int) ≤
      signedRaw (fxrDivFxr (a i).re (b i)) + 2147483648 := by
    rw [hsig]; exact hrlo
  have hrhi' : signedRaw (fxrDivFxr (a i).re (b i)) + 2147483648 <
      (2 ^ 63 : Int) := by
    rw [hsig]; exact hrhi
  rw [fxrRoundLimbs_eq_model (fxrDivFxr (a i).re (b i)) hrlo' hrhi', hsig]

theorem fxcRoundImag_div_eq_innerRoundDiv {hn : Nat}
    (a : Fin hn → Fxc) (b : Fin hn → Fxr) (i : Fin hn)
    (hlo : -(2 ^ 63 : Int) ≤
      innerFxrDivModel (signedRaw (a i).im) (signedRaw (b i)))
    (hhi : innerFxrDivModel (signedRaw (a i).im) (signedRaw (b i)) < (2 ^ 63 : Int))
    (hrlo : -(2 ^ 63 : Int) ≤
      innerFxrDivModel (signedRaw (a i).im) (signedRaw (b i)) + 2147483648)
    (hrhi : innerFxrDivModel (signedRaw (a i).im) (signedRaw (b i)) + 2147483648 <
      (2 ^ 63 : Int)) :
    fxcRoundImag (vectDivSelfadj a b) i =
      innerFxrRoundDivArray (fxcImInts a) (fun k => signedRaw (b k)) i := by
  unfold fxcRoundImag vectDivSelfadj innerFxrRoundDivArray fxcImInts
  dsimp only
  have hsig := fxrDivFxr_signedRaw (a i).im (b i) hlo hhi
  have hrlo' : -(2 ^ 63 : Int) ≤
      signedRaw (fxrDivFxr (a i).im (b i)) + 2147483648 := by
    rw [hsig]; exact hrlo
  have hrhi' : signedRaw (fxrDivFxr (a i).im (b i)) + 2147483648 <
      (2 ^ 63 : Int) := by
    rw [hsig]; exact hrhi
  rw [fxrRoundLimbs_eq_model (fxrDivFxr (a i).im (b i)) hrlo' hrhi', hsig]

end FixedPoint
