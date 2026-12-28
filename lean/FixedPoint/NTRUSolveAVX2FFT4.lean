/-
  FixedPoint/NTRUSolveAVX2FFT4.lean

  Semantic lane-level models of the fused eight-word FFT kernels
  `fxp_FFT4` and `fxp_iFFT4` from `kgen_fxp.c` (AVX2 path), together
  with their scalar two-stage tail references.

  The AVX2 kernels are modeled on two four-lane complex vectors
  (`Vec4C = Fin 4 -> Fxc`), matching the C lane permutations
  `_mm256_permute2x128_si256`, `_mm256_unpacklo/hi_epi64`, and
  `_mm256_permute4x64_epi64`.  `fxpFFT4` fuses the last two forward
  scalar stages and `fxpIFFT4` fuses the first two inverse scalar
  stages; both are proved equal to the explicit two-stage scalar
  reference on eight complex lanes.
-/

import FixedPoint.NTRUSolveAVX2FFT
import FixedPoint.NTRUSolveFFTTable

namespace FixedPoint

-- Complex four-lane vector (the AVX2 lane payload of `fxr` re/im).
abbrev Vec4C := Fin 4 → Fxc

def vec4AddC (x y : Vec4C) : Vec4C := fun i => fxcAdd (x i) (y i)

def vec4SubC (x y : Vec4C) : Vec4C := fun i => fxcSub (x i) (y i)

def vec4MulC (x y : Vec4C) : Vec4C := fun i => fxcMul (x i) (y i)

def vec4HalfC (x : Vec4C) : Vec4C := fun i => fxcHalf (x i)

-- `_mm256_permute2x128_si256` with controls 0x20 and 0x31.
def permLo128 (x y : Vec4C) : Vec4C :=
  fun i =>
    match i.val with
    | 0 => x 0
    | 1 => x 1
    | 2 => y 0
    | 3 => y 1
    | _ => x i

def permHi128 (x y : Vec4C) : Vec4C :=
  fun i =>
    match i.val with
    | 0 => x 2
    | 1 => x 3
    | 2 => y 2
    | 3 => y 3
    | _ => y i

-- `_mm256_unpacklo_epi64` and `_mm256_unpackhi_epi64` on 64-bit lanes.
def unpackLo64 (x y : Vec4C) : Vec4C :=
  fun i =>
    if i.val = 0 then x 0
    else if i.val = 1 then y 0
    else if i.val = 2 then x 2
    else y 2

def unpackHi64 (x y : Vec4C) : Vec4C :=
  fun i =>
    if i.val = 0 then x 1
    else if i.val = 1 then y 1
    else if i.val = 2 then x 3
    else y 3

-- `_mm256_permute4x64_epi64` with control 0xD8 ([0,2,1,3]).
def perm4x64D8 (x : Vec4C) : Vec4C :=
  fun i =>
    match i.val with
    | 0 => x 0
    | 1 => x 2
    | 2 => x 1
    | 3 => x 3
    | _ => x i

def low4C (a : Fin 8 → Fxc) : Vec4C :=
  fun i =>
    match i.val with
    | 0 => a 0
    | 1 => a 1
    | 2 => a 2
    | 3 => a 3
    | _ => a 0

def high4C (a : Fin 8 → Fxc) : Vec4C :=
  fun i =>
    match i.val with
    | 0 => a 4
    | 1 => a 5
    | 2 => a 6
    | 3 => a 7
    | _ => a 4

def pack8C (a0 a1 : Vec4C) : Fin 8 → Fxc :=
  fun i =>
    match i.val with
    | 0 => a0 0
    | 1 => a0 1
    | 2 => a0 2
    | 3 => a0 3
    | 4 => a1 0
    | 5 => a1 1
    | 6 => a1 2
    | 7 => a1 3
    | _ => a0 0

-- Semantic model of `fxp_FFT4` (`kgen_fxp.c` lines 1153-1235).
def fxpFFT4 (a : Fin 8 → Fxc) (k : Nat) : Fin 8 → Fxc :=
  let a0 := low4C a
  let a1 := high4C a
  let yt0 := permLo128 a0 a1
  let yt1 := permHi128 a0 a1
  let yg0 : Vec4C := fun i =>
    match i.val with
    | 0 => gmAt k
    | 1 => gmAt k
    | 2 => gmAt (k + 1)
    | 3 => gmAt (k + 1)
    | _ => gmAt k
  let yt1' := vec4MulC yt1 yg0
  let yv0 := vec4AddC yt0 yt1'
  let yv1 := vec4SubC yt0 yt1'
  let zt0 := unpackLo64 yv0 yv1
  let zt1 := unpackHi64 yv0 yv1
  let yg1 : Vec4C := fun i => gmAt (2 * k + i.val)
  let zt1' := vec4MulC zt1 yg1
  let zv0 := vec4AddC zt0 zt1'
  let zv1 := vec4SubC zt0 zt1'
  let wt0 := unpackLo64 zv0 zv1
  let wt1 := unpackHi64 zv0 zv1
  pack8C (permLo128 wt0 wt1) (permHi128 wt0 wt1)

-- Semantic model of `fxp_iFFT4` (`kgen_fxp.c` lines 1382-1465).
def fxpIFFT4 (a : Fin 8 → Fxc) (k : Nat) : Fin 8 → Fxc :=
  let a0 := low4C a
  let a1 := high4C a
  let yt0 := unpackLo64 a0 a1
  let yt1 := unpackHi64 a0 a1
  let yg1 : Vec4C := fun i =>
    match i.val with
    | 0 => fxcConj (gmAt (2 * k))
    | 1 => fxcConj (gmAt (2 * k + 2))
    | 2 => fxcConj (gmAt (2 * k + 1))
    | 3 => fxcConj (gmAt (2 * k + 3))
    | _ => fxcConj (gmAt (2 * k))
  let yv0 := vec4HalfC (vec4AddC yt0 yt1)
  let yv1 := vec4MulC (vec4HalfC (vec4SubC yt0 yt1)) yg1
  let zt0 := permLo128 yv0 yv1
  let zt1 := permHi128 yv0 yv1
  let yg0 : Vec4C := fun i =>
    match i.val with
    | 0 => fxcConj (gmAt k)
    | 1 => fxcConj (gmAt (k + 1))
    | 2 => fxcConj (gmAt k)
    | 3 => fxcConj (gmAt (k + 1))
    | _ => fxcConj (gmAt k)
  let zv0 := vec4HalfC (vec4AddC zt0 zt1)
  let zv1 := vec4MulC (vec4HalfC (vec4SubC zt0 zt1)) yg0
  let wt0 := unpackLo64 zv0 zv1
  let wt1 := unpackHi64 zv0 zv1
  pack8C (perm4x64D8 wt0) (perm4x64D8 wt1)

-- Scalar two-stage forward tail (last two forward DIT levels on 8 lanes).
def scalarFFT4StageA (a : Fin 8 → Fxc) (k : Nat) : Fin 8 → Fxc :=
  fun i =>
    match i.val with
    | 0 => fxcAdd (a 0) (fxcMul (a 2) (gmAt k))
    | 1 => fxcAdd (a 1) (fxcMul (a 3) (gmAt k))
    | 2 => fxcSub (a 0) (fxcMul (a 2) (gmAt k))
    | 3 => fxcSub (a 1) (fxcMul (a 3) (gmAt k))
    | 4 => fxcAdd (a 4) (fxcMul (a 6) (gmAt (k + 1)))
    | 5 => fxcAdd (a 5) (fxcMul (a 7) (gmAt (k + 1)))
    | 6 => fxcSub (a 4) (fxcMul (a 6) (gmAt (k + 1)))
    | 7 => fxcSub (a 5) (fxcMul (a 7) (gmAt (k + 1)))
    | _ => a i

def scalarFFT4StageB (b : Fin 8 → Fxc) (k : Nat) : Fin 8 → Fxc :=
  fun i =>
    match i.val with
    | 0 => fxcAdd (b 0) (fxcMul (b 1) (gmAt (2 * k)))
    | 1 => fxcSub (b 0) (fxcMul (b 1) (gmAt (2 * k)))
    | 2 => fxcAdd (b 2) (fxcMul (b 3) (gmAt (2 * k + 1)))
    | 3 => fxcSub (b 2) (fxcMul (b 3) (gmAt (2 * k + 1)))
    | 4 => fxcAdd (b 4) (fxcMul (b 5) (gmAt (2 * k + 2)))
    | 5 => fxcSub (b 4) (fxcMul (b 5) (gmAt (2 * k + 2)))
    | 6 => fxcAdd (b 6) (fxcMul (b 7) (gmAt (2 * k + 3)))
    | 7 => fxcSub (b 6) (fxcMul (b 7) (gmAt (2 * k + 3)))
    | _ => b i

def scalarFFT4Tail (a : Fin 8 → Fxc) (k : Nat) : Fin 8 → Fxc :=
  scalarFFT4StageB (scalarFFT4StageA a k) k

-- Scalar two-stage inverse tail (first two inverse DIF levels on 8 lanes).
def scalarIFFT4StageA (a : Fin 8 → Fxc) (k : Nat) : Fin 8 → Fxc :=
  fun i =>
    match i.val with
    | 0 => fxcHalf (fxcAdd (a 0) (a 1))
    | 1 => fxcMul (fxcHalf (fxcSub (a 0) (a 1))) (fxcConj (gmAt (2 * k)))
    | 2 => fxcHalf (fxcAdd (a 2) (a 3))
    | 3 => fxcMul (fxcHalf (fxcSub (a 2) (a 3))) (fxcConj (gmAt (2 * k + 1)))
    | 4 => fxcHalf (fxcAdd (a 4) (a 5))
    | 5 => fxcMul (fxcHalf (fxcSub (a 4) (a 5))) (fxcConj (gmAt (2 * k + 2)))
    | 6 => fxcHalf (fxcAdd (a 6) (a 7))
    | 7 => fxcMul (fxcHalf (fxcSub (a 6) (a 7))) (fxcConj (gmAt (2 * k + 3)))
    | _ => a i

def scalarIFFT4StageB (b : Fin 8 → Fxc) (k : Nat) : Fin 8 → Fxc :=
  fun i =>
    match i.val with
    | 0 => fxcHalf (fxcAdd (b 0) (b 2))
    | 1 => fxcHalf (fxcAdd (b 1) (b 3))
    | 2 => fxcMul (fxcHalf (fxcSub (b 0) (b 2))) (fxcConj (gmAt k))
    | 3 => fxcMul (fxcHalf (fxcSub (b 1) (b 3))) (fxcConj (gmAt k))
    | 4 => fxcHalf (fxcAdd (b 4) (b 6))
    | 5 => fxcHalf (fxcAdd (b 5) (b 7))
    | 6 => fxcMul (fxcHalf (fxcSub (b 4) (b 6))) (fxcConj (gmAt (k + 1)))
    | 7 => fxcMul (fxcHalf (fxcSub (b 5) (b 7))) (fxcConj (gmAt (k + 1)))
    | _ => b i

def scalarIFFT4Tail (a : Fin 8 → Fxc) (k : Nat) : Fin 8 → Fxc :=
  scalarIFFT4StageB (scalarIFFT4StageA a k) k

-- Commutativity of the limb complex multiply, needed to compare the
-- vector twiddle orientation `y * s` with scalar butterflies `s * y`.
theorem fxrAdd_comm (x y : Fxr) : fxrAdd x y = fxrAdd y x := by
  unfold fxrAdd
  rw [Nat.add_comm]

theorem fxrMulTerms_comm (x y : Fxr) : fxrMulTerms x y = fxrMulTerms y x := by
  unfold fxrMulTerms hiSigned
  grind

theorem fxrMulLimbs_comm (x y : Fxr) :
    fxrMulLimbs x y = fxrMulLimbs y x := by
  unfold fxrMulLimbs
  rw [fxrMulTerms_comm]

theorem fxcMul_comm (x y : Fxc) : fxcMul x y = fxcMul y x := by
  unfold fxcMul
  dsimp only
  rw [fxrMulLimbs_comm y.re x.re, fxrMulLimbs_comm y.im x.im,
    fxrMulLimbs_comm (fxrAdd y.re y.im) (fxrAdd x.re x.im)]

theorem fin8_split (i : Fin 8) :
    i = ⟨0, by decide⟩ ∨ i = ⟨1, by decide⟩ ∨ i = ⟨2, by decide⟩ ∨
    i = ⟨3, by decide⟩ ∨ i = ⟨4, by decide⟩ ∨ i = ⟨5, by decide⟩ ∨
    i = ⟨6, by decide⟩ ∨ i = ⟨7, by decide⟩ := by
  have hi := i.isLt
  have h : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨
      i.val = 4 ∨ i.val = 5 ∨ i.val = 6 ∨ i.val = 7 := by omega
  rcases h with h | h | h | h | h | h | h | h
  · left; exact Fin.ext h
  · right; left; exact Fin.ext h
  · right; right; left; exact Fin.ext h
  · right; right; right; left; exact Fin.ext h
  · right; right; right; right; left; exact Fin.ext h
  · right; right; right; right; right; left; exact Fin.ext h
  · right; right; right; right; right; right; left; exact Fin.ext h
  · right; right; right; right; right; right; right; exact Fin.ext h

theorem fin4_split (i : Fin 4) :
    i = ⟨0, by decide⟩ ∨ i = ⟨1, by decide⟩ ∨
    i = ⟨2, by decide⟩ ∨ i = ⟨3, by decide⟩ := by
  have hi := i.isLt
  have h : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by omega
  rcases h with h | h | h | h
  · left; exact Fin.ext h
  · right; left; exact Fin.ext h
  · right; right; left; exact Fin.ext h
  · right; right; right; exact Fin.ext h

@[simp] theorem fin4_val_three : (3 : Fin 4).val = 3 := by decide
@[simp] theorem fin8_val_three : (3 : Fin 8).val = 3 := by decide
@[simp] theorem fin8_val_four : (4 : Fin 8).val = 4 := by decide
@[simp] theorem fin8_val_five : (5 : Fin 8).val = 5 := by decide
@[simp] theorem fin8_val_six : (6 : Fin 8).val = 6 := by decide
@[simp] theorem fin8_val_seven : (7 : Fin 8).val = 7 := by decide

theorem fxpFFT4_eq_scalar (a : Fin 8 → Fxc) (k : Nat) :
    fxpFFT4 a k = scalarFFT4Tail a k := by
  funext i
  rcases fin8_split i with h | h | h | h | h | h | h | h <;>
    rw [h] <;>
    simp [fxpFFT4, scalarFFT4Tail, scalarFFT4StageA, scalarFFT4StageB,
      low4C, high4C, pack8C, permLo128, permHi128, unpackLo64, unpackHi64,
      vec4MulC, vec4AddC, vec4SubC]

theorem fxpIFFT4_eq_scalar (a : Fin 8 → Fxc) (k : Nat) :
    fxpIFFT4 a k = scalarIFFT4Tail a k := by
  funext i
  rcases fin8_split i with h | h | h | h | h | h | h | h <;>
    rw [h] <;>
    simp [fxpIFFT4, scalarIFFT4Tail, scalarIFFT4StageA, scalarIFFT4StageB,
      low4C, high4C, pack8C, permLo128, permHi128, unpackLo64, unpackHi64,
      perm4x64D8, vec4MulC, vec4AddC, vec4SubC, vec4HalfC]

end FixedPoint
