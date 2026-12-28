/-
  FixedPoint/NTRUSolveAVX2Reg.lean

  Register-level 256-bit word model for the AVX2 lane-permutation and
  add/sub intrinsics used by the fused FFT kernels and the FFT block
  loops.  A register is four 64-bit words (`Reg256 = Fin 4 -> Nat`);
  the models use wrapping 64-bit arithmetic and the exact lane wiring of
  `_mm256_permute2x128_si256` (controls 0x20 and 0x31),
  `_mm256_unpacklo_epi64`, `_mm256_unpackhi_epi64`, and
  `_mm256_permute4x64_epi64` (control 0xD8).

  For complex four-lane payloads the raw-word views of the register
  permutations and add/sub match the semantic lane operations
  `permLo128`, `permHi128`, `unpackLo64`, `unpackHi64`, `perm4x64D8`,
  `vec4AddC`, and `vec4SubC` from `NTRUSolveAVX2FFT4.lean` /
  `NTRUSolveAVX2FFT.lean` pointwise.  Accumulator/compare/shift and
  multiply intrinsics remain outside this module.
-/

import FixedPoint.NTRUSolveAVX2FFT4

namespace FixedPoint

abbrev Reg256 := Fin 4 → Nat

def wordAdd64 (a b : Nat) : Nat := (a + b) % B64

def wordSub64 (a b : Nat) : Nat := (a + B64 - b) % B64

def regAddEpi64 (a b : Reg256) : Reg256 :=
  fun i => wordAdd64 (a i) (b i)

def regSubEpi64 (a b : Reg256) : Reg256 :=
  fun i => wordSub64 (a i) (b i)

-- `_mm256_permute2x128_si256` with controls 0x20 and 0x31.
def regPermute2x128_20 (a b : Reg256) : Reg256 :=
  fun i =>
    match i.val with
    | 0 => a 0
    | 1 => a 1
    | 2 => b 0
    | 3 => b 1
    | _ => a 0

def regPermute2x128_31 (a b : Reg256) : Reg256 :=
  fun i =>
    match i.val with
    | 0 => a 2
    | 1 => a 3
    | 2 => b 2
    | 3 => b 3
    | _ => a 2

-- Per-128-bit-lane 64-bit interleave.
def regUnpackLoEpi64 (a b : Reg256) : Reg256 :=
  fun i =>
    match i.val with
    | 0 => a 0
    | 1 => b 0
    | 2 => a 2
    | 3 => b 2
    | _ => a 0

def regUnpackHiEpi64 (a b : Reg256) : Reg256 :=
  fun i =>
    match i.val with
    | 0 => a 1
    | 1 => b 1
    | 2 => a 3
    | 3 => b 3
    | _ => a 1

-- `_mm256_permute4x64_epi64` with control 0xD8: lanes [0, 2, 1, 3].
def regPermute4x64D8 (a : Reg256) : Reg256 :=
  fun i =>
    match i.val with
    | 0 => a 0
    | 1 => a 2
    | 2 => a 1
    | 3 => a 3
    | _ => a 0

def reRaw (x : Vec4C) : Reg256 := fun i => raw (x i).re

def imRaw (x : Vec4C) : Reg256 := fun i => raw (x i).im

theorem raw_vec4AddC_re (x y : Vec4C) (i : Fin 4) :
    raw ((vec4AddC x y i).re) = regAddEpi64 (reRaw x) (reRaw y) i := by
  simp [vec4AddC, reRaw, regAddEpi64, wordAdd64, fxcAdd, fxrAdd,
    raw_fxrOfNat]

theorem raw_vec4AddC_im (x y : Vec4C) (i : Fin 4) :
    raw ((vec4AddC x y i).im) = regAddEpi64 (imRaw x) (imRaw y) i := by
  simp [vec4AddC, imRaw, regAddEpi64, wordAdd64, fxcAdd, fxrAdd,
    raw_fxrOfNat]

theorem raw_vec4SubC_re (x y : Vec4C) (i : Fin 4) :
    raw ((vec4SubC x y i).re) = regSubEpi64 (reRaw x) (reRaw y) i := by
  simp [vec4SubC, reRaw, regSubEpi64, wordSub64, fxcSub, fxrSub,
    raw_fxrOfNat]

theorem raw_vec4SubC_im (x y : Vec4C) (i : Fin 4) :
    raw ((vec4SubC x y i).im) = regSubEpi64 (imRaw x) (imRaw y) i := by
  simp [vec4SubC, imRaw, regSubEpi64, wordSub64, fxcSub, fxrSub,
    raw_fxrOfNat]

theorem raw_permLo128_re (x y : Vec4C) (i : Fin 4) :
    raw ((permLo128 x y i).re) =
      regPermute2x128_20 (reRaw x) (reRaw y) i := by
  rcases fin4_split i with h | h | h | h <;> rw [h] <;>
    simp [permLo128, reRaw, regPermute2x128_20]

theorem raw_permLo128_im (x y : Vec4C) (i : Fin 4) :
    raw ((permLo128 x y i).im) =
      regPermute2x128_20 (imRaw x) (imRaw y) i := by
  rcases fin4_split i with h | h | h | h <;> rw [h] <;>
    simp [permLo128, imRaw, regPermute2x128_20]

theorem raw_permHi128_re (x y : Vec4C) (i : Fin 4) :
    raw ((permHi128 x y i).re) =
      regPermute2x128_31 (reRaw x) (reRaw y) i := by
  rcases fin4_split i with h | h | h | h <;> rw [h] <;>
    simp [permHi128, reRaw, regPermute2x128_31]

theorem raw_permHi128_im (x y : Vec4C) (i : Fin 4) :
    raw ((permHi128 x y i).im) =
      regPermute2x128_31 (imRaw x) (imRaw y) i := by
  rcases fin4_split i with h | h | h | h <;> rw [h] <;>
    simp [permHi128, imRaw, regPermute2x128_31]

theorem raw_unpackLo64_re (x y : Vec4C) (i : Fin 4) :
    raw ((unpackLo64 x y i).re) =
      regUnpackLoEpi64 (reRaw x) (reRaw y) i := by
  rcases fin4_split i with h | h | h | h <;> rw [h] <;>
    simp [unpackLo64, reRaw, regUnpackLoEpi64]

theorem raw_unpackLo64_im (x y : Vec4C) (i : Fin 4) :
    raw ((unpackLo64 x y i).im) =
      regUnpackLoEpi64 (imRaw x) (imRaw y) i := by
  rcases fin4_split i with h | h | h | h <;> rw [h] <;>
    simp [unpackLo64, imRaw, regUnpackLoEpi64]

theorem raw_unpackHi64_re (x y : Vec4C) (i : Fin 4) :
    raw ((unpackHi64 x y i).re) =
      regUnpackHiEpi64 (reRaw x) (reRaw y) i := by
  rcases fin4_split i with h | h | h | h <;> rw [h] <;>
    simp [unpackHi64, reRaw, regUnpackHiEpi64]

theorem raw_unpackHi64_im (x y : Vec4C) (i : Fin 4) :
    raw ((unpackHi64 x y i).im) =
      regUnpackHiEpi64 (imRaw x) (imRaw y) i := by
  rcases fin4_split i with h | h | h | h <;> rw [h] <;>
    simp [unpackHi64, imRaw, regUnpackHiEpi64]

theorem raw_perm4x64D8_re (x : Vec4C) (i : Fin 4) :
    raw ((perm4x64D8 x i).re) = regPermute4x64D8 (reRaw x) i := by
  rcases fin4_split i with h | h | h | h <;> rw [h] <;>
    simp [perm4x64D8, reRaw, regPermute4x64D8]

theorem raw_perm4x64D8_im (x : Vec4C) (i : Fin 4) :
    raw ((perm4x64D8 x i).im) = regPermute4x64D8 (imRaw x) i := by
  rcases fin4_split i with h | h | h | h <;> rw [h] <;>
    simp [perm4x64D8, imRaw, regPermute4x64D8]

end FixedPoint
