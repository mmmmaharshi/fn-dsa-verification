/-
  FixedPoint/NTRUSolveAVX2FxcMul.lean

  Register-level word model for `fxc_mul_x4` (kgen_inner.h), built from the
  register multiply/add/sub sequences.  Proves raw-lane equalities with the
  semantic `avx2FxcMulX4` for both real and imaginary registers.
-/

import FixedPoint.NTRUSolveAVX2Sqr

namespace FixedPoint


theorem raw_fxrAdd (x y : Fxr) : raw (fxrAdd x y) = wordAdd64 (raw x) (raw y) := by
  unfold fxrAdd wordAdd64
  rw [raw_fxrOfNat]

theorem raw_fxrSub (x y : Fxr) : raw (fxrSub x y) = wordSub64 (raw x) (raw y) := by
  unfold fxrSub wordSub64
  rw [raw_fxrOfNat]

def fxcMulX4Reg (are aim bre bim : Reg256) : Reg256 × Reg256 :=
  let y0 := regFxrMulX4 are bre
  let y1 := regFxrMulX4 aim bim
  let y2 := regFxrMulX4 (regAddEpi64 are aim) (regAddEpi64 bre bim)
  (regSubEpi64 y0 y1, regSubEpi64 y2 (regAddEpi64 y0 y1))

theorem raw_avx2FxcMulX4_re (are aim bre bim : Vec4) (i : Fin 4) :
    raw ((avx2FxcMulX4 are aim bre bim).1 i) =
      (fxcMulX4Reg (fun j => raw (are j)) (fun j => raw (aim j))
        (fun j => raw (bre j)) (fun j => raw (bim j))).1 i := by
  simp only [avx2FxcMulX4, fxcMulX4Reg, avx2FxrSubX4, avx2FxrAddX4, avx2FxrMulX4,
    regFxrMulX4, regAddEpi64, regSubEpi64, raw_fxrAdd, raw_fxrSub,
    raw_avx2FxrMulX4_apply]
  rw [← fxrMulX4Word_eq_raw (are i) (bre i), ← fxrMulX4Word_eq_raw (aim i) (bim i)]


theorem raw_avx2FxcMulX4_im (are aim bre bim : Vec4) (i : Fin 4) :
    raw ((avx2FxcMulX4 are aim bre bim).2 i) =
      (fxcMulX4Reg (fun j => raw (are j)) (fun j => raw (aim j))
        (fun j => raw (bre j)) (fun j => raw (bim j))).2 i := by
  simp only [avx2FxcMulX4, fxcMulX4Reg, avx2FxrSubX4, avx2FxrAddX4, avx2FxrMulX4,
    regFxrMulX4, regAddEpi64, regSubEpi64, raw_fxrAdd, raw_fxrSub,
    raw_avx2FxrMulX4_apply]
  rw [← fxrMulX4Word_eq_raw (are i) (bre i), ← fxrMulX4Word_eq_raw (aim i) (bim i)]
  rw [← fxrMulX4Word_eq_raw (fxrAdd (are i) (aim i)) (fxrAdd (bre i) (bim i))]
  rw [raw_fxrAdd (are i) (aim i), raw_fxrAdd (bre i) (bim i)]

end FixedPoint
