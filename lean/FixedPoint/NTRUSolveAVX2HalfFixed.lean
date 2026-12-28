/-
  FixedPoint/NTRUSolveAVX2HalfFixed.lean

  Corrected executable word model for `fxr_half_x4`.  The original
  unsigned add-then-signed-shift sequence differs from native `fxrHalf`
  only at raw value `0x7fffffffffffffff`; this model computes the signed
  `(signedRaw + 1) / 2` representative directly, matching `fxrHalf` for
  every raw value with no boundary exception, and agrees with the original
  word sequence away from the boundary.
-/

import FixedPoint.NTRUSolveAVX2Half

namespace FixedPoint

def fxrHalfX4WordFixed (a : Nat) : Nat :=
  ((Int.fdiv (signedRawOf a + 1) 2 % (B64 : Int)).toNat)

theorem fxrHalfX4WordFixed_eq_raw (x : Fxr) :
    fxrHalfX4WordFixed (raw x) = raw (fxrHalf x) := by
  unfold fxrHalfX4WordFixed
  exact (raw_fxrHalf_eq x).symm

theorem fxrHalfX4WordFixed_eq_word (a : Nat) (ha : a < B64)
    (hbd : a ≠ 9223372036854775807) :
    fxrHalfX4WordFixed a = fxrHalfX4Word a := by
  rw [fxrHalfX4Word_eq_raw a ha hbd, raw_fxrHalf_fxrOfNat a ha]
  unfold fxrHalfX4WordFixed
  rfl

theorem fxrHalfX4WordFixed_boundary :
    fxrHalfX4WordFixed 9223372036854775807 = 4611686018427387904 := by
  native_decide

theorem fxrHalfX4Word_boundary_value :
    fxrHalfX4Word 9223372036854775807 = 13835058055282163712 := by
  native_decide

def regFxrHalfX4Fixed (a : Reg256) : Reg256 :=
  fun i => fxrHalfX4WordFixed (a i)

theorem regFxrHalfX4Fixed_eq_native (x : Vec4) :
    regFxrHalfX4Fixed (fun i => raw (x i)) =
      fun i => raw (fxrHalf (x i)) := by
  funext i
  exact fxrHalfX4WordFixed_eq_raw (x i)

theorem regFxrHalfX4Fixed_eq_regFxrHalfX4 (a : Reg256)
    (hlt : ∀ i : Fin 4, a i < B64)
    (hbd : ∀ i : Fin 4, a i ≠ 9223372036854775807) :
    regFxrHalfX4Fixed a = regFxrHalfX4 a := by
  funext i
  exact fxrHalfX4WordFixed_eq_word (a i) (hlt i) (hbd i)

end FixedPoint
