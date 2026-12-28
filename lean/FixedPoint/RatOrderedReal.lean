/-
  FixedPoint/RatOrderedReal.lean

  A concrete core-Lean OrderedField instance on Rat and a concrete
  RootRealModel instance for the base Gaussian-integer cyclotomic ring:
  conjugation-fixed elements have imaginary part zero and are valued by
  their integer real part in Rat.  This inhabits the ordered-field
  interface at the base level; a FIPS-degree real model remains open.
-/

import FixedPoint.ValidatorGSRootLink

namespace FixedPoint

abbrev ratCRing : CRing where
  R := Rat
  zero := 0
  one := 1
  add := fun a b => a + b
  neg := fun a => -a
  mul := fun a b => a * b
  ofInt := fun a => (a : Rat)
  add_assoc := Rat.add_assoc
  add_comm := Rat.add_comm
  add_zero := Rat.add_zero
  add_neg := Rat.add_neg_cancel
  neg_add := by intro x y; exact Rat.neg_add
  neg_mul := by
    intro a b
    rw [Rat.mul_comm a (-b), Rat.neg_mul, Rat.mul_comm b a]
  mul_assoc := Rat.mul_assoc
  mul_comm := Rat.mul_comm
  mul_one := Rat.mul_one
  mul_zero := Rat.mul_zero
  mul_add := Rat.mul_add
  ofInt_zero := Rat.intCast_zero
  ofInt_one := Rat.intCast_one
  ofInt_add := Rat.intCast_add
  ofInt_neg := Rat.intCast_neg
  ofInt_mul := Rat.intCast_mul

def ratOrderedField : OrderedField where
  ring := ratCRing
  le := fun a b => a ≤ b
  le_refl := by intro a; exact Rat.le_refl
  le_trans := by intro a b c h1 h2; exact Rat.le_trans h1 h2
  le_total := by intro a b; exact Rat.le_total
  add_le_add := by
    intro a b c d h1 h2
    have h1' : a + c ≤ b + c := Rat.add_le_add_right.mpr h1
    have h2' : b + c ≤ b + d := Rat.add_le_add_left.mpr h2
    exact Rat.le_trans h1' h2'
  mul_le_mul_of_nonneg_left := by
    intro a b c h1 h2
    exact Rat.mul_le_mul_of_nonneg_left h1 h2
  zero_le_one := by
    have h := (Rat.intCast_le_intCast (a := (0 : Int)) (b := (1 : Int))).mpr (by decide)
    simpa using h
  inv := fun a => a⁻¹
  inv_mul_cancel := by
    intro x hx
    exact Rat.inv_mul_cancel x hx
  inv_nonneg := by
    intro x hx hne
    have hpos : 0 < x := Rat.lt_of_le_of_ne hx (Ne.symm hne)
    exact Rat.le_of_lt (Rat.inv_pos.mpr hpos)
  ofInt_le_ofInt := by
    intro a b h
    exact Rat.intCast_le_intCast.mpr h
  ofInt_inj := by
    intro a b h
    exact Rat.intCast_inj.mp h

theorem cpx_fixed_im_zero (x : Cpx) (h : cpxConj x = x) : x.im = 0 := by
  have him := congrArg Cpx.im h
  simp [cpxConj] at him
  omega

def baseRootRealModel : RootRealModel rootedBaseConj where
  field := ratOrderedField
  val := fun x => (x.1.re : Rat)
  val_zero := by
    dsimp [rootedBaseConj, rootedBase, cpxCRing, cpxConj]
    rfl
  val_one := by
    dsimp [rootedBaseConj, rootedBase, cpxCRing, cpxConj]
    rfl
  val_add := by
    intro x y
    change ((x.1.re + y.1.re : Int) : Rat) =
      (x.1.re : Rat) + (y.1.re : Rat)
    exact Rat.intCast_add x.1.re y.1.re
  val_mul := by
    intro x y
    have hx : x.1.im = 0 := cpx_fixed_im_zero x.1 x.2
    have hy : y.1.im = 0 := cpx_fixed_im_zero y.1 y.2
    change ((x.1.re * y.1.re - x.1.im * y.1.im : Int) : Rat) =
      (x.1.re : Rat) * (y.1.re : Rat)
    rw [hx, hy]
    simp only [Int.mul_zero, Int.sub_zero]
    exact Rat.intCast_mul x.1.re y.1.re
  val_ofInt := by
    intro a
    change (a : Rat) = (a : Rat)
    rfl

end FixedPoint
