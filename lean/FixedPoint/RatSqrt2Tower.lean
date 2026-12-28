/-
  FixedPoint/RatSqrt2Tower.lean

  Conjugation-fixed elements of the first cyclotomic tower extension.
  A fixed element has coordinates ((a,0),(b,-b)) in
  QuadExt Cpx i, and the map to Q(sqrt(2)) sends it to a + b*sqrt(2).
  This inhabits RootRealModel for the first extended conjugating tower.
-/

import FixedPoint.RatSqrt2Closure

namespace FixedPoint

def firstTowerConj : RootedConj := extendRootedConj rootedBaseConj

abbrev FirstTowerRing := QuadExt cpxCRing (⟨0, 1⟩ : Cpx)

def firstTowerRawVal (x : FirstTowerRing) : Q2 :=
  ((x.re.re : Rat), (x.im.re : Rat))

theorem firstTower_fixed_re_im (x : firstTowerConj.rc.ring.R)
    (hx : firstTowerConj.conj x = x) : x.re.im = 0 := by
  have hre := congrArg QuadExt.re hx
  dsimp [firstTowerConj, extendRootedConj, extConj, rootedBaseConj] at hre
  simp [cpxConj] at hre
  have h2 := congrArg Cpx.im hre
  simp at h2
  omega

theorem firstTower_fixed_im_im (x : firstTowerConj.rc.ring.R)
    (hx : firstTowerConj.conj x = x) : x.im.im = -x.im.re := by
  have him := congrArg QuadExt.im hx
  dsimp [firstTowerConj, extendRootedConj, extConj, rootedBaseConj,
    rootedBase, cpxCRing, ringPow] at him
  simp [cpxConj, Cpx.mul, Cpx.neg, Cpx.one, Cpx.zero] at him
  have h2 := congrArg Cpx.re him
  simp at h2
  omega

theorem firstTowerRawVal_add (x y : FirstTowerRing) :
    firstTowerRawVal (QuadExt.add x y) =
      q2Add (firstTowerRawVal x) (firstTowerRawVal y) := by
  rcases x with ⟨⟨a, ai⟩, ⟨b, bi⟩⟩
  rcases y with ⟨⟨c, ci⟩, ⟨d, di⟩⟩
  apply Prod.ext
  · dsimp [firstTowerRawVal, q2Add, QuadExt.add, quadCRing, cpxCRing,
      Cpx.add]
    exact Rat.intCast_add a c
  · dsimp [firstTowerRawVal, q2Add, QuadExt.add, quadCRing, cpxCRing,
      Cpx.add]
    exact Rat.intCast_add b d

theorem firstTowerRawVal_mul (x y : FirstTowerRing)
    (hx0 : x.re.im = 0) (hx1 : x.im.im = -x.im.re)
    (hy0 : y.re.im = 0) (hy1 : y.im.im = -y.im.re) :
    firstTowerRawVal (QuadExt.mul x y) =
      q2Mul (firstTowerRawVal x) (firstTowerRawVal y) := by
  rcases x with ⟨⟨a, ai⟩, ⟨b, bi⟩⟩
  rcases y with ⟨⟨c, ci⟩, ⟨d, di⟩⟩
  dsimp at hx0 hx1 hy0 hy1
  subst ai
  subst bi
  subst ci
  subst di
  apply Prod.ext
  · dsimp [firstTowerRawVal, q2Mul, QuadExt.mul, quadCRing, cpxCRing,
      Cpx.add, Cpx.mul, Cpx.neg]
    simp only [Rat.intCast_add]
    grind
  · dsimp [firstTowerRawVal, q2Mul, QuadExt.mul, quadCRing, cpxCRing,
      Cpx.add, Cpx.mul, Cpx.neg]
    grind

def firstTowerVal (x : {x : firstTowerConj.rc.ring.R // firstTowerConj.conj x = x}) : Q2 :=
  firstTowerRawVal x.1

def firstTowerRootRealModel : RootRealModel firstTowerConj where
  field := q2OrderedField
  val := firstTowerVal
  val_zero := by
    change firstTowerRawVal (firstTowerConj.rc.ring.zero) = q2Zero
    rfl
  val_one := by
    change firstTowerRawVal (firstTowerConj.rc.ring.one) = q2One
    rfl
  val_add := by
    intro x y
    change firstTowerRawVal (QuadExt.add x.1 y.1) =
      q2Add (firstTowerRawVal x.1) (firstTowerRawVal y.1)
    exact firstTowerRawVal_add x.1 y.1
  val_mul := by
    intro x y
    change firstTowerRawVal (QuadExt.mul x.1 y.1) =
      q2Mul (firstTowerRawVal x.1) (firstTowerRawVal y.1)
    exact firstTowerRawVal_mul x.1 y.1
      (firstTower_fixed_re_im x.1 x.2) (firstTower_fixed_im_im x.1 x.2)
      (firstTower_fixed_re_im y.1 y.2) (firstTower_fixed_im_im y.1 y.2)
  val_ofInt := by
    intro a
    change firstTowerRawVal (firstTowerConj.rc.ring.ofInt a) = q2OfInt a
    rfl

end FixedPoint
