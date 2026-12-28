import FixedPoint.RatSqrt2TowerSecond
import FixedPoint.OrderedQuadQ2
namespace FixedPoint

theorem secondTowerS2_fixed : secondTowerConj.conj secondTowerS2 = secondTowerS2 := by
  apply QuadExt.ext
  · dsimp [secondTowerConj, extendRootedConj, extConj, secondTowerS2, firstTowerOneMinusQ]
    apply QuadExt.ext <;> apply Cpx.ext <;> decide
  · dsimp [secondTowerConj, extendRootedConj, extConj, secondTowerS2, firstTowerOneMinusQ]
    apply QuadExt.ext <;> apply Cpx.ext <;>
      dsimp [firstTowerConj, extendRootedConj, extendRooted, extConj,
        quadCRing, rootedBaseConj, rootedBase, cpxCRing, firstTowerQ,
        Cpx.mul, Cpx.add, Cpx.neg, Cpx.one, Cpx.zero, cpxConj,
        firstRoot, firstTowerOneMinusQ] <;> decide

theorem secondTowerBase_fixed : secondTowerConj.conj secondTowerBase = secondTowerBase := by
  apply QuadExt.ext
  · dsimp [secondTowerConj, extendRootedConj, extConj, secondTowerBase,
      firstTowerConj, extendRooted, quadCRing, rootedBaseConj, rootedBase,
      cpxCRing, firstTowerS1, firstRoot, firstTowerQ, firstTowerOneMinusQ,
      QuadExt.add, QuadExt.ofInt, QuadExt.zero, Cpx.mul, Cpx.add, Cpx.neg,
      Cpx.one, Cpx.zero, cpxConj]
    apply QuadExt.ext <;> apply Cpx.ext <;> decide
  · dsimp [secondTowerConj, extendRootedConj, extConj, secondTowerBase]
    apply QuadExt.ext <;> apply Cpx.ext <;>
      dsimp [firstTowerConj, extendRootedConj, extendRooted, quadCRing,
        rootedBaseConj, rootedBase, cpxCRing, QuadExt.add, QuadExt.zero,
        Cpx.mul, Cpx.add, Cpx.neg, Cpx.one, Cpx.zero, cpxConj] <;> decide

def secondTowerA : FirstCRing.R := secondTowerBase.re

theorem secondTowerA_fixed : firstTowerConj.conj secondTowerA = secondTowerA :=
  secondTower_fixed_re_eq secondTowerBase secondTowerBase_fixed

theorem secondTowerA_val :
    firstTowerVal ⟨secondTowerA, secondTowerA_fixed⟩ = a2 := by
  apply Prod.ext
  · rfl
  · rfl

theorem secondTowerA_eq :
    secondTowerA = QuadExt.add
      (QuadExt.ofInt (r := cpxCRing) (a := (⟨0, 1⟩ : Cpx)) 2)
      firstTowerS1 := rfl

theorem secondImagFactor_mul_oneMinusQ_inv (b : FirstCRing.R)
    (hb : firstTowerConj.conj b = b) :
    secondImagFactor (QuadExt.mul b firstTowerOneMinusQ) = b := by
  have hre := firstTower_fixed_re_im b hb
  have him := firstTower_fixed_im_im b hb
  apply QuadExt.ext
  · apply Cpx.ext <;>
      dsimp [secondImagFactor, firstTowerOneMinusQ, QuadExt.mul, FirstCRing,
        quadCRing, cpxCRing, Cpx.mul, Cpx.add, Cpx.neg, Cpx.zero, Cpx.one] <;>
      omega
  · apply Cpx.ext <;>
      dsimp [secondImagFactor, firstTowerOneMinusQ, QuadExt.mul, FirstCRing,
        quadCRing, cpxCRing, Cpx.mul, Cpx.add, Cpx.neg, Cpx.zero, Cpx.one] <;>
      omega

theorem secondImagFactor_fixed (v : FirstCRing.R)
    (h1 : v.re.re = -v.im.im) (h2 : v.re.im = -v.im.re) :
    firstTowerConj.conj (secondImagFactor v) = secondImagFactor v := by
  rw [firstTowerConj_apply]
  dsimp [secondImagFactor]
  apply QuadExt.ext
  · apply Cpx.ext <;> dsimp [cpxConj] <;> omega
  · apply Cpx.ext <;>
      dsimp [cpxConj, Cpx.neg, Cpx.mul, Cpx.zero, Cpx.one] <;> omega

theorem secondTower_fixed_decomp_explicit (x : SecondRing)
    (hx : secondTowerConj.conj x = x) :
    x = QuadExt.add (firstEmbed2 x.re)
      (QuadExt.mul (firstEmbed2 (secondImagFactor x.im)) secondTowerS2) := by
  have hcoords := secondTower_fixed_coords x hx
  have hb : firstTowerConj.conj (secondImagFactor x.im) = secondImagFactor x.im :=
    secondImagFactor_fixed x.im hcoords.2.2.1 hcoords.2.2.2
  have hmul := secondImagFactor_mul_oneMinusQ x.im hcoords.2.2.1 hcoords.2.2.2
  have hq := firstEmbed2_mul_secondTowerS2 (secondImagFactor x.im)
  -- mostly copy?
  apply QuadExt.ext
  · apply QuadExt.ext <;> apply Cpx.ext <;>
      dsimp [secondImagFactor, firstEmbed2, secondTowerS2, firstTowerOneMinusQ,
        QuadExt.add, QuadExt.mul, QuadExt.zero, FirstCRing, quadCRing, cpxCRing,
        Cpx.add, Cpx.mul, Cpx.neg, Cpx.zero, Cpx.one] <;> omega
  · apply QuadExt.ext <;> apply Cpx.ext <;>
      dsimp [secondImagFactor, firstEmbed2, secondTowerS2, firstTowerOneMinusQ,
        QuadExt.add, QuadExt.mul, QuadExt.zero, FirstCRing, quadCRing, cpxCRing,
        Cpx.add, Cpx.mul, Cpx.neg, Cpx.zero, Cpx.one] <;> omega


def secondTowerRawVal (x : SecondRing) : E2 :=
  (⟨firstTowerRawVal x.re,
    firstTowerRawVal (secondImagFactor x.im)⟩ : E2)

def secondTowerVal
    (x : {x : secondTowerConj.rc.ring.R // secondTowerConj.conj x = x}) : E2 :=
  secondTowerRawVal x.1

theorem secondTowerRawVal_add (x y : SecondRing)
    (hx : secondTowerConj.conj x = x) (hy : secondTowerConj.conj y = y) :
    secondTowerRawVal (QuadExt.add x y) =
      QuadExt.add (secondTowerRawVal x) (secondTowerRawVal y) := by
  apply QuadExt.ext <;> apply Prod.ext <;>
    dsimp [secondTowerRawVal, QuadExt.add, secondImagFactor, firstTowerRawVal,
      q2CRing, q2Add, q2Neg, FirstCRing, quadCRing, cpxCRing, Cpx.add,
      Cpx.zero] <;> grind

theorem secondTowerRawVal_mul (x y : SecondRing)
    (hx : secondTowerConj.conj x = x) (hy : secondTowerConj.conj y = y) :
    secondTowerRawVal (QuadExt.mul x y) =
      QuadExt.mul (secondTowerRawVal x) (secondTowerRawVal y) := by
  have hxcoords := secondTower_fixed_coords x hx
  have hycoords := secondTower_fixed_coords y hy
  rcases x with ⟨⟨⟨a, ai⟩, ⟨b, bi⟩⟩, ⟨⟨c, ci⟩, ⟨d, di⟩⟩⟩
  rcases y with ⟨⟨⟨e, ei⟩, ⟨f, fi⟩⟩, ⟨⟨g, gi⟩, ⟨h, hi⟩⟩⟩
  dsimp at hxcoords hycoords
  rcases hxcoords with ⟨h1, h2, h3, h4⟩
  rcases hycoords with ⟨h5, h6, h7, h8⟩
  subst ai
  subst bi
  subst c
  subst ci
  subst ei
  subst fi
  subst g
  subst gi
  clear hx hy
  apply QuadExt.ext <;> apply Prod.ext <;>
    simp only [secondTowerRawVal, QuadExt.mul, QuadExt.add, QuadExt.neg,
      QuadExt.zero, QuadExt.one, secondImagFactor, firstTowerRawVal,
      q2CRing, q2Add, q2Mul, q2Neg, a2, FirstCRing, quadCRing, cpxCRing,
      firstRoot, Cpx.mul, Cpx.add, Cpx.neg, Cpx.zero, Cpx.one]
  all_goals
    simp only [Rat.intCast_add, Rat.intCast_mul, Rat.intCast_neg,
      Rat.intCast_sub, Rat.intCast_ofNat, Rat.intCast_zero, Rat.intCast_one]
    grind

theorem secondTowerRawVal_zero :
    secondTowerRawVal (QuadExt.zero : SecondRing) = (QuadExt.zero : E2) := by
  apply QuadExt.ext <;> apply Prod.ext <;>
    simp only [secondTowerRawVal, QuadExt.zero, secondImagFactor,
      firstTowerRawVal, q2CRing, q2Zero, FirstCRing, quadCRing, cpxCRing,
      Cpx.zero] <;> grind

theorem secondTowerRawVal_one :
    secondTowerRawVal (QuadExt.one : SecondRing) = (QuadExt.one : E2) := by
  apply QuadExt.ext <;> apply Prod.ext <;>
    simp only [secondTowerRawVal, QuadExt.one, QuadExt.zero, secondImagFactor,
      firstTowerRawVal, q2CRing, q2One, q2Zero, FirstCRing, quadCRing, cpxCRing,
      Cpx.zero, Cpx.one] <;> grind

theorem secondTowerRawVal_ofInt (c : Int) :
    secondTowerRawVal (QuadExt.ofInt (r := FirstCRing) (a := firstRoot) c) =
      QuadExt.ofInt (r := q2CRing) (a := a2) c := by
  apply QuadExt.ext <;> apply Prod.ext <;>
    simp only [secondTowerRawVal, QuadExt.ofInt, QuadExt.zero, secondImagFactor,
      firstTowerRawVal, q2CRing, q2OfInt, q2Zero, FirstCRing, quadCRing, cpxCRing,
      Cpx.zero, Cpx.one, cpxOfInt] <;> grind

def secondTowerRootRealModel : RootRealModel secondTowerConj where
  field := secondOrderedField
  val := secondTowerVal
  val_zero := by
    change secondTowerRawVal (QuadExt.zero : SecondRing) = (QuadExt.zero : E2)
    exact secondTowerRawVal_zero
  val_one := by
    change secondTowerRawVal (QuadExt.one : SecondRing) = (QuadExt.one : E2)
    exact secondTowerRawVal_one
  val_add := by
    intro x y
    change secondTowerRawVal (QuadExt.add x.1 y.1) =
      QuadExt.add (secondTowerRawVal x.1) (secondTowerRawVal y.1)
    exact secondTowerRawVal_add x.1 y.1 x.2 y.2
  val_mul := by
    intro x y
    change secondTowerRawVal (QuadExt.mul x.1 y.1) =
      QuadExt.mul (secondTowerRawVal x.1) (secondTowerRawVal y.1)
    exact secondTowerRawVal_mul x.1 y.1 x.2 y.2
  val_ofInt := by
    intro c
    change secondTowerRawVal
        (QuadExt.ofInt (r := FirstCRing) (a := firstRoot) c) =
      QuadExt.ofInt (r := q2CRing) (a := a2) c
    exact secondTowerRawVal_ofInt c

end FixedPoint
