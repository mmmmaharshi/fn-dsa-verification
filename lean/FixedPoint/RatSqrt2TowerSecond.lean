/-
  FixedPoint/RatSqrt2TowerSecond.lean

  Conjugation-fixed coordinates of the second cyclotomic tower extension.
  For x = (u,v) fixed under extConj firstTowerConj, u is fixed in the
  first tower and v satisfies v = -conj(v)*q with q = root^3.  In Cpx
  coordinates this gives u = ((a,0),(b,-b)) and v = ((-d,-c),(c,d)).
  Every fixed x decomposes as a + b*s2 with a,b fixed in the first tower,
  where s2 = (0, 1 - q) satisfies s2^2 = 2 + s1.
-/

import FixedPoint.RatSqrt2Tower

namespace FixedPoint

def secondTowerConj : RootedConj := extendRootedConj firstTowerConj

abbrev FirstCRing : CRing := quadCRing cpxCRing (⟨0, 1⟩ : Cpx)

def firstRoot : FirstCRing.R := (⟨Cpx.zero, Cpx.one⟩ : FirstCRing.R)

abbrev SecondRing := QuadExt FirstCRing firstRoot

theorem secondTowerConj_ring_eq :
    secondTowerConj.rc.ring.R = SecondRing := rfl

theorem firstCRing_eq_FirstTowerRing : FirstCRing.R = FirstTowerRing := rfl

def firstTowerQ : FirstCRing.R := (⟨Cpx.zero, (⟨0, 1⟩ : Cpx)⟩ : FirstCRing.R)

def firstTowerOneMinusQ : FirstCRing.R :=
  (⟨Cpx.one, (⟨0, -1⟩ : Cpx)⟩ : FirstCRing.R)

def firstTowerS1 : FirstCRing.R := (⟨Cpx.zero, (⟨1, -1⟩ : Cpx)⟩ : FirstCRing.R)

def firstEmbed2 (a : FirstCRing.R) : SecondRing :=
  (⟨a, (QuadExt.zero : FirstCRing.R)⟩ : SecondRing)

def secondTowerS2 : SecondRing :=
  (⟨(QuadExt.zero : FirstCRing.R), firstTowerOneMinusQ⟩ : SecondRing)

def secondImagFactor (v : FirstCRing.R) : FirstCRing.R :=
  (⟨Cpx.mk (-v.im.im - v.im.re) 0,
    Cpx.mk v.im.re (-v.im.re)⟩ : FirstCRing.R)

theorem firstTower_q_eq :
    ringPow firstTowerConj.rc.ring firstTowerConj.rc.root
      (firstTowerConj.rc.n - 1) = firstTowerQ := rfl

theorem firstTowerConj_apply (x : FirstCRing.R) :
    firstTowerConj.conj x =
      (⟨cpxConj x.re, Cpx.neg (Cpx.mul (cpxConj x.im) (⟨0, 1⟩ : Cpx))⟩ : FirstCRing.R) := rfl

theorem firstTowerS1_fixed :
    firstTowerConj.conj firstTowerS1 = firstTowerS1 := by
  rw [firstTowerConj_apply]
  apply QuadExt.ext
  · apply Cpx.ext <;>
      dsimp [firstTowerS1, cpxConj, Cpx.zero] <;> decide
  · apply Cpx.ext <;>
      dsimp [firstTowerS1, cpxConj, Cpx.neg, Cpx.mul, Cpx.zero, Cpx.one] <;> decide

theorem firstTowerVal_S1 :
    firstTowerVal ⟨firstTowerS1, firstTowerS1_fixed⟩ = ((0 : Rat), 1) := by
  apply Prod.ext
  · rfl
  · rfl

theorem secondTower_fixed_re_eq (x : SecondRing)
    (hx : secondTowerConj.conj x = x) :
    firstTowerConj.conj x.re = x.re := by
  have hre := congrArg QuadExt.re hx
  dsimp [secondTowerConj, extendRootedConj, extConj] at hre
  exact hre

theorem secondTower_fixed_im_eq (x : SecondRing)
    (hx : secondTowerConj.conj x = x) :
    x.im = firstTowerConj.rc.ring.neg
      (firstTowerConj.rc.ring.mul (firstTowerConj.conj x.im)
        (ringPow firstTowerConj.rc.ring firstTowerConj.rc.root
          (firstTowerConj.rc.n - 1))) := by
  have him := congrArg QuadExt.im hx
  dsimp [secondTowerConj, extendRootedConj, extConj] at him
  exact him.symm

theorem secondTower_fixed_im_re_re (x : SecondRing)
    (hx : secondTowerConj.conj x = x) :
    x.im.re.re = -x.im.im.im := by
  have hv := secondTower_fixed_im_eq x hx
  rw [firstTower_q_eq] at hv
  have hc := firstTowerConj_apply x.im
  rw [hc] at hv
  have h := congrArg (fun z : FirstCRing.R => z.re.re) hv
  dsimp [QuadExt.neg, QuadExt.mul, FirstCRing, quadCRing, cpxCRing,
    firstTowerQ, firstTowerConj, extendRootedConj, extendRooted,
    rootedBaseConj, rootedBase, Cpx.neg, Cpx.mul, Cpx.add, Cpx.zero, Cpx.one,
    cpxConj] at h
  omega

theorem secondTower_fixed_im_re_im (x : SecondRing)
    (hx : secondTowerConj.conj x = x) :
    x.im.re.im = -x.im.im.re := by
  have hv := secondTower_fixed_im_eq x hx
  rw [firstTower_q_eq] at hv
  have hc := firstTowerConj_apply x.im
  rw [hc] at hv
  have h := congrArg (fun z : FirstCRing.R => z.re.im) hv
  dsimp [QuadExt.neg, QuadExt.mul, FirstCRing, quadCRing, cpxCRing,
    firstTowerQ, firstTowerConj, extendRootedConj, extendRooted,
    rootedBaseConj, rootedBase, Cpx.neg, Cpx.mul, Cpx.add, Cpx.zero, Cpx.one,
    cpxConj] at h
  omega

theorem secondTower_fixed_coords (x : SecondRing)
    (hx : secondTowerConj.conj x = x) :
    x.re.re.im = 0 ∧ x.re.im.im = -x.re.im.re ∧
    x.im.re.re = -x.im.im.im ∧ x.im.re.im = -x.im.im.re := by
  have hre := secondTower_fixed_re_eq x hx
  exact ⟨firstTower_fixed_re_im x.re hre,
    firstTower_fixed_im_im x.re hre,
    secondTower_fixed_im_re_re x hx,
    secondTower_fixed_im_re_im x hx⟩

def secondTowerBase : SecondRing :=
  (⟨(QuadExt.add (QuadExt.ofInt (r := cpxCRing) (a := (⟨0, 1⟩ : Cpx)) 2)
      firstTowerS1), (QuadExt.zero : FirstCRing.R)⟩ : SecondRing)

theorem secondTowerS2_sq :
    QuadExt.mul secondTowerS2 secondTowerS2 = secondTowerBase := by
  apply QuadExt.ext
  · apply QuadExt.ext <;> apply Cpx.ext <;>
      dsimp [secondTowerS2, secondTowerBase, firstTowerS1, firstTowerQ,
        firstTowerOneMinusQ, QuadExt.mul, QuadExt.add, QuadExt.neg, QuadExt.zero,
        QuadExt.one, QuadExt.ofInt, FirstCRing, quadCRing, cpxCRing,
        Cpx.mul, Cpx.add, Cpx.neg, Cpx.zero, Cpx.one] <;> decide
  · apply QuadExt.ext <;> apply Cpx.ext <;>
      dsimp [secondTowerS2, secondTowerBase, firstTowerS1, firstTowerQ,
        firstTowerOneMinusQ, QuadExt.mul, QuadExt.add, QuadExt.neg, QuadExt.zero,
        QuadExt.one, QuadExt.ofInt, FirstCRing, quadCRing, cpxCRing,
        Cpx.mul, Cpx.add, Cpx.neg, Cpx.zero, Cpx.one] <;> decide

theorem secondTowerBase_eq_two_add_S1 :
    secondTowerBase =
      QuadExt.add
        (QuadExt.ofInt (r := FirstCRing) (a := firstRoot) 2)
        (firstEmbed2 firstTowerS1) := rfl

theorem secondImagFactor_mul_oneMinusQ (v : FirstCRing.R)
    (h1 : v.re.re = -v.im.im) (h2 : v.re.im = -v.im.re) :
    QuadExt.mul (secondImagFactor v) firstTowerOneMinusQ = v := by
  apply QuadExt.ext
  · apply Cpx.ext <;>
      dsimp [secondImagFactor, firstTowerOneMinusQ, QuadExt.mul, FirstCRing,
        quadCRing, cpxCRing, Cpx.mul, Cpx.add, Cpx.neg, Cpx.zero, Cpx.one]
    all_goals omega
  · apply Cpx.ext <;>
      dsimp [secondImagFactor, firstTowerOneMinusQ, QuadExt.mul, FirstCRing,
        quadCRing, cpxCRing, Cpx.mul, Cpx.add, Cpx.neg, Cpx.zero, Cpx.one]
    all_goals omega

theorem firstEmbed2_mul_secondTowerS2 (b : FirstCRing.R) :
    QuadExt.mul (firstEmbed2 b) secondTowerS2 =
      (⟨(QuadExt.zero : FirstCRing.R),
        (QuadExt.mul b firstTowerOneMinusQ)⟩ : SecondRing) := by
  apply QuadExt.ext
  · apply QuadExt.ext <;> apply Cpx.ext <;>
      dsimp [firstEmbed2, QuadExt.mul, QuadExt.add, QuadExt.zero, secondTowerS2,
        firstTowerOneMinusQ, QuadExt.neg, FirstCRing, quadCRing, cpxCRing,
        Cpx.mul, Cpx.add, Cpx.neg, Cpx.zero, Cpx.one] <;> grind
  · apply QuadExt.ext <;> apply Cpx.ext <;>
      dsimp [firstEmbed2, QuadExt.mul, QuadExt.add, QuadExt.zero, secondTowerS2,
        firstTowerOneMinusQ, QuadExt.neg, FirstCRing, quadCRing, cpxCRing,
        Cpx.mul, Cpx.add, Cpx.neg, Cpx.zero, Cpx.one] <;> grind

theorem secondTower_fixed_decomp (x : SecondRing)
    (hx : secondTowerConj.conj x = x) :
    ∃ a b : FirstCRing.R,
      firstTowerConj.conj a = a ∧ firstTowerConj.conj b = b ∧
      x = QuadExt.add (firstEmbed2 a)
        (QuadExt.mul (firstEmbed2 b) secondTowerS2) := by
  let a : FirstCRing.R := x.re
  let b : FirstCRing.R := secondImagFactor x.im
  have hcoords := secondTower_fixed_coords x hx
  have ha : firstTowerConj.conj a = a := secondTower_fixed_re_eq x hx
  have hb : firstTowerConj.conj b = b := by
    rw [firstTowerConj_apply]
    dsimp [b, secondImagFactor]
    apply QuadExt.ext
    · apply Cpx.ext <;> dsimp [cpxConj] <;> omega
    · apply Cpx.ext <;>
        dsimp [cpxConj, Cpx.neg, Cpx.mul, Cpx.zero, Cpx.one] <;> omega
  refine ⟨a, b, ha, hb, ?_⟩
  apply QuadExt.ext
  · apply QuadExt.ext <;> apply Cpx.ext <;>
      dsimp [a, b, secondImagFactor, firstEmbed2, secondTowerS2, firstTowerOneMinusQ,
        QuadExt.add, QuadExt.mul, QuadExt.zero, FirstCRing, quadCRing, cpxCRing,
        Cpx.add, Cpx.mul, Cpx.neg, Cpx.zero, Cpx.one] <;>
      omega
  · apply QuadExt.ext <;> apply Cpx.ext <;>
      dsimp [a, b, secondImagFactor, firstEmbed2, secondTowerS2, firstTowerOneMinusQ,
        QuadExt.add, QuadExt.mul, QuadExt.zero, FirstCRing, quadCRing, cpxCRing,
        Cpx.add, Cpx.mul, Cpx.neg, Cpx.zero, Cpx.one] <;>
      omega

end FixedPoint
