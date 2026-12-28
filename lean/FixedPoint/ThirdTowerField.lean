import FixedPoint.SecondTowerRealModel
import FixedPoint.QuadOrderedGeneric
namespace FixedPoint

abbrev SLF := secondLinearOrderedField

def a3 : E2 := (⟨q2OfInt 2, q2One⟩ : E2)

theorem a3_e2Norm : e2Norm a3 = ((2 : Rat), (-1 : Rat)) := by
  apply Prod.ext <;>
    dsimp [e2Norm, a3, q2Add, q2Mul, q2Neg, q2OfInt, q2One, q2Zero, a2] <;>
    grind

theorem a3_norm_E2 :
    QuadOFG.norm (F := QLF) (a := a2) a3 = ((2 : Rat), (-1 : Rat)) := by
  change e2Norm a3 = ((2 : Rat), (-1 : Rat))
  exact a3_e2Norm

theorem q2Lt_zero_two_minus_sqrt2 :
    LinearOrderedField.lt QLF q2Zero ((2 : Rat), (-1 : Rat)) := by
  constructor
  · change q2Le q2Zero ((2 : Rat), (-1 : Rat))
    have heq : q2Add ((2 : Rat), (-1 : Rat)) (q2Neg q2Zero) =
        ((2 : Rat), (-1 : Rat)) := by
      apply Prod.ext <;> dsimp [q2Add, q2Neg, q2Zero] <;> grind
    show q2Nonneg (q2Add ((2 : Rat), (-1 : Rat)) (q2Neg q2Zero))
    rw [heq]
    exact q2Nonneg_mk_second (by decide : (-1 : Rat) < 0)
      (by decide : (0 : Rat) < 2)
      (by grind)
  · intro h0
    have hf := congrArg Prod.fst h0
    dsimp [q2Zero] at hf
    exact (by decide : (2 : Rat) ≠ 0) hf.symm

theorem q2Lt_zero_two : LinearOrderedField.lt QLF q2Zero (q2OfInt 2) := by
  constructor
  · change q2Le q2Zero (q2OfInt 2)
    have heq : q2Add (q2OfInt 2) (q2Neg q2Zero) = q2OfInt 2 := by
      apply Prod.ext <;> dsimp [q2Add, q2Neg, q2Zero, q2OfInt] <;> grind
    show q2Nonneg (q2Add (q2OfInt 2) (q2Neg q2Zero))
    rw [heq]
    apply q2Nonneg_of_first_quadrant
    · exact (by decide : (0 : Rat) ≤ 2)
    · exact Rat.le_refl
  · intro h0
    have hf := congrArg Prod.fst h0
    dsimp [q2Zero, q2OfInt] at hf
    exact (by decide : (2 : Rat) ≠ 0) hf.symm

theorem a3_nonneg : QuadOFG.nonneg (F := QLF) (a := a2) a3 := by
  apply (QuadOFG.nonneg_iff_sign (F := QLF) (a := a2)
    a2_pos a2_nonsquare_QLF a3).mpr
  left
  constructor
  · rw [a3_norm_E2]
    exact q2Lt_zero_two_minus_sqrt2
  · change LinearOrderedField.lt QLF q2Zero (q2OfInt 2)
    exact q2Lt_zero_two

theorem a3_pos : LinearOrderedField.lt secondLinearOrderedField
    secondLinearOrderedField.ring.zero a3 := by
  constructor
  · change QuadOFG.le (F := QLF) (a := a2)
      (QuadExt.zero : E2) a3
    have heq : QuadExt.add a3 (QuadExt.neg (QuadExt.zero : E2)) = a3 := by
      apply QuadExt.ext <;>
        dsimp [QuadExt.add, QuadExt.neg, QuadExt.zero, q2CRing, q2Add,
          q2Neg, q2Zero, a3, q2OfInt, q2One] <;>
        grind
    simpa [QuadOFG.le] using (heq.symm ▸ a3_nonneg)
  · intro h0
    have hre := congrArg QuadExt.re h0
    dsimp [QuadExt.zero, a3, q2OfInt, q2Zero] at hre
    have hf := congrArg Prod.fst hre
    dsimp at hf
    exact (by decide : (2 : Rat) ≠ 0) hf.symm


theorem a3_nonsquare_E2 (t : E2) : QuadExt.mul t t ≠ a3 := by
  intro h
  have hnorm := congrArg e2Norm h
  rw [e2Norm_mul, a3_e2Norm] at hnorm
  -- hnorm : q2Mul (e2Norm t) (e2Norm t) = (2,-1)
  change q2Mul (e2Norm t) (e2Norm t) = ((2 : Rat), (-1 : Rat)) at hnorm
  have hq := congrArg q2Norm hnorm
  rw [q2Norm_mul] at hq
  have hnormpair : q2Norm (((2 : Rat), (-1 : Rat)) : Q2) = 2 := by
    dsimp [q2Norm]
    grind
  rw [hnormpair] at hq
  exact rat_sqrt2_irrational (q2Norm (e2Norm t)) hq

theorem a3_nonsquare (t : SLF.ring.R) : SLF.ring.mul t t ≠ a3 := by
  intro h
  exact a3_nonsquare_E2 t h

theorem secondTowerS2_val :
    secondTowerVal ⟨secondTowerS2, secondTowerS2_fixed⟩ =
      (⟨(q2Zero : Q2), q2One⟩ : E2) := by
  apply QuadExt.ext <;> apply Prod.ext
  · dsimp [secondTowerVal, secondTowerRawVal, secondTowerS2, QuadExt.zero,
      firstTowerRawVal, q2Zero]
    rfl
  · dsimp [secondTowerVal, secondTowerRawVal, secondTowerS2, QuadExt.zero,
      secondImagFactor, firstTowerRawVal, q2Zero]
    rfl
  · dsimp [secondTowerVal, secondTowerRawVal, secondTowerS2, QuadExt.zero,
      secondImagFactor, firstTowerOneMinusQ, firstTowerRawVal, q2One,
      FirstCRing, quadCRing, cpxCRing, Cpx.one, Cpx.zero]
  · dsimp [secondTowerVal, secondTowerRawVal, secondTowerS2, QuadExt.zero,
      secondImagFactor, firstTowerOneMinusQ, firstTowerRawVal, q2One,
      FirstCRing, quadCRing, cpxCRing, Cpx.one, Cpx.zero]

theorem a3_eq_two_add_S2 :
    a3 = QuadExt.add
      ((⟨q2OfInt 2, q2Zero⟩ : E2))
      (⟨(q2Zero : Q2), q2One⟩ : E2) := by
  apply QuadExt.ext <;> apply Prod.ext <;>
    dsimp [a3, QuadExt.add, q2CRing, q2Add, q2OfInt, q2Zero, q2One] <;>
    grind

def thirdTowerConj : RootedConj := extendRootedConj secondTowerConj

theorem thirdTowerConj_n : thirdTowerConj.rc.n = 16 := rfl

abbrev SecondCRing : CRing := quadCRing FirstCRing firstRoot

def secondTowerRoot : SecondRing := (⟨FirstCRing.zero, FirstCRing.one⟩ : SecondRing)

def secondTowerQ : SecondRing := (⟨FirstCRing.zero, firstTowerQ⟩ : SecondRing)

theorem secondTower_q_eq :
    ringPow secondTowerConj.rc.ring secondTowerConj.rc.root
      (secondTowerConj.rc.n - 1) = secondTowerQ := rfl

def thirdTowerOneMinusQ : SecondRing :=
  (QuadExt.add (QuadExt.one : SecondRing) (QuadExt.neg secondTowerQ) : SecondRing)

def thirdTowerS3 : QuadExt SecondCRing secondTowerRoot :=
  (⟨(QuadExt.zero : SecondRing), thirdTowerOneMinusQ⟩ : QuadExt SecondCRing secondTowerRoot)

theorem thirdTowerConj_ring_eq :
    thirdTowerConj.rc.ring.R = QuadExt SecondCRing secondTowerRoot := rfl

theorem thirdTowerS3_fixed :
    thirdTowerConj.conj thirdTowerS3 = thirdTowerS3 := by
  apply QuadExt.ext
  · dsimp [thirdTowerConj, extendRootedConj, extConj, thirdTowerS3]
    exact secondTowerConj.isConj.conj_zero
  · dsimp [thirdTowerConj, extendRootedConj, extConj, thirdTowerS3,
      thirdTowerOneMinusQ, secondTowerQ]
    apply QuadExt.ext <;> apply QuadExt.ext <;> apply Cpx.ext <;>
      dsimp [secondTowerConj, extendRootedConj, extendRooted, extConj,
        quadCRing, rootedBaseConj, rootedBase, cpxCRing, firstTowerQ,
        firstRoot, Cpx.mul, Cpx.add, Cpx.neg, Cpx.one, Cpx.zero, cpxConj] <;>
      decide

def thirdTowerTwoPlusS2 : SecondRing :=
  (QuadExt.add
    (QuadExt.ofInt (r := FirstCRing) (a := firstRoot) 2)
    secondTowerS2 : SecondRing)

def thirdTowerBase : QuadExt SecondCRing secondTowerRoot :=
  (⟨thirdTowerTwoPlusS2, (QuadExt.zero : SecondRing)⟩ : QuadExt SecondCRing secondTowerRoot)

theorem thirdTowerS3_sq :
    QuadExt.mul thirdTowerS3 thirdTowerS3 = thirdTowerBase := by
  apply QuadExt.ext
  · apply QuadExt.ext <;> apply QuadExt.ext <;> apply Cpx.ext <;>
      dsimp [thirdTowerS3, thirdTowerBase, thirdTowerOneMinusQ, secondTowerQ,
        thirdTowerTwoPlusS2, secondTowerS2, firstTowerOneMinusQ, firstTowerQ,
        firstRoot, SecondCRing, FirstCRing, quadCRing, cpxCRing,
        QuadExt.mul, QuadExt.add, QuadExt.neg, QuadExt.zero, QuadExt.one,
        QuadExt.ofInt, Cpx.mul, Cpx.add, Cpx.neg, Cpx.zero, Cpx.one] <;>
      decide
  · apply QuadExt.ext <;> apply QuadExt.ext <;> apply Cpx.ext <;>
      dsimp [thirdTowerS3, thirdTowerBase, thirdTowerOneMinusQ, secondTowerQ,
        thirdTowerTwoPlusS2, secondTowerS2, firstTowerOneMinusQ, firstTowerQ,
        firstRoot, SecondCRing, FirstCRing, quadCRing, cpxCRing,
        QuadExt.mul, QuadExt.add, QuadExt.neg, QuadExt.zero, QuadExt.one,
        QuadExt.ofInt, Cpx.mul, Cpx.add, Cpx.neg, Cpx.zero, Cpx.one] <;>
      decide

def thirdLinearOrderedField : LinearOrderedField :=
  QuadOFG.linearOrderedFieldAuto (F := SLF) (a := a3) a3_pos a3_nonsquare

def thirdOrderedField : OrderedField := thirdLinearOrderedField.toOrderedField

end FixedPoint
