/-
  FixedPoint/OrderedQuadQ2.lean

  Concrete ordered quadratic extension of Q(sqrt(2)) by
  sqrt(2 + sqrt(2)).  The element a2 = 2 + sqrt(2) is positive and not
  a square in Q(sqrt(2)); the ordered field instance is built from the
  generic linear-ordered-field order lemmas.
-/

import FixedPoint.QuadOrderedGeneric

namespace FixedPoint

abbrev QLF : LinearOrderedField := q2LinearOrderedField

def a2 : Q2 := ((2 : Rat), 1)

abbrev E2 := QuadExt q2CRing a2

def e2Norm (x : E2) : Q2 :=
  q2Add (q2Mul x.re x.re) (q2Neg (q2Mul a2 (q2Mul x.im x.im)))

theorem e2Norm_mul (x y : E2) :
    e2Norm (QuadExt.mul x y) = q2Mul (e2Norm x) (e2Norm y) := by
  rcases x with ⟨u, v⟩
  rcases y with ⟨w, z⟩
  apply Prod.ext <;>
    dsimp [e2Norm, QuadExt.mul, q2CRing, q2Add, q2Mul, q2Neg, a2] <;>
    grind

theorem a2_norm : q2Norm a2 = 2 := by
  dsimp [a2, q2Norm]
  grind

theorem a2_nonsquare (t : Q2) : q2Mul t t ≠ a2 := by
  intro h
  have hn := congrArg q2Norm h
  rw [q2Norm_mul, a2_norm] at hn
  exact rat_sqrt2_irrational (q2Norm t) hn

theorem q2Add_neg_eq_zero_iff {x y : Q2} (h : q2Add x (q2Neg y) = q2Zero) :
    x = y := by
  apply Prod.ext
  · have hfst := congrArg Prod.fst h
    dsimp [q2Add, q2Neg, q2Zero] at hfst
    grind
  · have hsnd := congrArg Prod.snd h
    dsimp [q2Add, q2Neg, q2Zero] at hsnd
    grind

theorem e2Norm_ne_zero {x : E2} (hx : x ≠ (QuadExt.zero : E2)) :
    e2Norm x ≠ q2Zero := by
  intro hN
  have hEq : q2Mul x.re x.re = q2Mul a2 (q2Mul x.im x.im) := by
    apply q2Add_neg_eq_zero_iff
    exact hN
  let R : Q2 := x.re
  let I : Q2 := x.im
  have hEqR : q2Mul R R = q2Mul a2 (q2Mul I I) := hEq
  have hn := congrArg q2Norm hEqR
  rw [q2Norm_mul, q2Norm_mul, q2Norm_mul, a2_norm] at hn
  by_cases hI : q2Norm I = 0
  · have hR2 : q2Norm R * q2Norm R = 0 := by
      rw [hI] at hn
      grind
    have hR0 : q2Norm R = 0 := by
      rcases Rat.mul_eq_zero.mp hR2 with h | h
      · exact h
      · exact h
    have hRzero : R = q2Zero := by
      by_cases hne : R = q2Zero
      · exact hne
      · exact False.elim (q2Norm_ne_zero hne hR0)
    have hIzero : I = q2Zero := by
      by_cases hne : I = q2Zero
      · exact hne
      · exact False.elim (q2Norm_ne_zero hne hI)
    apply hx
    apply QuadExt.ext
    · exact hRzero
    · exact hIzero
  · have hratio : (q2Norm R / q2Norm I) *
        (q2Norm R / q2Norm I) = 2 := by
      have hI2 : q2Norm I * q2Norm I ≠ 0 := by
        intro h0
        rcases Rat.mul_eq_zero.mp h0 with h1 | h1
        · exact hI h1
        · exact hI h1
      have hinv : (q2Norm I)⁻¹ * (q2Norm I)⁻¹ =
          (q2Norm I * q2Norm I)⁻¹ := by
        rw [Rat.inv_mul_rev, Rat.mul_comm]
      rw [Rat.div_def]
      have hcomm : q2Norm R * (q2Norm I)⁻¹ *
          (q2Norm R * (q2Norm I)⁻¹) =
          (q2Norm R * q2Norm R) *
            ((q2Norm I)⁻¹ * (q2Norm I)⁻¹) := by
        grind [Rat.mul_assoc, Rat.mul_comm]
      rw [hcomm, hinv, hn, Rat.mul_assoc,
        Rat.mul_inv_cancel (q2Norm I * q2Norm I) hI2, Rat.mul_one]
    exact rat_sqrt2_irrational (q2Norm R / q2Norm I) hratio

theorem a2_q2Nonneg : q2Nonneg a2 := by
  apply (q2Nonneg_iff_sign a2).mpr
  left
  constructor
  · rw [a2_norm]
    exact (by decide : (0 : Rat) < 2)
  · dsimp [a2]
    exact (by decide : (0 : Rat) < 2)

theorem a2_ne_zero : a2 ≠ q2Zero := by
  intro h
  have hfst := congrArg Prod.fst h
  dsimp [a2, q2Zero] at hfst
  exact (by decide : (2 : Rat) ≠ 0) hfst

theorem a2_pos : LinearOrderedField.lt QLF q2Zero a2 := by
  constructor
  · change q2Le q2Zero a2
    have heq : q2Add a2 (q2Neg q2Zero) = a2 := by
      apply Prod.ext <;> dsimp [q2Add, q2Neg, q2Zero] <;> grind
    show q2Nonneg (q2Add a2 (q2Neg q2Zero))
    rw [heq]
    exact a2_q2Nonneg
  · intro h
    exact a2_ne_zero h.symm

theorem a2_nonsquare_QLF (t : QLF.ring.R) :
    QLF.ring.mul t t ≠ a2 := by
  change q2Mul t t ≠ a2
  exact a2_nonsquare t

theorem e2Norm_mul_QLF (x y : E2) :
    QuadOFG.norm (F := QLF) (a := a2) (QuadExt.mul x y) =
      QLF.ring.mul (QuadOFG.norm (F := QLF) (a := a2) x)
        (QuadOFG.norm (F := QLF) (a := a2) y) := by
  change e2Norm (QuadExt.mul x y) = q2Mul (e2Norm x) (e2Norm y)
  exact e2Norm_mul x y

def secondOrderedField : OrderedField :=
  QuadOFG.orderedField (F := QLF) (a := a2)
    a2_pos a2_nonsquare_QLF e2Norm_mul_QLF

def secondLinearOrderedField : LinearOrderedField :=
  QuadOFG.linearOrderedField (F := QLF) (a := a2)
    a2_pos a2_nonsquare_QLF e2Norm_mul_QLF

end FixedPoint
