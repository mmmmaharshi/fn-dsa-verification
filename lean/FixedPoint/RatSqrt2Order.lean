/-
  FixedPoint/RatSqrt2Order.lean

  First layer of the ordered comparison on Q(sqrt(2)): the positive cone
  predicate, zero/one membership, and totality of the sign.
-/

import FixedPoint.RatSqrt2Field

namespace FixedPoint

theorem rat_sq_nonneg (a : Rat) : 0 ≤ a * a := by
  rcases Rat.nonneg_total a with h | h
  · exact Rat.mul_nonneg h h
  · have heq : (-a) * (-a) = a * a := by grind
    rw [← heq]
    exact Rat.mul_nonneg h h

-- x = a + b*sqrt(2) is nonnegative in the embedding with sqrt(2) > 0.
def q2Nonneg (x : Q2) : Prop :=
  (0 ≤ x.2 ∧ (0 ≤ x.1 ∨ x.1 * x.1 ≤ 2 * (x.2 * x.2))) ∨
    (x.2 < 0 ∧ 0 < x.1 ∧ 2 * (x.2 * x.2) ≤ x.1 * x.1)

theorem q2Nonneg_zero : q2Nonneg (0, 0) := by
  unfold q2Nonneg
  apply Or.inl
  constructor
  · exact Rat.le_refl
  · left
    exact Rat.le_refl

theorem q2Nonneg_one : q2Nonneg (1, 0) := by
  unfold q2Nonneg
  apply Or.inl
  constructor
  · exact Rat.le_refl
  · left
    exact Rat.le_refl

theorem q2Nonneg_of_first_quadrant {a b : Rat}
    (ha : 0 ≤ a) (hb : 0 ≤ b) : q2Nonneg (a, b) := by
  unfold q2Nonneg
  apply Or.inl
  exact ⟨hb, Or.inl ha⟩

theorem q2Nonneg_zero_coord {a : Rat} (ha : 0 ≤ a) : q2Nonneg (a, 0) :=
  q2Nonneg_of_first_quadrant ha (Rat.le_refl)

theorem q2Nonneg_mk_first {a b : Rat} (hb : 0 ≤ b)
    (h : 0 ≤ a ∨ a * a ≤ 2 * (b * b)) : q2Nonneg (a, b) := by
  unfold q2Nonneg
  exact Or.inl ⟨hb, h⟩

theorem q2Nonneg_mk_second {a b : Rat} (hb : b < 0) (ha : 0 < a)
    (h : 2 * (b * b) ≤ a * a) : q2Nonneg (a, b) := by
  unfold q2Nonneg
  exact Or.inr ⟨hb, ha, h⟩

theorem q2Nonneg_neg_or (x : Q2) : q2Nonneg x ∨ q2Nonneg (q2Neg x) := by
  rcases x with ⟨a, b⟩
  dsimp [q2Neg]
  by_cases hb : 0 ≤ b
  · by_cases ha : 0 ≤ a
    · apply Or.inl
      exact q2Nonneg_mk_first hb (Or.inl ha)
    · have hlt_a : a < 0 := Rat.not_le.mp ha
      by_cases hs : a * a ≤ 2 * (b * b)
      · apply Or.inl
        exact q2Nonneg_mk_first hb (Or.inr hs)
      · have hgt : 2 * (b * b) < a * a := Rat.not_le.mp hs
        by_cases hb0 : b = 0
        · apply Or.inr
          apply q2Nonneg_mk_first
          · rw [hb0]; exact Rat.le_refl
          · apply Or.inl
            have : 0 ≤ -a := by
              have h := Rat.neg_le_neg (Rat.le_of_lt hlt_a)
              simpa using h
            exact this
        · have hbpos : 0 < b := by
            apply Rat.lt_of_le_of_ne hb
            intro h0
            exact hb0 h0.symm
          have hnbneg : -b < 0 := by
            have h := Rat.neg_lt_neg hbpos
            simpa using h
          have hnapos : 0 < -a := by
            have h := Rat.neg_lt_neg hlt_a
            simpa using h
          have hsneg : 2 * ((-b) * (-b)) ≤ (-a) * (-a) := by
            have hle : 2 * (b * b) ≤ a * a := Rat.le_of_lt hgt
            have hb2 : (-b) * (-b) = b * b := by grind
            have ha2 : (-a) * (-a) = a * a := by grind
            rw [hb2, ha2]
            exact hle
          apply Or.inr
          exact q2Nonneg_mk_second hnbneg hnapos hsneg
  · have hbneg : b < 0 := Rat.not_le.mp hb
    by_cases ha : 0 < a
    · by_cases hs : 2 * (b * b) ≤ a * a
      · apply Or.inl
        exact q2Nonneg_mk_second hbneg ha hs
      · have hlt : a * a < 2 * (b * b) := Rat.not_le.mp hs
        have hna : -a < 0 := by
          have h := Rat.neg_lt_neg ha
          simpa using h
        have hnbpos : 0 < -b := by
          have h := Rat.neg_lt_neg hbneg
          simpa using h
        apply Or.inr
        apply q2Nonneg_mk_first
        · exact Rat.le_of_lt hnbpos
        · apply Or.inr
          have hle : a * a ≤ 2 * (b * b) := Rat.le_of_lt hlt
          have hb2 : (-b) * (-b) = b * b := by grind
          have ha2 : (-a) * (-a) = a * a := by grind
          rw [ha2, hb2]
          exact hle
    · have hale0 : a ≤ 0 := Rat.not_lt.mp ha
      have hna : 0 ≤ -a := by
        have h := Rat.neg_le_neg hale0
        simpa using h
      have hnb : 0 ≤ -b := by
        have h := Rat.neg_le_neg (Rat.le_of_lt hbneg)
        simpa using h
      apply Or.inr
      exact q2Nonneg_mk_first hnb (Or.inl hna)


theorem rat_sq_pos_of_ne {a : Rat} (ha : a ≠ 0) : 0 < a * a := by
  rcases Rat.nonneg_total a with h | h
  · have hpos : 0 < a := Rat.lt_of_le_of_ne h ha.symm
    exact Rat.mul_pos hpos hpos
  · have hna : -a ≠ 0 := by
      intro h0
      apply ha
      grind
    have hpos : 0 < -a := Rat.lt_of_le_of_ne h hna.symm
    have hsq : (-a) * (-a) = a * a := by grind
    rw [← hsq]
    exact Rat.mul_pos hpos hpos

theorem q2Nonneg_ofInt_iff (a : Int) :
    q2Nonneg (q2OfInt a) ↔ 0 ≤ a := by
  constructor
  · intro h
    unfold q2OfInt at h
    unfold q2Nonneg at h
    dsimp only at h
    rcases h with ⟨_, ha | hsq⟩ | ⟨hb, _⟩
    · exact Rat.intCast_nonneg.mp ha
    · have hsq0 : ((a : Rat) * (a : Rat)) = 0 := by
        have hnonneg := rat_sq_nonneg (a : Rat)
        have hle : (a : Rat) * (a : Rat) ≤ 0 := by simpa using hsq
        exact Rat.le_antisymm hle hnonneg
      rcases Rat.mul_eq_zero.mp hsq0 with h0 | h0
      · exact Rat.intCast_nonneg.mp (by rw [h0]; exact Rat.le_refl)
      · exact Rat.intCast_nonneg.mp (by rw [h0]; exact Rat.le_refl)
    · exact False.elim (Rat.lt_irrefl hb)
  · intro ha
    apply q2Nonneg_mk_first
    · exact Rat.le_refl
    · apply Or.inl
      exact Rat.intCast_nonneg.mpr ha

end FixedPoint
