/-
  FixedPoint/RatSqrt2Closure.lean

  Helper order lemmas and addition closure for the positive cone on
  Q(sqrt(2)).
-/

import FixedPoint.RatSqrt2Order

namespace FixedPoint

theorem rat_le_lt_trans {a b c : Rat} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  rw [Rat.lt_iff_le_and_not_ge] at h2 ⊢
  constructor
  · exact Rat.le_trans h1 h2.1
  · intro hca
    exact h2.2 (Rat.le_trans hca h1)

theorem rat_add_le_add {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) :
    a + c ≤ b + d := by
  have h1' : a + c ≤ b + c := Rat.add_le_add_right.mpr h1
  have h2' : b + c ≤ b + d := Rat.add_le_add_left.mpr h2
  exact Rat.le_trans h1' h2'

theorem rat_mul_le_mul_of_nonneg {a b c d : Rat}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hac : a ≤ c) (hbd : b ≤ d) : a * b ≤ c * d := by
  have hc : 0 ≤ c := Rat.le_trans ha hac
  have h1 : a * b ≤ c * b := Rat.mul_le_mul_of_nonneg_right hac hb
  have h2 : c * b ≤ c * d := Rat.mul_le_mul_of_nonneg_left hbd hc
  exact Rat.le_trans h1 h2

theorem rat_sq_le_sq_of_le_of_nonneg {x y : Rat}
    (hx : 0 ≤ x) (hxy : x ≤ y) : x * x ≤ y * y := by
  exact rat_mul_le_mul_of_nonneg hx hx hxy hxy

theorem rat_sq_le_sq_of_neg {s t : Rat}
    (hs : s < 0) (ht : t < 0) (hst : t ≤ s) : s * s ≤ t * t := by
  have hns : 0 < -s := by
    have h := Rat.neg_lt_neg hs
    simpa using h
  have hnt : 0 < -t := by
    have h := Rat.neg_lt_neg ht
    simpa using h
  have hle : -s ≤ -t := by
    have h := Rat.neg_le_neg hst
    simpa using h
  have hsq := rat_sq_le_sq_of_le_of_nonneg (Rat.le_of_lt hns) hle
  have es : (-s) * (-s) = s * s := by grind
  have et : (-t) * (-t) = t * t := by grind
  rwa [es, et] at hsq

theorem rat_le_of_sq_le_sq {x y : Rat}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x * x ≤ y * y) : x ≤ y := by
  by_cases hxy : x ≤ y
  · exact hxy
  · exfalso
    have hyx : y < x := Rat.not_le.mp hxy
    have hx0 : 0 ≤ x := Rat.le_trans hy (Rat.le_of_lt hyx)
    have hxpos : 0 < x := Rat.lt_of_le_of_ne hx0 (by
      intro h0x
      have : y < 0 := by
        have hx0' : x = 0 := h0x.symm
        rw [hx0'] at hyx
        exact hyx
      exact (Rat.not_lt.mpr hy) this)
    have h1 : y * y ≤ x * y := Rat.mul_le_mul_of_nonneg_right (Rat.le_of_lt hyx) hy
    have h2 : x * y < x * x := Rat.mul_lt_mul_of_pos_left hyx hxpos
    have hlt : y * y < x * x := rat_le_lt_trans h1 h2
    exact (Rat.not_lt.mpr h) hlt

theorem rat_add_le_lt_add {a b c d : Rat} (h1 : a ≤ b) (h2 : c < d) :
    a + c < b + d := by
  have h1' : a + c ≤ b + c := Rat.add_le_add_right.mpr h1
  have h2' : b + c < b + d := Rat.add_lt_add_left.mpr h2
  exact rat_le_lt_trans h1' h2'

theorem rat_diff_sq_le_two {A B C D : Rat}
    (hC0 : 0 ≤ C) (hD0 : 0 ≤ D)
    (hA2 : A * A ≤ 2 * (B * B)) (hC2 : 2 * (D * D) ≤ C * C)
    (hCA : C ≤ A) (hDB : D ≤ B) :
    (A - C) * (A - C) ≤ 2 * ((B - D) * (B - D)) := by
  let u := A - C
  let v := B - D
  have hAeq : A = C + u := by dsimp [u]; grind
  have hBeq : B = D + v := by dsimp [v]; grind
  by_cases hle : u * u ≤ 2 * (v * v)
  · simpa [u, v] using hle
  · exfalso
    have hgt : 2 * (v * v) < u * u := Rat.not_le.mp hle
    have hA2' : (C + u) * (C + u) ≤ 2 * ((D + v) * (D + v)) := by
      rwa [← hAeq, ← hBeq]
    have hcu : C * u < 2 * (D * v) := by
      by_cases hcu : C * u < 2 * (D * v)
      · exact hcu
      · exfalso
        have hcu' : 2 * (D * v) ≤ C * u := Rat.not_lt.mp hcu
        have h1 : 4 * (D * v) ≤ 2 * (C * u) := by
          have := Rat.mul_le_mul_of_nonneg_left hcu' (by decide : (0 : Rat) ≤ 2)
          grind
        have eL : (C + u) * (C + u) = C * C + 2 * (C * u) + u * u := by grind
        have eR : 2 * ((D + v) * (D + v)) =
            2 * (D * D) + 4 * (D * v) + 2 * (v * v) := by grind
        rw [eL, eR] at hA2'
        have hnn := rat_add_le_add hC2 h1
        have hnn' : 2 * (D * D) + 4 * (D * v) ≤ C * C + 2 * (C * u) := hnn
        have step := rat_add_le_lt_add hnn' hgt
        have hnot := Rat.not_lt.mpr hA2'
        exact hnot step
    have hCne : C ≠ 0 := by
      intro hC0
      have h2D : 2 * (D * D) ≤ 0 := by simpa [hC0] using hC2
      have hD2le : D * D ≤ 0 := by
        have h := Rat.le_of_mul_le_mul_left (by simpa using h2D : 2 * (D * D) ≤ 2 * 0)
          (by decide : (0 : Rat) < 2)
        simpa using h
      have hD2zero : D * D = 0 := Rat.le_antisymm hD2le (rat_sq_nonneg D)
      rcases Rat.mul_eq_zero.mp hD2zero with hD | hD
      · have h0 : (0 : Rat) < 0 := by simpa [hC0, hD] using hcu
        exact Rat.lt_irrefl h0
      · have h0 : (0 : Rat) < 0 := by simpa [hC0, hD] using hcu
        exact Rat.lt_irrefl h0
    have hC2pos : 0 < C * C := rat_sq_pos_of_ne hCne
    have hC2ge : 4 * (D * D) ≤ 2 * (C * C) := by
      have := Rat.mul_le_mul_of_nonneg_left hC2 (by decide : (0 : Rat) ≤ 2)
      grind
    have hleft := Rat.mul_le_mul_of_nonneg_right hC2ge (rat_sq_nonneg v)
    have hleft' : (4 * (D * D)) * (v * v) ≤ (C * C) * (2 * (v * v)) := by
      have e : (2 * (C * C)) * (v * v) = (C * C) * (2 * (v * v)) := by grind
      rwa [e] at hleft
    have hright : (C * C) * (2 * (v * v)) < (C * C) * (u * u) :=
      Rat.mul_lt_mul_of_pos_left hgt hC2pos
    have hge : (2 * (D * v)) * (2 * (D * v)) ≤ (C * u) * (C * u) := by
      have e1 : (2 * (D * v)) * (2 * (D * v)) = (4 * (D * D)) * (v * v) := by grind
      have e2 : (C * u) * (C * u) = (C * C) * (u * u) := by grind
      rw [e1, e2]
      exact Rat.le_of_lt (rat_le_lt_trans hleft' hright)
    have hCu0 : 0 ≤ C * u := by
      have hu : 0 ≤ u := by dsimp [u]; grind
      exact Rat.mul_nonneg hC0 hu
    have h2Dv0 : 0 ≤ 2 * (D * v) := by
      have hv : 0 ≤ v := by dsimp [v]; grind
      exact Rat.mul_nonneg (by decide) (Rat.mul_nonneg hD0 hv)
    have hlt : (C * u) * (C * u) < (2 * (D * v)) * (2 * (D * v)) := by
      have h1 : (C * u) * (C * u) ≤ (2 * (D * v)) * (C * u) :=
        Rat.mul_le_mul_of_nonneg_right (Rat.le_of_lt hcu) hCu0
      have h2Dvpos : 0 < 2 * (D * v) := rat_le_lt_trans hCu0 hcu
      have h2 : (2 * (D * v)) * (C * u) < (2 * (D * v)) * (2 * (D * v)) :=
        Rat.mul_lt_mul_of_pos_left hcu h2Dvpos
      exact rat_le_lt_trans h1 h2
    exact (Rat.not_lt.mpr hge) hlt

theorem rat_lt_le_trans {a b c : Rat} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  rw [Rat.lt_iff_le_and_not_ge] at h1 ⊢
  constructor
  · exact Rat.le_trans h1.1 h2
  · intro hca
    exact h1.2 (Rat.le_trans h2 hca)

theorem rat_add_lt_add {a b c d : Rat} (h1 : a < b) (h2 : c < d) :
    a + c < b + d := by
  exact rat_add_le_lt_add (Rat.le_of_lt h1) h2

theorem rat_sq_lt_sq_of_lt {a b : Rat} (ha : 0 ≤ a) (hab : a < b) :
    a * a < b * b := by
  have hb : 0 ≤ b := Rat.le_trans ha (Rat.le_of_lt hab)
  by_cases ha0 : a = 0
  · subst a
    have hbne : b ≠ 0 := by
      intro h0; rw [h0] at hab; exact Rat.lt_irrefl hab
    have hpos := rat_sq_pos_of_ne hbne
    simpa using hpos
  · have hapos : 0 < a := Rat.lt_of_le_of_ne ha (by intro h0; exact ha0 h0.symm)
    have h1 : a * a < a * b := Rat.mul_lt_mul_of_pos_left hab hapos
    have h2 : a * b ≤ b * b := Rat.mul_le_mul_of_nonneg_right (Rat.le_of_lt hab) hb
    exact rat_lt_le_trans h1 h2

theorem rat_diff_sq_ge_two {A B C D : Rat}
    (hA0 : 0 ≤ A) (hB0 : 0 ≤ B)
    (hA2 : A * A ≤ 2 * (B * B)) (hC2 : 2 * (D * D) ≤ C * C)
    (hAC : A ≤ C) (hBD : B ≤ D) :
    2 * ((D - B) * (D - B)) ≤ (C - A) * (C - A) := by
  let u := C - A
  let v := D - B
  have hu0 : 0 ≤ u := by dsimp [u]; grind
  have hv0 : 0 ≤ v := by dsimp [v]; grind
  have hCeq : C = A + u := by dsimp [u]; grind
  have hDeq : D = B + v := by dsimp [v]; grind
  by_cases hge : 2 * (v * v) ≤ u * u
  · simpa [u, v] using hge
  · exfalso
    have hlt : u * u < 2 * (v * v) := Rat.not_le.mp hge
    have hC2' : 2 * ((B + v) * (B + v)) ≤ (A + u) * (A + u) := by
      rwa [← hCeq, ← hDeq]
    have hAu : 2 * (B * v) < A * u := by
      by_cases h : 2 * (B * v) < A * u
      · exact h
      · exfalso
        have hle : A * u ≤ 2 * (B * v) := Rat.not_lt.mp h
        have h1 : 2 * (A * u) ≤ 4 * (B * v) := by
          have := Rat.mul_le_mul_of_nonneg_left hle (by decide : (0 : Rat) ≤ 2)
          grind
        have eL : 2 * ((B + v) * (B + v)) =
            2 * (B * B) + 4 * (B * v) + 2 * (v * v) := by grind
        have eR : (A + u) * (A + u) = A * A + 2 * (A * u) + u * u := by grind
        rw [eL, eR] at hC2'
        have hstep1 := rat_add_le_add hA2 h1
        have hstep2 := rat_add_le_lt_add hstep1 hlt
        exact (Rat.not_lt.mpr hC2') hstep2
    have hBne : B ≠ 0 := by
      intro hB0' 
      have hA2z : A * A ≤ 0 := by simpa [hB0'] using hA2
      have hAz : A * A = 0 := Rat.le_antisymm hA2z (rat_sq_nonneg A)
      rcases Rat.mul_eq_zero.mp hAz with hA | hA
      · have h0 : 2 * (0 * v) < 0 * u := by simpa [hB0', hA] using hAu
        have : (2 * (0 * v)) = 0 := by grind
        rw [this, Rat.zero_mul] at h0
        exact Rat.lt_irrefl h0
      · have h0 : 2 * (0 * v) < 0 * u := by simpa [hB0', hA] using hAu
        have : (2 * (0 * v)) = 0 := by grind
        rw [this, Rat.zero_mul] at h0
        exact Rat.lt_irrefl h0
    have hB2pos : 0 < B * B := rat_sq_pos_of_ne hBne
    have hAu_sq_gt : (2 * (B * v)) * (2 * (B * v)) < (A * u) * (A * u) := by
      have h2Bv0 : 0 ≤ 2 * (B * v) :=
        Rat.mul_nonneg (by decide) (Rat.mul_nonneg hB0 hv0)
      exact rat_sq_lt_sq_of_lt h2Bv0 hAu
    have hAu_sq_le : (A * u) * (A * u) ≤ (2 * (B * v)) * (2 * (B * v)) := by
      have hA2ge : A * A ≤ 2 * (B * B) := hA2
      have hleft := Rat.mul_le_mul_of_nonneg_right hA2ge (rat_sq_nonneg u)
      have hleft' : (A * A) * (u * u) ≤ (2 * (B * B)) * (u * u) := hleft
      have hu_le : u * u ≤ 2 * (v * v) := Rat.le_of_lt hlt
      have hright := Rat.mul_le_mul_of_nonneg_left hu_le
        (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 2) (rat_sq_nonneg B))
      -- (2B^2)*(u^2) <= (2B^2)*(2v^2)
      have hchain : (A * A) * (u * u) ≤ (2 * (B * B)) * (2 * (v * v)) :=
        Rat.le_trans hleft' hright
      have eL : (A * u) * (A * u) = (A * A) * (u * u) := by grind
      have eR : (2 * (B * v)) * (2 * (B * v)) =
          (2 * (B * B)) * (2 * (v * v)) := by grind
      rw [eL, eR]
      exact hchain
    exact (Rat.not_lt.mpr hAu_sq_le) hAu_sq_gt

theorem q2Nonneg_cases (x : Q2) (h : q2Nonneg x) :
    (0 ≤ x.1 ∧ 0 ≤ x.2) ∨
    (x.1 < 0 ∧ 0 ≤ x.2 ∧ x.1 * x.1 ≤ 2 * (x.2 * x.2)) ∨
    (0 ≤ x.1 ∧ x.2 < 0 ∧ 2 * (x.2 * x.2) ≤ x.1 * x.1) := by
  unfold q2Nonneg at h
  rcases h with ⟨hb, ha | hsq⟩ | ⟨hbneg, ha, hsq⟩
  · exact Or.inl ⟨ha, hb⟩
  · by_cases ha0 : 0 ≤ x.1
    · exact Or.inl ⟨ha0, hb⟩
    · exact Or.inr (Or.inl ⟨Rat.not_le.mp ha0, hb, hsq⟩)
  · exact Or.inr (Or.inr ⟨Rat.le_of_lt ha, hbneg, hsq⟩)

theorem q2Nonneg_mk_second' {a b : Rat} (hb : b < 0) (ha : 0 ≤ a)
    (h : 2 * (b * b) ≤ a * a) : q2Nonneg (a, b) := by
  have hpos : 0 < a := by
    by_cases h0 : a = 0
    · exfalso
      have hbne : b ≠ 0 := by
        intro hb0; rw [hb0] at hb; exact Rat.lt_irrefl hb
      have hb2 : 0 < b * b := rat_sq_pos_of_ne hbne
      have h2pos : 0 < 2 * (b * b) := Rat.mul_pos (by decide) hb2
      have hle0 : 2 * (b * b) ≤ 0 := by simpa [h0] using h
      exact (Rat.not_le.mpr h2pos) hle0
    · exact Rat.lt_of_le_of_ne ha (by intro h0'; exact h0 h0'.symm)
  exact q2Nonneg_mk_second hb hpos h

-- Addition closure, same nonnegative branch.
theorem q2Nonneg_add_caseAB {a b c d : Rat}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : c < 0) (hd : 0 ≤ d) (hcs : c * c ≤ 2 * (d * d)) :
    q2Nonneg (a + c, b + d) := by
  have hbd : 0 ≤ b + d := by grind
  by_cases hsum : 0 ≤ a + c
  · apply q2Nonneg_mk_first hbd
    exact Or.inl hsum
  · have hneg : a + c < 0 := Rat.not_le.mp hsum
    have hcs' : c ≤ a + c := by grind
    have hsqle : (a + c) * (a + c) ≤ c * c :=
      rat_sq_le_sq_of_neg hneg hc hcs'
    have hc_bd : c * c ≤ 2 * ((b + d) * (b + d)) := by
      have hd_le : d ≤ b + d := by grind
      have hdsq : d * d ≤ (b + d) * (b + d) :=
        rat_sq_le_sq_of_le_of_nonneg hd hd_le
      have h1 : 2 * (d * d) ≤ 2 * ((b + d) * (b + d)) :=
        Rat.mul_le_mul_of_nonneg_left hdsq (by decide : (0 : Rat) ≤ 2)
      exact Rat.le_trans hcs h1
    apply q2Nonneg_mk_first hbd
    exact Or.inr (Rat.le_trans hsqle hc_bd)

-- B + B: both coefficients negative, imaginary nonnegative.
theorem q2Nonneg_add_caseBB {a b c d : Rat}
    (ha : a < 0) (hb : 0 ≤ b) (has : a * a ≤ 2 * (b * b))
    (hc : c < 0) (hd : 0 ≤ d) (hcs : c * c ≤ 2 * (d * d)) :
    q2Nonneg (a + c, b + d) := by
  have hane : 0 ≤ -a := by
    have h := Rat.neg_le_neg (Rat.le_of_lt ha); simpa using h
  have hcne : 0 ≤ -c := by
    have h := Rat.neg_le_neg (Rat.le_of_lt hc); simpa using h
  have hbne : 0 ≤ b := hb
  have hdne : 0 ≤ d := hd
  have hA2 : (-a) * (-a) ≤ 2 * (b * b) := by
    have : (-a) * (-a) = a * a := by grind
    rw [this]; exact has
  have hC2 : (-c) * (-c) ≤ 2 * (d * d) := by
    have : (-c) * (-c) = c * c := by grind
    rw [this]; exact hcs
  have hAC : (-a) * (-c) ≤ 2 * (b * d) := by
    apply rat_le_of_sq_le_sq
    · exact Rat.mul_nonneg hane hcne
    · exact Rat.mul_nonneg (by decide) (Rat.mul_nonneg hb hd)
    · have hmul := rat_mul_le_mul_of_nonneg
        (rat_sq_nonneg (-a)) (rat_sq_nonneg (-c)) hA2 hC2
      have hmul2 := Rat.mul_le_mul_of_nonneg_left hmul (by decide : (0 : Rat) ≤ 2)
      grind
  have hsum : (a + c) * (a + c) ≤ 2 * ((b + d) * (b + d)) := by
    have h1 : (-a + -c) * (-a + -c) ≤ 2 * ((b + d) * (b + d)) := by
      have e : (a + c) * (a + c) = (-a + -c) * (-a + -c) := by grind
      -- use expanded bound
      have hexp : (-a + -c) * (-a + -c) =
          (-a) * (-a) + (-c) * (-c) + 2 * ((-a) * (-c)) := by grind
      rw [hexp]
      have hsum_le := rat_add_le_add hA2 hC2
      have h2 : 2 * ((-a) * (-c)) ≤ 2 * (2 * (b * d)) :=
        Rat.mul_le_mul_of_nonneg_left hAC (by decide)
      have hR : 2 * (b * b) + 2 * (d * d) + 2 * (2 * (b * d)) =
          2 * ((b + d) * (b + d)) := by grind
      rw [← hR]
      exact rat_add_le_add hsum_le h2
    have e2 : (a + c) * (a + c) = (-a + -c) * (-a + -c) := by grind
    rw [e2]
    exact h1
  have hneg : a + c < 0 := by grind
  have hbd : 0 ≤ b + d := by grind
  apply q2Nonneg_mk_first hbd
  exact Or.inr hsum


-- A + C: positive rational part plus negative imaginary-coordinate case.
theorem q2Nonneg_add_caseAC {a b c d : Rat}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : d < 0) (hcs : 2 * (d * d) ≤ c * c) :
    q2Nonneg (a + c, b + d) := by
  have hac : 0 ≤ a + c := by grind
  by_cases hT : 0 ≤ b + d
  · exact q2Nonneg_mk_first hT (Or.inl hac)
  · have hTneg : b + d < 0 := Rat.not_le.mp hT
    have hdle : d ≤ b + d := by grind
    have hsqT : (b + d) * (b + d) ≤ d * d :=
      rat_sq_le_sq_of_neg hTneg hd hdle
    have h1 : 2 * ((b + d) * (b + d)) ≤ 2 * (d * d) :=
      Rat.mul_le_mul_of_nonneg_left hsqT (by decide)
    have hac_le : c ≤ a + c := by grind
    have hcsq : c * c ≤ (a + c) * (a + c) :=
      rat_sq_le_sq_of_le_of_nonneg hc hac_le
    have h3 : 2 * ((b + d) * (b + d)) ≤ (a + c) * (a + c) :=
      Rat.le_trans h1 (Rat.le_trans hcs hcsq)
    exact q2Nonneg_mk_second' hTneg hac h3

-- C + C: both imaginary coordinates negative.
theorem q2Nonneg_add_caseCC {a b c d : Rat}
    (ha : 0 ≤ a) (hb : b < 0) (hbs : 2 * (b * b) ≤ a * a)
    (hc : 0 ≤ c) (hd : d < 0) (hds : 2 * (d * d) ≤ c * c) :
    q2Nonneg (a + c, b + d) := by
  let B := -b
  let D := -d
  have hB0 : 0 ≤ B := by
    have h := Rat.neg_le_neg (Rat.le_of_lt hb); simpa [B] using h
  have hD0 : 0 ≤ D := by
    have h := Rat.neg_le_neg (Rat.le_of_lt hd); simpa [D] using h
  have hB2 : B * B = b * b := by dsimp [B]; grind
  have hD2 : D * D = d * d := by dsimp [D]; grind
  have hbs' : 2 * (B * B) ≤ a * a := by rw [hB2]; exact hbs
  have hds' : 2 * (D * D) ≤ c * c := by rw [hD2]; exact hds
  have h2BD_nonneg : 0 ≤ 2 * (B * D) :=
    Rat.mul_nonneg (by decide) (Rat.mul_nonneg hB0 hD0)
  have hac_nonneg : 0 ≤ a * c := Rat.mul_nonneg ha hc
  have hBD_le : 2 * (B * D) ≤ a * c := by
    apply rat_le_of_sq_le_sq h2BD_nonneg hac_nonneg
    have hmul := rat_mul_le_mul_of_nonneg
      (Rat.mul_nonneg (by decide) (rat_sq_nonneg B))
      (Rat.mul_nonneg (by decide) (rat_sq_nonneg D)) hbs' hds'
    -- hmul : 2*B^2 * (2*D^2) <= a^2 * c^2
    have hleft : (2 * (B * D)) * (2 * (B * D)) =
        (2 * (B * B)) * (2 * (D * D)) := by grind
    have hright : (a * c) * (a * c) = (a * a) * (c * c) := by grind
    rw [hleft, hright]
    exact hmul
  have hac : 0 ≤ a + c := by grind
  have hbdneg : b + d < 0 := by grind
  have hsq : 2 * ((b + d) * (b + d)) ≤ (a + c) * (a + c) := by
    have hsum := rat_add_le_add hbs' hds'
    -- hsum : 2B^2 + 2D^2 <= a^2 + c^2
    have h2 := Rat.mul_le_mul_of_nonneg_left hBD_le (by decide : (0 : Rat) ≤ 2)
    have hleft : 2 * ((b + d) * (b + d)) =
        2 * (B * B) + 2 * (D * D) + 2 * (2 * (B * D)) := by
      dsimp [B, D]; grind
    have hright : (a + c) * (a + c) = a * a + c * c + 2 * (a * c) := by grind
    rw [hleft, hright]
    exact rat_add_le_add hsum h2
  exact q2Nonneg_mk_second' hbdneg hac hsq


theorem q2Nonneg_add_caseBC {a b c d : Rat}
    (ha : a < 0) (hb : 0 ≤ b) (has : a * a ≤ 2 * (b * b))
    (hc : 0 ≤ c) (hd : d < 0) (hds : 2 * (d * d) ≤ c * c) :
    q2Nonneg (a + c, b + d) := by
  let A := -a
  let B := b
  let C := c
  let D := -d
  have hA0 : 0 ≤ A := by
    have h := Rat.neg_le_neg (Rat.le_of_lt ha); simpa [A] using h
  have hC0 : 0 ≤ C := hc
  have hB0 : 0 ≤ B := hb
  have hD0 : 0 ≤ D := by
    have h := Rat.neg_le_neg (Rat.le_of_lt hd); simpa [D] using h
  have hA2 : A * A ≤ 2 * (B * B) := by
    have e : A * A = a * a := by dsimp [A]; grind
    rw [e]; simpa [B] using has
  have hC2 : 2 * (D * D) ≤ C * C := by
    have e : D * D = d * d := by dsimp [D]; grind
    rw [e]; simpa [C] using hds
  by_cases hT : 0 ≤ b + d
  · have hDB : D ≤ B := by dsimp [B, D]; grind
    by_cases hS : 0 ≤ a + c
    · exact q2Nonneg_mk_first hT (Or.inl hS)
    · have hSneg : a + c < 0 := Rat.not_le.mp hS
      have hCA : C ≤ A := by dsimp [A, C]; grind
      have hdiff := rat_diff_sq_le_two hC0 hD0 hA2 hC2 hCA hDB
      have hsq : (a + c) * (a + c) ≤ 2 * ((b + d) * (b + d)) := by
        have e1 : (A - C) * (A - C) = (a + c) * (a + c) := by dsimp [A, C]; grind
        have e2 : (B - D) * (B - D) = (b + d) * (b + d) := by dsimp [B, D]; grind
        rwa [e1, e2] at hdiff
      exact q2Nonneg_mk_first hT (Or.inr hsq)
  · have hTneg : b + d < 0 := Rat.not_le.mp hT
    have hBDlt : B < D := by dsimp [B, D]; grind
    have hBltD : B * B < D * D := rat_sq_lt_sq_of_lt hB0 hBDlt
    have h2Blt2D : 2 * (B * B) < 2 * (D * D) :=
      Rat.mul_lt_mul_of_pos_left hBltD (by decide : (0 : Rat) < 2)
    have hltAC : A * A < C * C := by
      have h1 := rat_le_lt_trans hA2 h2Blt2D
      exact rat_lt_le_trans h1 hC2
    have hCgtA : A < C := by
      have hnot : ¬ C ≤ A := by
        intro hle
        have hsqle := rat_sq_le_sq_of_le_of_nonneg hC0 hle
        exact (Rat.not_lt.mpr hsqle) hltAC
      exact Rat.not_le.mp hnot
    have hdiff := rat_diff_sq_ge_two hA0 hB0 hA2 hC2
      (Rat.le_of_lt hCgtA) (Rat.le_of_lt hBDlt)
    have hsq : 2 * ((b + d) * (b + d)) ≤ (a + c) * (a + c) := by
      have e1 : (D - B) * (D - B) = (b + d) * (b + d) := by dsimp [B, D]; grind
      have e2 : (C - A) * (C - A) = (a + c) * (a + c) := by dsimp [A, C]; grind
      rwa [e1, e2] at hdiff
    have hSpos : 0 < a + c := by dsimp [A, C] at hCgtA; grind
    exact q2Nonneg_mk_second hTneg hSpos hsq

theorem q2Nonneg_add {x y : Q2} (hx : q2Nonneg x) (hy : q2Nonneg y) :
    q2Nonneg (q2Add x y) := by
  rcases x with ⟨a, b⟩
  rcases y with ⟨c, d⟩
  dsimp [q2Add]
  have hswap : (a + c, b + d) = (c + a, d + b) := by apply Prod.ext <;> grind
  rcases q2Nonneg_cases (a, b) hx with hA | hB | hC
  · rcases q2Nonneg_cases (c, d) hy with hA' | hB' | hC'
    · exact q2Nonneg_mk_first (by grind) (Or.inl (by grind))
    · exact q2Nonneg_add_caseAB hA.1 hA.2 hB'.1 hB'.2.1 hB'.2.2
    · exact q2Nonneg_add_caseAC hA.1 hA.2 hC'.1 hC'.2.1 hC'.2.2
  · rcases q2Nonneg_cases (c, d) hy with hA' | hB' | hC'
    · rw [hswap]
      exact q2Nonneg_add_caseAB hA'.1 hA'.2 hB.1 hB.2.1 hB.2.2
    · exact q2Nonneg_add_caseBB hB.1 hB.2.1 hB.2.2 hB'.1 hB'.2.1 hB'.2.2
    · exact q2Nonneg_add_caseBC hB.1 hB.2.1 hB.2.2 hC'.1 hC'.2.1 hC'.2.2
  · rcases q2Nonneg_cases (c, d) hy with hA' | hB' | hC'
    · rw [hswap]
      exact q2Nonneg_add_caseAC hA'.1 hA'.2 hC.1 hC.2.1 hC.2.2
    · rw [hswap]
      exact q2Nonneg_add_caseBC hB'.1 hB'.2.1 hB'.2.2 hC.1 hC.2.1 hC.2.2
    · exact q2Nonneg_add_caseCC hC.1 hC.2.1 hC.2.2 hC'.1 hC'.2.1 hC'.2.2


theorem q2Norm_mul (x y : Q2) :
    q2Norm (q2Mul x y) = q2Norm x * q2Norm y := by
  rcases x with ⟨a, b⟩
  rcases y with ⟨c, d⟩
  dsimp [q2Norm, q2Mul]
  grind

theorem q2Nonneg_iff_sign (x : Q2) :
    q2Nonneg x ↔
      (0 < q2Norm x ∧ 0 < x.1) ∨
      (q2Norm x < 0 ∧ 0 < x.2) ∨
      x = q2Zero := by
  constructor
  · intro h
    rcases x with ⟨a, b⟩
    rcases q2Nonneg_cases (a, b) h with hA | hB | hC
    · by_cases hx0 : (a, b) = q2Zero
      · exact Or.inr (Or.inr hx0)
      · rcases hA with ⟨ha, hb⟩
        have hNne : q2Norm (a, b) ≠ 0 := q2Norm_ne_zero hx0
        rcases Rat.le_total (a := 0) (b := q2Norm (a, b)) with hN | hN
        · have hNpos : 0 < q2Norm (a, b) :=
            Rat.lt_of_le_of_ne hN (by intro h0; exact hNne h0.symm)
          by_cases ha0 : a = 0
          · have hbpos : 0 < b := by
              by_cases hb0 : b = 0
              · exact False.elim (hx0 (by apply Prod.ext <;> simp [q2Zero, ha0, hb0]))
              · exact Rat.lt_of_le_of_ne hb (by intro h0; exact hb0 h0.symm)
            have hNneg : q2Norm (a, b) < 0 := by
              dsimp [q2Norm] at hNpos ⊢
              rw [ha0] at hNpos ⊢
              have hb2 : 0 < b * b := rat_sq_pos_of_ne (by intro h0; rw [h0] at hbpos; exact Rat.lt_irrefl hbpos)
              have : 0 < 2 * (b * b) := Rat.mul_pos (by decide) hb2
              grind
            exact False.elim ((Rat.not_lt.mpr (Rat.le_of_lt hNpos)) hNneg)
          · have hapos : 0 < a := Rat.lt_of_le_of_ne ha (by intro h0; exact ha0 h0.symm)
            exact Or.inl ⟨hNpos, hapos⟩
        · have hNneg : q2Norm (a, b) < 0 := Rat.lt_of_le_of_ne hN hNne
          have hbpos : 0 < b := by
            by_cases hb0 : b = 0
            · have ha0 : a = 0 := by
                have hle : a * a ≤ 0 := by
                  have hlt : a * a < 0 := by
                    have h := hNneg
                    dsimp [q2Norm] at h
                    rw [hb0] at h
                    have h2 : 2 * (0 * 0) = (0 : Rat) := by simp
                    rw [h2] at h
                    have e : a * a - 0 = a * a := by grind
                    rwa [e] at h
                  exact Rat.le_of_lt hlt
                have h0 := Rat.le_antisymm hle (rat_sq_nonneg a)
                rcases Rat.mul_eq_zero.mp h0 with h | h
                · exact h
                · exact h
              exact False.elim (hx0 (by apply Prod.ext <;> simp [q2Zero, ha0, hb0]))
            · exact Rat.lt_of_le_of_ne hb (by intro h0; exact hb0 h0.symm)
          exact Or.inr (Or.inl ⟨hNneg, hbpos⟩)
    · -- B
      rcases hB with ⟨haneg, hb, has⟩
      have hNle : q2Norm (a, b) ≤ 0 := by dsimp [q2Norm]; grind
      have hx0 : (a, b) ≠ q2Zero := by
        intro h0
        have h := congrArg Prod.fst h0
        simp at h
        rw [h] at haneg
        exact Rat.lt_irrefl haneg
      have hNne := q2Norm_ne_zero hx0
      have hNneg : q2Norm (a, b) < 0 :=
        Rat.lt_of_le_of_ne hNle (by intro h0; exact hNne h0)
      have hbpos : 0 < b := by
        by_cases hb0 : b = 0
        · have : a * a ≤ 0 := by simpa [hb0] using has
          have h0 := Rat.le_antisymm this (rat_sq_nonneg a)
          rcases Rat.mul_eq_zero.mp h0 with h | h
          · rw [h] at haneg; exact False.elim (Rat.lt_irrefl haneg)
          · exact False.elim (by rw [h] at haneg; exact Rat.lt_irrefl haneg)
        · exact Rat.lt_of_le_of_ne hb (by intro h0; exact hb0 h0.symm)
      exact Or.inr (Or.inl ⟨hNneg, hbpos⟩)
    · -- C
      rcases hC with ⟨ha, hbneg, hcs⟩
      have hNge : 0 ≤ q2Norm (a, b) := by dsimp [q2Norm]; grind
      have hx0 : (a, b) ≠ q2Zero := by
        intro h0
        have h := congrArg Prod.snd h0
        simp at h
        rw [h] at hbneg
        exact Rat.lt_irrefl hbneg
      have hNne := q2Norm_ne_zero hx0
      have hNpos : 0 < q2Norm (a, b) :=
        Rat.lt_of_le_of_ne hNge (by intro h0; exact hNne h0.symm)
      have hapos : 0 < a := by
        by_cases ha0 : a = 0
        · have : 2 * (b * b) ≤ 0 := by simpa [ha0] using hcs
          have hb2nonneg := rat_sq_nonneg b
          have hb2le : b * b ≤ 0 := by
            have h := Rat.le_of_mul_le_mul_left (by simpa using this : 2 * (b * b) ≤ 2 * 0)
              (by decide : (0 : Rat) < 2)
            simpa using h
          have h0 := Rat.le_antisymm hb2le hb2nonneg
          rcases Rat.mul_eq_zero.mp h0 with h | h
          · rw [h] at hbneg; exact False.elim (Rat.lt_irrefl hbneg)
          · exact False.elim (by rw [h] at hbneg; exact Rat.lt_irrefl hbneg)
        · exact Rat.lt_of_le_of_ne ha (by intro h0; exact ha0 h0.symm)
      exact Or.inl ⟨hNpos, hapos⟩
  · intro h
    rcases h with ⟨hNpos, hapos⟩ | ⟨hNneg, hbpos⟩ | hx0
    · rcases x with ⟨a, b⟩
      dsimp at hNpos hapos ⊢
      by_cases hb : 0 ≤ b
      · exact q2Nonneg_mk_first hb (Or.inl (Rat.le_of_lt hapos))
      · have hbneg : b < 0 := Rat.not_le.mp hb
        have hgt : 2 * (b * b) < a * a := by dsimp [q2Norm] at hNpos; grind
        exact q2Nonneg_mk_second hbneg hapos (Rat.le_of_lt hgt)
    · rcases x with ⟨a, b⟩
      dsimp at hNneg hbpos ⊢
      by_cases ha : 0 ≤ a
      · exact q2Nonneg_mk_first (Rat.le_of_lt hbpos) (Or.inl ha)
      · have haneq : a < 0 := Rat.not_le.mp ha
        have hlt : a * a < 2 * (b * b) := by dsimp [q2Norm] at hNneg; grind
        exact q2Nonneg_mk_first (Rat.le_of_lt hbpos) (Or.inr (Rat.le_of_lt hlt))
    · rw [hx0]
      exact q2Nonneg_zero


theorem rat_lt_of_sq_lt_sq {x y : Rat} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : x * x < y * y) : x < y := by
  have hle := rat_le_of_sq_le_sq hx hy (Rat.le_of_lt h)
  exact Rat.lt_of_le_of_ne hle (by
    intro hxy
    rw [hxy] at h
    exact Rat.lt_irrefl h)

theorem rat_mul_lt_mul_of_nonneg {a b c d : Rat}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hac : a < c) (hbd : b < d) :
    a * b < c * d := by
  have hc : 0 < c := rat_le_lt_trans ha hac
  have h1 : a * b ≤ c * b := Rat.mul_le_mul_of_nonneg_right (Rat.le_of_lt hac) hb
  have h2 : c * b < c * d := Rat.mul_lt_mul_of_pos_left hbd hc
  exact rat_le_lt_trans h1 h2

theorem q2RealPos_pp {a b c d : Rat}
    (ha : 0 < a) (hc : 0 < c)
    (h1 : 2 * (b * b) < a * a) (h2 : 2 * (d * d) < c * c) :
    0 < a * c + 2 * (b * d) := by
  have hac : 0 < a * c := Rat.mul_pos ha hc
  by_cases hbd : 0 ≤ b * d
  · have h2bd : 0 ≤ 2 * (b * d) := Rat.mul_nonneg (by decide) hbd
    grind
  · have hbdneg : b * d < 0 := Rat.not_le.mp hbd
    let z := -(2 * (b * d))
    have hzpos : 0 < z := by
      have h := Rat.neg_lt_neg hbdneg
      dsimp [z]
      grind
    have h4 : (2 * (b * d)) * (2 * (b * d)) < (a * c) * (a * c) := by
      have hb2 : 0 ≤ 2 * (b * b) :=
        Rat.mul_nonneg (by decide) (rat_sq_nonneg b)
      have hd2 : 0 ≤ 2 * (d * d) :=
        Rat.mul_nonneg (by decide) (rat_sq_nonneg d)
      have hstrict := rat_mul_lt_mul_of_nonneg hb2 hd2 h1 h2
      have eL : (2 * (b * d)) * (2 * (b * d)) =
          (2 * (b * b)) * (2 * (d * d)) := by grind
      have eR : (a * c) * (a * c) = (a * a) * (c * c) := by grind
      rwa [eL, eR]
    have hzsq : z * z < (a * c) * (a * c) := by
      have e : z * z = (2 * (b * d)) * (2 * (b * d)) := by dsimp [z]; grind
      rwa [e]
    have hzlt : z < a * c :=
      rat_lt_of_sq_lt_sq (Rat.le_of_lt hzpos) (Rat.le_of_lt hac) hzsq
    dsimp [z] at hzlt
    grind

theorem q2ImagPos_pn {a b c d : Rat}
    (ha : 0 < a) (hd : 0 < d)
    (h1 : 2 * (b * b) < a * a) (h2 : c * c < 2 * (d * d)) :
    0 < a * d + b * c := by
  have had : 0 < a * d := Rat.mul_pos ha hd
  by_cases hbc : 0 ≤ b * c
  · grind
  · have hbcneg : b * c < 0 := Rat.not_le.mp hbc
    have hbne : b ≠ 0 := by
      intro h0
      rw [h0, Rat.zero_mul] at hbcneg
      exact Rat.lt_irrefl hbcneg
    have hcne : c ≠ 0 := by
      intro h0
      rw [h0, Rat.mul_zero] at hbcneg
      exact Rat.lt_irrefl hbcneg
    have hb2pos : 0 < b * b := rat_sq_pos_of_ne hbne
    have hd2pos : 0 < d * d := rat_sq_pos_of_ne (Rat.ne_of_gt hd)
    have hA : (b * b) * (c * c) < (b * b) * (2 * (d * d)) :=
      Rat.mul_lt_mul_of_pos_left h2 hb2pos
    have hB0 : (2 * (b * b)) * (d * d) < (a * a) * (d * d) :=
      Rat.mul_lt_mul_of_pos_right h1 hd2pos
    have hB : (b * b) * (2 * (d * d)) < (a * a) * (d * d) := by
      have e : (b * b) * (2 * (d * d)) = (2 * (b * b)) * (d * d) := by grind
      rwa [e]
    have hsq : (b * c) * (b * c) < (a * d) * (a * d) := by
      have eL : (b * c) * (b * c) = (b * b) * (c * c) := by grind
      have eR : (a * d) * (a * d) = (a * a) * (d * d) := by grind
      rw [eL, eR]
      exact rat_lt_le_trans hA (Rat.le_of_lt hB)
    let z := -(b * c)
    have hzpos : 0 < z := by
      have h := Rat.neg_lt_neg hbcneg
      dsimp [z]
      grind
    have hzsq : z * z < (a * d) * (a * d) := by
      have e : z * z = (b * c) * (b * c) := by dsimp [z]; grind
      rwa [e]
    have hzlt : z < a * d :=
      rat_lt_of_sq_lt_sq (Rat.le_of_lt hzpos) (Rat.le_of_lt had) hzsq
    dsimp [z] at hzlt
    grind

theorem q2RealPos_nn {a b c d : Rat}
    (hb : 0 < b) (hd : 0 < d)
    (h1 : a * a < 2 * (b * b)) (h2 : c * c < 2 * (d * d)) :
    0 < a * c + 2 * (b * d) := by
  have h2bd : 0 < 2 * (b * d) :=
    Rat.mul_pos (by decide) (Rat.mul_pos hb hd)
  by_cases hac : 0 ≤ a * c
  · grind
  · have hacneg : a * c < 0 := Rat.not_le.mp hac
    have hane : a ≠ 0 := by
      intro h0
      rw [h0, Rat.zero_mul] at hacneg
      exact Rat.lt_irrefl hacneg
    have hcne : c ≠ 0 := by
      intro h0
      rw [h0, Rat.mul_zero] at hacneg
      exact Rat.lt_irrefl hacneg
    have hc2pos : 0 < c * c := rat_sq_pos_of_ne hcne
    have hb2pos : 0 < 2 * (b * b) :=
      Rat.mul_pos (by decide) (rat_sq_pos_of_ne (Rat.ne_of_gt hb))
    have hA : (a * a) * (c * c) < (2 * (b * b)) * (c * c) :=
      Rat.mul_lt_mul_of_pos_right h1 hc2pos
    have hB : (2 * (b * b)) * (c * c) <
        (2 * (b * b)) * (2 * (d * d)) :=
      Rat.mul_lt_mul_of_pos_left h2 hb2pos
    have hsq : (a * c) * (a * c) < (2 * (b * d)) * (2 * (b * d)) := by
      have eL : (a * c) * (a * c) = (a * a) * (c * c) := by grind
      have eR : (2 * (b * d)) * (2 * (b * d)) =
          (2 * (b * b)) * (2 * (d * d)) := by grind
      rw [eL, eR]
      exact rat_lt_le_trans hA (Rat.le_of_lt hB)
    let z := -(a * c)
    have hzpos : 0 < z := by
      have h := Rat.neg_lt_neg hacneg
      dsimp [z]
      grind
    have hzsq : z * z < (2 * (b * d)) * (2 * (b * d)) := by
      have e : z * z = (a * c) * (a * c) := by dsimp [z]; grind
      rwa [e]
    have hzlt : z < 2 * (b * d) :=
      rat_lt_of_sq_lt_sq (Rat.le_of_lt hzpos) (Rat.le_of_lt h2bd) hzsq
    dsimp [z] at hzlt
    grind

theorem q2Nonneg_mul_pp {a b c d : Rat}
    (ha : 0 < a) (hxN : 0 < a * a - 2 * (b * b))
    (hc : 0 < c) (hyN : 0 < c * c - 2 * (d * d)) :
    q2Nonneg (q2Mul (a, b) (c, d)) := by
  have h1 : 2 * (b * b) < a * a := by grind
  have h2 : 2 * (d * d) < c * c := by grind
  have hnorm : 0 < q2Norm (q2Mul (a, b) (c, d)) := by
    rw [q2Norm_mul]
    exact Rat.mul_pos hxN hyN
  have hreal : 0 < (q2Mul (a, b) (c, d)).1 := by
    dsimp [q2Mul]
    exact q2RealPos_pp ha hc h1 h2
  exact (q2Nonneg_iff_sign _).mpr (Or.inl ⟨hnorm, hreal⟩)

theorem q2Nonneg_mul_pn {a b c d : Rat}
    (ha : 0 < a) (hxN : 0 < a * a - 2 * (b * b))
    (hd : 0 < d) (hyN : c * c - 2 * (d * d) < 0) :
    q2Nonneg (q2Mul (a, b) (c, d)) := by
  have h1 : 2 * (b * b) < a * a := by grind
  have h2 : c * c < 2 * (d * d) := by grind
  have hnorm : q2Norm (q2Mul (a, b) (c, d)) < 0 := by
    rw [q2Norm_mul]
    exact (Rat.mul_neg_iff_of_pos_left hxN).mpr hyN
  have himag : 0 < (q2Mul (a, b) (c, d)).2 := by
    dsimp [q2Mul]
    exact q2ImagPos_pn ha hd h1 h2
  exact (q2Nonneg_iff_sign _).mpr (Or.inr (Or.inl ⟨hnorm, himag⟩))

theorem q2Nonneg_mul_nn {a b c d : Rat}
    (hb : 0 < b) (hxN : a * a - 2 * (b * b) < 0)
    (hd : 0 < d) (hyN : c * c - 2 * (d * d) < 0) :
    q2Nonneg (q2Mul (a, b) (c, d)) := by
  have h1 : a * a < 2 * (b * b) := by grind
  have h2 : c * c < 2 * (d * d) := by grind
  have hnorm : 0 < q2Norm (q2Mul (a, b) (c, d)) := by
    rw [q2Norm_mul]
    have hnx : 0 < -(a * a - 2 * (b * b)) := by
      have h := Rat.neg_lt_neg hxN
      simpa using h
    have hny : 0 < -(c * c - 2 * (d * d)) := by
      have h := Rat.neg_lt_neg hyN
      simpa using h
    have hpos := Rat.mul_pos hnx hny
    have e : (-(a * a - 2 * (b * b))) * (-(c * c - 2 * (d * d))) =
        (a * a - 2 * (b * b)) * (c * c - 2 * (d * d)) := by grind
    rwa [e] at hpos
  have hreal : 0 < (q2Mul (a, b) (c, d)).1 := by
    dsimp [q2Mul]
    exact q2RealPos_nn hb hd h1 h2
  exact (q2Nonneg_iff_sign _).mpr (Or.inl ⟨hnorm, hreal⟩)

theorem q2Nonneg_mul {x y : Q2} (hx : q2Nonneg x) (hy : q2Nonneg y) :
    q2Nonneg (q2Mul x y) := by
  rcases x with ⟨a, b⟩
  rcases y with ⟨c, d⟩
  have hxS := (q2Nonneg_iff_sign (a, b)).mp hx
  have hyS := (q2Nonneg_iff_sign (c, d)).mp hy
  dsimp [q2Norm, q2Zero] at hxS hyS
  have hcomm : q2Mul (a, b) (c, d) = q2Mul (c, d) (a, b) := by
    apply Prod.ext <;> dsimp [q2Mul] <;> grind
  rcases hxS with hxP | hxN | hxZ
  · rcases hyS with hyP | hyN | hyZ
    · exact q2Nonneg_mul_pp hxP.2 hxP.1 hyP.2 hyP.1
    · exact q2Nonneg_mul_pn hxP.2 hxP.1 hyN.2 hyN.1
    · rw [hyZ]
      have hz : q2Mul (a, b) (0, 0) = q2Zero := by
        apply Prod.ext <;> dsimp [q2Mul, q2Zero] <;> grind
      rw [hz]
      exact q2Nonneg_zero
  · rcases hyS with hyP | hyN | hyZ
    · rw [hcomm]
      exact q2Nonneg_mul_pn hyP.2 hyP.1 hxN.2 hxN.1
    · exact q2Nonneg_mul_nn hxN.2 hxN.1 hyN.2 hyN.1
    · rw [hyZ]
      have hz : q2Mul (a, b) (0, 0) = q2Zero := by
        apply Prod.ext <;> dsimp [q2Mul, q2Zero] <;> grind
      rw [hz]
      exact q2Nonneg_zero
  · rw [hxZ]
    have hz : q2Mul (0, 0) (c, d) = q2Zero := by
      apply Prod.ext <;> dsimp [q2Mul, q2Zero] <;> grind
    rw [hz]
    exact q2Nonneg_zero

theorem q2Norm_inv {x : Q2} (hx : x ≠ q2Zero) :
    q2Norm (q2Inv x) = (q2Norm x)⁻¹ := by
  have h := q2Norm_mul (q2Inv x) x
  rw [q2Inv_mul_cancel hx] at h
  have h1 : q2Norm x * q2Norm (q2Inv x) = 1 := by
    dsimp [q2One] at h
    have hnormOne : q2Norm (1, 0) = 1 := by dsimp [q2Norm]; grind
    rw [hnormOne] at h
    rw [Rat.mul_comm]
    exact h.symm
  exact (Rat.inv_eq_of_mul_eq_one h1).symm

theorem rat_inv_neg {a : Rat} (ha : a < 0) : a⁻¹ < 0 := by
  have hna : 0 < -a := by
    have h := Rat.neg_lt_neg ha
    simpa using h
  have hinvpos : 0 < (-a)⁻¹ := Rat.inv_pos.mpr hna
  have hneg : (-a)⁻¹ = -(a⁻¹) := by
    apply Rat.inv_eq_of_mul_eq_one
    have hm := Rat.mul_inv_cancel a (Rat.ne_of_lt ha)
    grind
  rw [hneg] at hinvpos
  have h := Rat.neg_lt_neg hinvpos
  simpa using h

theorem q2Inv_nonneg {x : Q2} (hx : q2Nonneg x) (hxne : x ≠ q2Zero) :
    q2Nonneg (q2Inv x) := by
  have hsign := (q2Nonneg_iff_sign x).mp hx
  rcases hsign with ⟨hNpos, hapos⟩ | ⟨hNneg, hbpos⟩ | hx0
  · apply (q2Nonneg_iff_sign (q2Inv x)).mpr
    left
    constructor
    · rw [q2Norm_inv hxne]
      exact Rat.inv_pos.mpr hNpos
    · unfold q2Inv
      rw [dif_neg hxne]
      dsimp
      rw [Rat.div_def]
      exact Rat.mul_pos hapos (Rat.inv_pos.mpr hNpos)
  · apply (q2Nonneg_iff_sign (q2Inv x)).mpr
    right
    left
    constructor
    · rw [q2Norm_inv hxne]
      exact rat_inv_neg hNneg
    · unfold q2Inv
      rw [dif_neg hxne]
      dsimp
      rw [Rat.div_def]
      have hnbneg : -x.2 < 0 := by
        have h := Rat.neg_lt_neg hbpos
        simpa using h
      have hnbpos : 0 < -(-x.2) := by
        have h := Rat.neg_lt_neg hnbneg
        simpa using h
      have hinvneg : (q2Norm x)⁻¹ < 0 := rat_inv_neg hNneg
      have hinvpos : 0 < -((q2Norm x)⁻¹) := by
        have h := Rat.neg_lt_neg hinvneg
        simpa using h
      have hprod := Rat.mul_pos hnbpos hinvpos
      have e : (-(-x.2)) * (-(q2Norm x)⁻¹) =
          (-x.2) * (q2Norm x)⁻¹ := by grind
      rwa [e] at hprod
  · exact False.elim (hxne hx0)

def q2Le (x y : Q2) : Prop := q2Nonneg (q2Add y (q2Neg x))

theorem q2Le_refl (x : Q2) : q2Le x x := by
  have heq : q2Add x (q2Neg x) = q2Zero := by
    apply Prod.ext <;> dsimp [q2Add, q2Neg, q2Zero] <;> grind
  show q2Nonneg (q2Add x (q2Neg x))
  rw [heq]
  exact q2Nonneg_zero

theorem q2Le_trans {x y z : Q2} (hxy : q2Le x y) (hyz : q2Le y z) :
    q2Le x z := by
  have hsum := q2Nonneg_add hxy hyz
  have heq : q2Add (q2Add y (q2Neg x)) (q2Add z (q2Neg y)) =
      q2Add z (q2Neg x) := by
    apply Prod.ext <;> dsimp [q2Add, q2Neg] <;> grind
  show q2Nonneg (q2Add z (q2Neg x))
  rwa [← heq]

theorem q2Le_total (x y : Q2) : q2Le x y ∨ q2Le y x := by
  have h := q2Nonneg_neg_or (q2Add y (q2Neg x))
  rcases h with h | h
  · left
    exact h
  · right
    have heq : q2Neg (q2Add y (q2Neg x)) = q2Add x (q2Neg y) := by
      apply Prod.ext <;> dsimp [q2Add, q2Neg] <;> grind
    rw [heq] at h
    exact h

theorem q2Le_add {a b c d : Q2} (h1 : q2Le a b) (h2 : q2Le c d) :
    q2Le (q2Add a c) (q2Add b d) := by
  have hsum := q2Nonneg_add h1 h2
  have heq : q2Add (q2Add b (q2Neg a)) (q2Add d (q2Neg c)) =
      q2Add (q2Add b d) (q2Neg (q2Add a c)) := by
    apply Prod.ext <;> dsimp [q2Add, q2Neg] <;> grind
  show q2Nonneg (q2Add (q2Add b d) (q2Neg (q2Add a c)))
  rwa [← heq]

theorem q2Le_mul_left {a b c : Q2} (h : q2Le a b) (hc : q2Le q2Zero c) :
    q2Le (q2Mul c a) (q2Mul c b) := by
  have hc' : q2Nonneg c := by
    have hc'' : q2Nonneg (q2Add c (q2Neg q2Zero)) := hc
    have heq : q2Add c (q2Neg q2Zero) = c := by
      apply Prod.ext <;> dsimp [q2Add, q2Neg, q2Zero] <;> grind
    rwa [heq] at hc''
  let d := q2Add b (q2Neg a)
  have hd : q2Nonneg d := h
  have hprod : q2Nonneg (q2Mul c d) := q2Nonneg_mul hc' hd
  have heq : q2Add (q2Mul c b) (q2Neg (q2Mul c a)) = q2Mul c d := by
    apply Prod.ext <;> dsimp [q2Mul, q2Add, q2Neg, d] <;> grind
  show q2Nonneg (q2Add (q2Mul c b) (q2Neg (q2Mul c a)))
  rw [heq]
  exact hprod

def q2OrderedField : OrderedField where
  ring := q2CRing
  le := q2Le
  le_refl := q2Le_refl
  le_trans := fun h1 h2 => q2Le_trans h1 h2
  le_total := q2Le_total
  add_le_add := fun h1 h2 => q2Le_add h1 h2
  mul_le_mul_of_nonneg_left := fun h1 h2 => q2Le_mul_left h1 h2
  zero_le_one := by
    have heq : q2Add q2One (q2Neg q2Zero) = (1, 0) := by
      apply Prod.ext <;> dsimp [q2Add, q2Neg, q2Zero, q2One] <;> grind
    show q2Nonneg (q2Add q2One (q2Neg q2Zero))
    rw [heq]
    exact q2Nonneg_one
  inv := q2Inv
  inv_mul_cancel := fun x hx => q2Inv_mul_cancel hx
  inv_nonneg := by
    intro x hx hne
    have hx' : q2Nonneg x := by
      have hx'' : q2Nonneg (q2Add x (q2Neg q2Zero)) := hx
      have heq : q2Add x (q2Neg q2Zero) = x := by
        apply Prod.ext <;> dsimp [q2Add, q2Neg, q2Zero] <;> grind
      rwa [heq] at hx''
    have h := q2Inv_nonneg hx' hne
    have heq : q2Add (q2Inv x) (q2Neg q2Zero) = q2Inv x := by
      apply Prod.ext <;> dsimp [q2Add, q2Neg, q2Zero] <;> grind
    show q2Nonneg (q2Add (q2Inv x) (q2Neg q2Zero))
    rw [heq]
    exact h
  ofInt_le_ofInt := by
    intro a b hab
    have heq : q2Add (q2OfInt b) (q2Neg (q2OfInt a)) =
        (((b - a : Int) : Rat), 0) := by
      apply Prod.ext
      · dsimp [q2Add, q2Neg, q2OfInt]
        rw [Rat.intCast_sub]
        grind
      · dsimp [q2Add, q2Neg, q2OfInt]
        grind
    show q2Nonneg (q2Add (q2OfInt b) (q2Neg (q2OfInt a)))
    rw [heq]
    exact q2Nonneg_zero_coord (Rat.intCast_nonneg.mpr (by omega))
  ofInt_inj := by
    intro a b h
    have hfirst : ((a : Rat)) = ((b : Rat)) := congrArg Prod.fst h
    exact Rat.intCast_inj.mp hfirst


theorem q2Nonneg_neg_eq_zero {v : Q2}
    (h1 : q2Nonneg v) (h2 : q2Nonneg (q2Neg v)) : v = q2Zero := by
  rcases v with ⟨a, b⟩
  have h1s := (q2Nonneg_iff_sign (a, b)).mp h1
  have h2s := (q2Nonneg_iff_sign (q2Neg (a, b))).mp h2
  dsimp [q2Norm, q2Neg, q2Zero] at h1s h2s
  have hNneg : (-a) * (-a) - 2 * ((-b) * (-b)) = a * a - 2 * (b * b) := by grind
  rw [hNneg] at h2s
  rcases h1s with h1P | h1N | h1Z
  · rcases h2s with h2P | h2N | h2Z
    · have hneg : -a < 0 := by
        have h := Rat.neg_lt_neg h1P.2
        simpa using h
      exact False.elim ((Rat.not_lt.mpr (Rat.le_of_lt hneg)) h2P.2)
    · exact False.elim ((Rat.not_lt.mpr (Rat.le_of_lt h1P.1)) h2N.1)
    · have hfst := congrArg Prod.fst h2Z
      have hsnd := congrArg Prod.snd h2Z
      simp at hfst hsnd
      have ha0 : a = 0 := by grind
      have hb0 : b = 0 := by grind
      apply Prod.ext <;> simp [q2Zero, ha0, hb0]
  · rcases h2s with h2P | h2N | h2Z
    · exact False.elim ((Rat.not_lt.mpr (Rat.le_of_lt h2P.1)) h1N.1)
    · have hneg : -b < 0 := by
        have h := Rat.neg_lt_neg h1N.2
        simpa using h
      exact False.elim ((Rat.not_lt.mpr (Rat.le_of_lt hneg)) h2N.2)
    · have hfst := congrArg Prod.fst h2Z
      have hsnd := congrArg Prod.snd h2Z
      simp at hfst hsnd
      have ha0 : a = 0 := by grind
      have hb0 : b = 0 := by grind
      apply Prod.ext <;> simp [q2Zero, ha0, hb0]
  · exact h1Z

theorem q2Le_antisymm {x y : Q2} (hxy : q2Le x y) (hyx : q2Le y x) : x = y := by
  let d := q2Add y (q2Neg x)
  have hd : q2Nonneg d := hxy
  have hnd : q2Nonneg (q2Neg d) := by
    have heq : q2Neg d = q2Add x (q2Neg y) := by
      apply Prod.ext <;> dsimp [d, q2Add, q2Neg] <;> grind
    rw [heq]
    exact hyx
  have hzero : d = q2Zero := q2Nonneg_neg_eq_zero hd hnd
  have hy : y = q2Add x d := by
    apply Prod.ext <;> dsimp [d, q2Add, q2Neg, q2Zero] <;> grind
  rw [hzero] at hy
  rw [hy]
  apply Prod.ext <;> dsimp [q2Add, q2Zero] <;> grind

end FixedPoint
