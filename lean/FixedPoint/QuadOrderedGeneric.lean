/-
  FixedPoint/QuadOrderedGeneric.lean

  Generic ordered quadratic extension construction.  The norm
  multiplicativity identity is taken as a hypothesis; concrete
  instantiations supply it by computation in their base ring.
-/

import FixedPoint.OrderedQuadField

namespace FixedPoint

namespace QuadOFG

variable {F : LinearOrderedField} {a : F.ring.R}

abbrev Q (F : LinearOrderedField) (a : F.ring.R) := QuadExt F.ring a

def norm (x : Q F a) : F.ring.R :=
  F.ring.add (F.ring.mul x.re x.re)
    (F.ring.neg (F.ring.mul a (F.ring.mul x.im x.im)))

def nonneg (x : Q F a) : Prop :=
  (F.le F.ring.zero x.im ∧
    (F.le F.ring.zero x.re ∨
      F.le (F.ring.mul x.re x.re) (F.ring.mul a (F.ring.mul x.im x.im)))) ∨
  (LinearOrderedField.lt F x.im F.ring.zero ∧
    LinearOrderedField.lt F F.ring.zero x.re ∧
    F.le (F.ring.mul a (F.ring.mul x.im x.im))
      (F.ring.mul x.re x.re))

def le (x y : Q F a) : Prop :=
  nonneg (QuadExt.add y (QuadExt.neg x))

theorem nonneg_zero : nonneg (QuadExt.zero : Q F a) := by
  left
  constructor
  · exact F.le_refl F.ring.zero
  · left
    exact F.le_refl F.ring.zero

theorem nonneg_mk_first {x : Q F a}
    (hb : F.le F.ring.zero x.im)
    (h : F.le F.ring.zero x.re ∨
      F.le (F.ring.mul x.re x.re) (F.ring.mul a (F.ring.mul x.im x.im))) :
    nonneg x :=
  Or.inl ⟨hb, h⟩

theorem nonneg_mk_second {x : Q F a}
    (hb : LinearOrderedField.lt F x.im F.ring.zero)
    (ha : LinearOrderedField.lt F F.ring.zero x.re)
    (h : F.le (F.ring.mul a (F.ring.mul x.im x.im))
      (F.ring.mul x.re x.re)) :
    nonneg x :=
  Or.inr ⟨hb, ha, h⟩

theorem nonneg_mk_second' {x : Q F a}
    (ha_pos : LinearOrderedField.lt F F.ring.zero a)
    (hb : LinearOrderedField.lt F x.im F.ring.zero)
    (ha : F.le F.ring.zero x.re)
    (h : F.le (F.ring.mul a (F.ring.mul x.im x.im))
      (F.ring.mul x.re x.re)) :
    nonneg x := by
  have hpos : LinearOrderedField.lt F F.ring.zero x.re := by
    refine ⟨ha, ?_⟩
    intro h0
    have hxre : x.re = F.ring.zero := h0.symm
    have hbne : x.im ≠ F.ring.zero := hb.2
    have hb2 := LinearOrderedField.sq_pos_of_ne F hbne
    have ha2 := LinearOrderedField.mul_pos F ha_pos hb2
    have hle0 : F.le (F.ring.mul a (F.ring.mul x.im x.im)) F.ring.zero := by
      have h' := h
      rw [hxre, CRing.zero_mul F.ring] at h'
      exact h'
    exact (LinearOrderedField.not_le_of_gt F ha2) hle0
  exact nonneg_mk_second hb hpos h

theorem nonneg_cases (x : Q F a) (h : nonneg x) :
    (F.le F.ring.zero x.re ∧ F.le F.ring.zero x.im) ∨
    (LinearOrderedField.lt F x.re F.ring.zero ∧ F.le F.ring.zero x.im ∧
      F.le (F.ring.mul x.re x.re) (F.ring.mul a (F.ring.mul x.im x.im))) ∨
    (F.le F.ring.zero x.re ∧ LinearOrderedField.lt F x.im F.ring.zero ∧
      F.le (F.ring.mul a (F.ring.mul x.im x.im)) (F.ring.mul x.re x.re)) := by
  rcases h with ⟨hb, ha | hsq⟩ | ⟨hbneg, ha, hsq⟩
  · exact Or.inl ⟨ha, hb⟩
  · by_cases ha0 : F.le F.ring.zero x.re
    · exact Or.inl ⟨ha0, hb⟩
    · exact Or.inr (Or.inl ⟨LinearOrderedField.lt_of_not_ge F ha0, hb, hsq⟩)
  · exact Or.inr (Or.inr ⟨LinearOrderedField.le_of_lt F ha, hbneg, hsq⟩)


theorem nonneg_add_caseAB (ha_pos : LinearOrderedField.lt F F.ring.zero a)
    {x1 y1 x2 y2 : F.ring.R}
    (hx1 : F.le F.ring.zero x1) (hy1 : F.le F.ring.zero y1)
    (hx2 : LinearOrderedField.lt F x2 F.ring.zero)
    (hy2 : F.le F.ring.zero y2)
    (hsq2 : F.le (F.ring.mul x2 x2) (F.ring.mul a (F.ring.mul y2 y2))) :
    nonneg (⟨F.ring.add x1 x2, F.ring.add y1 y2⟩ : Q F a) := by
  have hy : F.le F.ring.zero (F.ring.add y1 y2) :=
    F.add_nonneg hy1 hy2
  by_cases hsum : F.le F.ring.zero (F.ring.add x1 x2)
  · apply nonneg_mk_first hy
    exact Or.inl hsum
  · have hneg : LinearOrderedField.lt F (F.ring.add x1 x2) F.ring.zero :=
      LinearOrderedField.lt_of_not_ge F hsum
    have hx2le : F.le x2 (F.ring.add x1 x2) := by
      have h := F.add_le_add (F.le_refl x2) hx1
      rwa [F.ring.add_zero x2, F.ring.add_comm x2 x1] at h
    have hsqle : F.le (F.ring.mul (F.ring.add x1 x2) (F.ring.add x1 x2))
        (F.ring.mul x2 x2) :=
      F.sq_le_sq_of_neg hneg hx2 hx2le
    have hy2le : F.le y2 (F.ring.add y1 y2) := by
      have h := F.add_le_add (F.le_refl y2) hy1
      rwa [F.ring.add_zero y2, F.ring.add_comm y2 y1] at h
    have hysq : F.le (F.ring.mul y2 y2)
        (F.ring.mul (F.ring.add y1 y2) (F.ring.add y1 y2)) :=
      F.sq_le_sq_of_le_of_nonneg hy2 hy2le
    have h1 : F.le (F.ring.mul a (F.ring.mul y2 y2))
        (F.ring.mul a (F.ring.mul (F.ring.add y1 y2)
          (F.ring.add y1 y2))) :=
      F.mul_le_mul_of_nonneg_left hysq (LinearOrderedField.le_of_lt F ha_pos)
    have hchain : F.le (F.ring.mul (F.ring.add x1 x2) (F.ring.add x1 x2))
        (F.ring.mul a (F.ring.mul (F.ring.add y1 y2)
          (F.ring.add y1 y2))) :=
      F.le_trans hsqle (F.le_trans hsq2 h1)
    apply nonneg_mk_first hy
    exact Or.inr hchain


theorem diff_sq_le_a (ha_pos : LinearOrderedField.lt F F.ring.zero a)
    {A B C D : F.ring.R}
    (hC0 : F.le F.ring.zero C) (hD0 : F.le F.ring.zero D)
    (hA2 : F.le (F.ring.mul A A) (F.ring.mul a (F.ring.mul B B)))
    (hC2 : F.le (F.ring.mul a (F.ring.mul D D)) (F.ring.mul C C))
    (hCA : F.le C A) (hDB : F.le D B) :
    F.le (F.ring.mul (F.ring.add A (F.ring.neg C))
          (F.ring.add A (F.ring.neg C)))
      (F.ring.mul a (F.ring.mul (F.ring.add B (F.ring.neg D))
          (F.ring.add B (F.ring.neg D)))) := by
  let u := F.ring.add A (F.ring.neg C)
  let v := F.ring.add B (F.ring.neg D)
  change F.le (F.ring.mul u u) (F.ring.mul a (F.ring.mul v v))
  have hu0 : F.le F.ring.zero u := by
    dsimp [u]
    have h := F.add_le_add hCA (F.le_refl (F.ring.neg C))
    rwa [F.ring.add_neg C] at h
  have hv0 : F.le F.ring.zero v := by
    dsimp [v]
    have h := F.add_le_add hDB (F.le_refl (F.ring.neg D))
    rwa [F.ring.add_neg D] at h
  have hAeq : A = F.ring.add C u := by
    dsimp [u]
    rw [F.ring.add_comm C (F.ring.add A (F.ring.neg C)),
      F.ring.add_assoc, F.ring.add_comm (F.ring.neg C) C,
      F.ring.add_neg, F.ring.add_zero]
  have hBeq : B = F.ring.add D v := by
    dsimp [v]
    rw [F.ring.add_comm D (F.ring.add B (F.ring.neg D)),
      F.ring.add_assoc, F.ring.add_comm (F.ring.neg D) D,
      F.ring.add_neg, F.ring.add_zero]
  by_cases hle : F.le (F.ring.mul u u) (F.ring.mul a (F.ring.mul v v))
  · exact hle
  · exfalso
    have hgt : LinearOrderedField.lt F
        (F.ring.mul a (F.ring.mul v v)) (F.ring.mul u u) :=
      LinearOrderedField.lt_of_not_ge F hle
    have hA2' : F.le (F.ring.mul (F.ring.add C u) (F.ring.add C u))
        (F.ring.mul a (F.ring.mul (F.ring.add D v) (F.ring.add D v))) := by
      rw [← hAeq, ← hBeq]
      exact hA2
    have hAexp : F.ring.mul (F.ring.add C u) (F.ring.add C u) =
        F.ring.add (F.ring.mul C C)
          (F.ring.add (F.ring.add (F.ring.mul C u) (F.ring.mul u C))
            (F.ring.mul u u)) := by
      grind [F.ring.add_assoc, F.ring.add_comm, F.ring.mul_assoc,
        F.ring.mul_comm, F.ring.mul_add, cring_add_mul F.ring]
    have hBexp : F.ring.mul a (F.ring.mul (F.ring.add D v) (F.ring.add D v)) =
        F.ring.add (F.ring.mul a (F.ring.mul D D))
          (F.ring.add (F.ring.mul a (F.ring.add (F.ring.mul D v) (F.ring.mul v D)))
            (F.ring.mul a (F.ring.mul v v))) := by
      have hsq : F.ring.mul (F.ring.add D v) (F.ring.add D v) =
          F.ring.add (F.ring.mul D D)
            (F.ring.add (F.ring.add (F.ring.mul D v) (F.ring.mul v D))
              (F.ring.mul v v)) := by
        grind [F.ring.add_assoc, F.ring.add_comm, F.ring.mul_assoc,
          F.ring.mul_comm, F.ring.mul_add, cring_add_mul F.ring]
      rw [hsq]
      grind [F.ring.add_assoc, F.ring.mul_add]
    rw [hAexp, hBexp] at hA2'
    have hCuval : LinearOrderedField.lt F (F.ring.mul C u)
        (F.ring.mul a (F.ring.mul D v)) := by
      by_cases hle2 : F.le (F.ring.mul a (F.ring.mul D v))
          (F.ring.mul C u)
      · exfalso
        have hdbll : F.le
            (F.ring.mul a (F.ring.add (F.ring.mul D v) (F.ring.mul v D)))
            (F.ring.add (F.ring.mul C u) (F.ring.mul u C)) := by
          have htmp := F.add_le_add hle2 hle2
          rw [F.ring.mul_add a (F.ring.mul D v) (F.ring.mul v D),
            F.ring.mul_comm v D, F.ring.mul_comm u C]
          exact htmp
        have hmid : F.le
            (F.ring.add (F.ring.mul a (F.ring.mul D D))
              (F.ring.mul a (F.ring.add (F.ring.mul D v) (F.ring.mul v D))))
            (F.ring.add (F.ring.mul C C)
              (F.ring.add (F.ring.mul C u) (F.ring.mul u C))) :=
          F.add_le_add hC2 hdbll
        have hlt_assoc : LinearOrderedField.lt F
            (F.ring.add (F.ring.add (F.ring.mul a (F.ring.mul D D))
                (F.ring.mul a (F.ring.add (F.ring.mul D v) (F.ring.mul v D))))
              (F.ring.mul a (F.ring.mul v v)))
            (F.ring.add (F.ring.add (F.ring.mul C C)
                (F.ring.add (F.ring.mul C u) (F.ring.mul u C)))
              (F.ring.mul u u)) :=
          F.add_le_lt_add hmid hgt
        have hlt_nested : LinearOrderedField.lt F
            (F.ring.add (F.ring.mul a (F.ring.mul D D))
              (F.ring.add (F.ring.mul a
                  (F.ring.add (F.ring.mul D v) (F.ring.mul v D)))
                (F.ring.mul a (F.ring.mul v v))))
            (F.ring.add (F.ring.mul C C)
              (F.ring.add (F.ring.add (F.ring.mul C u)
                  (F.ring.mul u C)) (F.ring.mul u u))) := by
          have e1 : F.ring.add (F.ring.add (F.ring.mul a (F.ring.mul D D))
                (F.ring.mul a (F.ring.add (F.ring.mul D v) (F.ring.mul v D))))
              (F.ring.mul a (F.ring.mul v v)) =
              F.ring.add (F.ring.mul a (F.ring.mul D D))
                (F.ring.add (F.ring.mul a
                    (F.ring.add (F.ring.mul D v) (F.ring.mul v D)))
                  (F.ring.mul a (F.ring.mul v v))) :=
            F.ring.add_assoc _ _ _
          have e2 : F.ring.add (F.ring.add (F.ring.mul C C)
                (F.ring.add (F.ring.mul C u) (F.ring.mul u C)))
              (F.ring.mul u u) =
              F.ring.add (F.ring.mul C C)
                (F.ring.add (F.ring.add (F.ring.mul C u)
                  (F.ring.mul u C)) (F.ring.mul u u)) :=
            F.ring.add_assoc _ _ _
          rw [e1, e2] at hlt_assoc
          exact hlt_assoc
        exact (LinearOrderedField.not_le_of_gt F hlt_nested) hA2'
      · exact LinearOrderedField.lt_of_not_ge F hle2
    have hCne : C ≠ F.ring.zero := by
      intro hCzero
      have hC2z : F.le (F.ring.mul a (F.ring.mul D D)) F.ring.zero := by
        rwa [hCzero, CRing.zero_mul F.ring] at hC2
      have hDzero : D = F.ring.zero := by
        by_cases hD : D = F.ring.zero
        · exact hD
        · exfalso
          have hD2pos := F.sq_pos_of_ne hD
          have haD2pos := F.mul_pos ha_pos hD2pos
          exact (LinearOrderedField.not_le_of_gt F haD2pos) hC2z
      have hcu0 := hCuval
      rw [hCzero, hDzero] at hcu0
      simp [F.ring.zero_mul, F.ring.mul_zero] at hcu0
      exact (LinearOrderedField.lt_irrefl F F.ring.zero) hcu0
    have hCpos : LinearOrderedField.lt F F.ring.zero C := by
      refine ⟨hC0, ?_⟩
      intro h0
      exact hCne h0.symm
    have hC2pos : LinearOrderedField.lt F F.ring.zero (F.ring.mul C C) :=
      F.sq_pos_of_ne hCne
    have hCu_nonneg : F.le F.ring.zero (F.ring.mul C u) :=
      F.mul_nonneg (LinearOrderedField.le_of_lt F hCpos) hu0
    have hlt_sq : LinearOrderedField.lt F
        (F.ring.mul (F.ring.mul C u) (F.ring.mul C u))
        (F.ring.mul (F.ring.mul a (F.ring.mul D v))
          (F.ring.mul a (F.ring.mul D v))) :=
      F.sq_lt_sq_of_lt hCu_nonneg hCuval
    have hC2a : F.le
        (F.ring.mul a (F.ring.mul a (F.ring.mul D D)))
        (F.ring.mul a (F.ring.mul C C)) :=
      F.mul_le_mul_of_nonneg_left hC2 (LinearOrderedField.le_of_lt F ha_pos)
    have hleft := F.mul_le_mul_of_nonneg_right hC2a (F.sq_nonneg v)
    have eL : F.ring.mul (F.ring.mul a (F.ring.mul D v))
        (F.ring.mul a (F.ring.mul D v)) =
        F.ring.mul (F.ring.mul a (F.ring.mul a (F.ring.mul D D)))
          (F.ring.mul v v) := by
      grind [F.ring.mul_assoc, F.ring.mul_comm,
        CRing.mul_left_comm F.ring]
    have eR : F.ring.mul (F.ring.mul C C)
        (F.ring.mul a (F.ring.mul v v)) =
        F.ring.mul (F.ring.mul a (F.ring.mul C C))
          (F.ring.mul v v) := by
      grind [F.ring.mul_assoc, F.ring.mul_comm,
        CRing.mul_left_comm F.ring]
    rw [← eL, ← eR] at hleft
    have hright : LinearOrderedField.lt F
        (F.ring.mul (F.ring.mul C C) (F.ring.mul a (F.ring.mul v v)))
        (F.ring.mul (F.ring.mul C C) (F.ring.mul u u)) :=
      F.mul_lt_mul_of_pos_left hgt hC2pos
    have hchain : F.le
        (F.ring.mul (F.ring.mul a (F.ring.mul D v))
          (F.ring.mul a (F.ring.mul D v)))
        (F.ring.mul (F.ring.mul C C) (F.ring.mul u u)) :=
      F.le_trans hleft (LinearOrderedField.le_of_lt F hright)
    have eCu : F.ring.mul (F.ring.mul C C) (F.ring.mul u u) =
        F.ring.mul (F.ring.mul C u) (F.ring.mul C u) := by
      grind [F.ring.mul_assoc, F.ring.mul_comm,
        CRing.mul_left_comm F.ring]
    rw [eCu] at hchain
    exact (LinearOrderedField.not_le_of_gt F hlt_sq) hchain


theorem diff_sq_ge_a (ha_pos : LinearOrderedField.lt F F.ring.zero a)
    {A B C D : F.ring.R}
    (hA0 : F.le F.ring.zero A) (hB0 : F.le F.ring.zero B)
    (hA2 : F.le (F.ring.mul A A) (F.ring.mul a (F.ring.mul B B)))
    (hC2 : F.le (F.ring.mul a (F.ring.mul D D)) (F.ring.mul C C))
    (hAC : F.le A C) (hBD : F.le B D) :
    F.le (F.ring.mul a
          (F.ring.mul (F.ring.add D (F.ring.neg B))
            (F.ring.add D (F.ring.neg B))))
      (F.ring.mul (F.ring.add C (F.ring.neg A))
        (F.ring.add C (F.ring.neg A))) := by
  let u := F.ring.add C (F.ring.neg A)
  let v := F.ring.add D (F.ring.neg B)
  change F.le (F.ring.mul a (F.ring.mul v v)) (F.ring.mul u u)
  have hu0 : F.le F.ring.zero u := by
    dsimp [u]
    have h := F.add_le_add hAC (F.le_refl (F.ring.neg A))
    rwa [F.ring.add_neg A] at h
  have hv0 : F.le F.ring.zero v := by
    dsimp [v]
    have h := F.add_le_add hBD (F.le_refl (F.ring.neg B))
    rwa [F.ring.add_neg B] at h
  have hCeq : C = F.ring.add A u := by
    dsimp [u]
    rw [F.ring.add_comm A (F.ring.add C (F.ring.neg A)),
      F.ring.add_assoc, F.ring.add_comm (F.ring.neg A) A,
      F.ring.add_neg, F.ring.add_zero]
  have hDeq : D = F.ring.add B v := by
    dsimp [v]
    rw [F.ring.add_comm B (F.ring.add D (F.ring.neg B)),
      F.ring.add_assoc, F.ring.add_comm (F.ring.neg B) B,
      F.ring.add_neg, F.ring.add_zero]
  by_cases hge : F.le (F.ring.mul a (F.ring.mul v v)) (F.ring.mul u u)
  · exact hge
  · exfalso
    have hlt : LinearOrderedField.lt F (F.ring.mul u u)
        (F.ring.mul a (F.ring.mul v v)) :=
      LinearOrderedField.lt_of_not_ge F hge
    have hC2' : F.le
        (F.ring.mul a (F.ring.mul (F.ring.add B v) (F.ring.add B v)))
        (F.ring.mul (F.ring.add A u) (F.ring.add A u)) := by
      rw [← hCeq, ← hDeq]
      exact hC2
    have hAexp : F.ring.mul (F.ring.add A u) (F.ring.add A u) =
        F.ring.add (F.ring.mul A A)
          (F.ring.add (F.ring.add (F.ring.mul A u) (F.ring.mul u A))
            (F.ring.mul u u)) := by
      grind [F.ring.add_assoc, F.ring.add_comm, F.ring.mul_assoc,
        F.ring.mul_comm, F.ring.mul_add, cring_add_mul F.ring]
    have hDexp : F.ring.mul a (F.ring.mul (F.ring.add B v) (F.ring.add B v)) =
        F.ring.add (F.ring.mul a (F.ring.mul B B))
          (F.ring.add (F.ring.mul a (F.ring.add (F.ring.mul B v) (F.ring.mul v B)))
            (F.ring.mul a (F.ring.mul v v))) := by
      have hsq : F.ring.mul (F.ring.add B v) (F.ring.add B v) =
          F.ring.add (F.ring.mul B B)
            (F.ring.add (F.ring.add (F.ring.mul B v) (F.ring.mul v B))
              (F.ring.mul v v)) := by
        grind [F.ring.add_assoc, F.ring.add_comm, F.ring.mul_assoc,
          F.ring.mul_comm, F.ring.mul_add, cring_add_mul F.ring]
      rw [hsq]
      grind [F.ring.add_assoc, F.ring.mul_add]
    rw [hAexp, hDexp] at hC2'
    have hAu : LinearOrderedField.lt F (F.ring.mul a (F.ring.mul B v))
        (F.ring.mul A u) := by
      by_cases hle2 : F.le (F.ring.mul A u) (F.ring.mul a (F.ring.mul B v))
      · exfalso
        have hmidle : F.le
            (F.ring.add (F.ring.mul A u) (F.ring.mul u A))
            (F.ring.mul a (F.ring.add (F.ring.mul B v) (F.ring.mul v B))) := by
          have htmp := F.add_le_add hle2 hle2
          rw [F.ring.mul_add a (F.ring.mul B v) (F.ring.mul v B),
            F.ring.mul_comm u A, F.ring.mul_comm v B]
          exact htmp
        have hbase : F.le
            (F.ring.add (F.ring.mul A A)
              (F.ring.add (F.ring.mul A u) (F.ring.mul u A)))
            (F.ring.add (F.ring.mul a (F.ring.mul B B))
              (F.ring.mul a (F.ring.add (F.ring.mul B v) (F.ring.mul v B)))) :=
          F.add_le_add hA2 hmidle
        have hlt_assoc : LinearOrderedField.lt F
            (F.ring.add (F.ring.add (F.ring.mul A A)
                (F.ring.add (F.ring.mul A u) (F.ring.mul u A)))
              (F.ring.mul u u))
            (F.ring.add (F.ring.add (F.ring.mul a (F.ring.mul B B))
                (F.ring.mul a (F.ring.add (F.ring.mul B v) (F.ring.mul v B))))
              (F.ring.mul a (F.ring.mul v v))) :=
          F.add_le_lt_add hbase hlt
        have hlt_nested : LinearOrderedField.lt F
            (F.ring.add (F.ring.mul A A)
              (F.ring.add (F.ring.add (F.ring.mul A u)
                (F.ring.mul u A)) (F.ring.mul u u)))
            (F.ring.add (F.ring.mul a (F.ring.mul B B))
              (F.ring.add (F.ring.mul a
                  (F.ring.add (F.ring.mul B v) (F.ring.mul v B)))
                (F.ring.mul a (F.ring.mul v v)))) := by
          have e1 : F.ring.add (F.ring.add (F.ring.mul A A)
                (F.ring.add (F.ring.mul A u) (F.ring.mul u A)))
              (F.ring.mul u u) =
              F.ring.add (F.ring.mul A A)
                (F.ring.add (F.ring.add (F.ring.mul A u)
                  (F.ring.mul u A)) (F.ring.mul u u)) :=
            F.ring.add_assoc _ _ _
          have e2 : F.ring.add (F.ring.add (F.ring.mul a (F.ring.mul B B))
                (F.ring.mul a (F.ring.add (F.ring.mul B v) (F.ring.mul v B))))
              (F.ring.mul a (F.ring.mul v v)) =
              F.ring.add (F.ring.mul a (F.ring.mul B B))
                (F.ring.add (F.ring.mul a
                    (F.ring.add (F.ring.mul B v) (F.ring.mul v B)))
                  (F.ring.mul a (F.ring.mul v v))) :=
            F.ring.add_assoc _ _ _
          rw [e1, e2] at hlt_assoc
          exact hlt_assoc
        exact (LinearOrderedField.not_le_of_gt F hlt_nested) hC2'
      · exact LinearOrderedField.lt_of_not_ge F hle2
    have hBne : B ≠ F.ring.zero := by
      intro hBzero
      have hA2z : F.le (F.ring.mul A A) F.ring.zero := by
        have h := hA2
        rw [hBzero, F.ring.mul_zero, F.ring.mul_zero] at h
        exact h
      have hAz : F.ring.mul A A = F.ring.zero :=
        F.le_antisymm hA2z (F.sq_nonneg A)
      have hAzero : A = F.ring.zero := by
        rcases F.mul_eq_zero hAz with h | h
        · exact h
        · exact h
      have hAu0 := hAu
      rw [hBzero, hAzero] at hAu0
      simp [F.ring.zero_mul, F.ring.mul_zero] at hAu0
      exact (LinearOrderedField.lt_irrefl F F.ring.zero) hAu0
    have haBv_nonneg : F.le F.ring.zero (F.ring.mul a (F.ring.mul B v)) :=
      F.mul_nonneg (LinearOrderedField.le_of_lt F ha_pos)
        (F.mul_nonneg hB0 hv0)
    have hAu_sq_gt : LinearOrderedField.lt F
        (F.ring.mul (F.ring.mul a (F.ring.mul B v))
          (F.ring.mul a (F.ring.mul B v)))
        (F.ring.mul (F.ring.mul A u) (F.ring.mul A u)) :=
      F.sq_lt_sq_of_lt haBv_nonneg hAu
    have hA2u : F.le
        (F.ring.mul (F.ring.mul A A) (F.ring.mul u u))
        (F.ring.mul (F.ring.mul a (F.ring.mul B B)) (F.ring.mul u u)) :=
      F.mul_le_mul_of_nonneg_right hA2 (F.sq_nonneg u)
    have hleft : F.le
        (F.ring.mul (F.ring.mul a (F.ring.mul B B)) (F.ring.mul u u))
        (F.ring.mul (F.ring.mul a (F.ring.mul B B))
          (F.ring.mul a (F.ring.mul v v))) :=
      F.mul_le_mul_of_nonneg_left (LinearOrderedField.le_of_lt F hlt)
        (F.mul_nonneg (LinearOrderedField.le_of_lt F ha_pos) (F.sq_nonneg B))
    have hchain := F.le_trans hA2u hleft
    have eL : F.ring.mul (F.ring.mul A u) (F.ring.mul A u) =
        F.ring.mul (F.ring.mul A A) (F.ring.mul u u) := by
      grind [F.ring.mul_assoc, F.ring.mul_comm,
        CRing.mul_left_comm F.ring]
    have eR : F.ring.mul (F.ring.mul a (F.ring.mul B B))
        (F.ring.mul a (F.ring.mul v v)) =
        F.ring.mul (F.ring.mul a (F.ring.mul B v))
          (F.ring.mul a (F.ring.mul B v)) := by
      grind [F.ring.mul_assoc, F.ring.mul_comm,
        CRing.mul_left_comm F.ring]
    rw [← eL, eR] at hchain
    exact (LinearOrderedField.not_le_of_gt F hAu_sq_gt) hchain


theorem nonneg_add_caseBB (ha_pos : LinearOrderedField.lt F F.ring.zero a)
    {x1 y1 x2 y2 : F.ring.R}
    (hx1 : LinearOrderedField.lt F x1 F.ring.zero)
    (hy1 : F.le F.ring.zero y1)
    (hs1 : F.le (F.ring.mul x1 x1) (F.ring.mul a (F.ring.mul y1 y1)))
    (hx2 : LinearOrderedField.lt F x2 F.ring.zero)
    (hy2 : F.le F.ring.zero y2)
    (hs2 : F.le (F.ring.mul x2 x2) (F.ring.mul a (F.ring.mul y2 y2))) :
    nonneg (⟨F.ring.add x1 x2, F.ring.add y1 y2⟩ : Q F a) := by
  let A := F.ring.neg x1
  let C := F.ring.neg x2
  have hA0 : F.le F.ring.zero A := by
    dsimp [A]
    have h := F.neg_le_neg (LinearOrderedField.le_of_lt F hx1)
    simpa [CRing.neg_zero F.ring] using h
  have hC0 : F.le F.ring.zero C := by
    dsimp [C]
    have h := F.neg_le_neg (LinearOrderedField.le_of_lt F hx2)
    simpa [CRing.neg_zero F.ring] using h
  have hA2 : F.le (F.ring.mul A A) (F.ring.mul a (F.ring.mul y1 y1)) := by
    have e : F.ring.mul A A = F.ring.mul x1 x1 := by
      dsimp [A]; grind [F.ring.mul_comm, CRing.neg_mul,
        cring_neg_mul_neg F.ring, cring_neg_neg F.ring]
    rw [e]; exact hs1
  have hC2 : F.le (F.ring.mul C C) (F.ring.mul a (F.ring.mul y2 y2)) := by
    have e : F.ring.mul C C = F.ring.mul x2 x2 := by
      dsimp [C]; grind [F.ring.mul_comm, CRing.neg_mul,
        cring_neg_mul_neg F.ring, cring_neg_neg F.ring]
    rw [e]; exact hs2
  have hAC : F.le (F.ring.mul A C)
      (F.ring.mul a (F.ring.mul y1 y2)) := by
    apply F.le_of_sq_le_sq
    · exact F.mul_nonneg hA0 hC0
    · exact F.mul_nonneg (LinearOrderedField.le_of_lt F ha_pos)
        (F.mul_nonneg hy1 hy2)
    · have hmul := LinearOrderedField.mul_le_mul_of_nonneg F
        (F.sq_nonneg A) (F.sq_nonneg C) hA2 hC2
      have eL : F.ring.mul (F.ring.mul A C) (F.ring.mul A C) =
          F.ring.mul (F.ring.mul A A) (F.ring.mul C C) := by
        grind [F.ring.mul_assoc, F.ring.mul_comm,
          CRing.mul_left_comm F.ring]
      have eR : F.ring.mul (F.ring.mul a (F.ring.mul y1 y2))
            (F.ring.mul a (F.ring.mul y1 y2)) =
          F.ring.mul (F.ring.mul a (F.ring.mul y1 y1))
            (F.ring.mul a (F.ring.mul y2 y2)) := by
        grind [F.ring.mul_assoc, F.ring.mul_comm,
          CRing.mul_left_comm F.ring]
      rw [eL, eR]
      exact hmul
  have hcross := F.add_le_add hAC hAC
  have hsum_le : F.le
      (F.ring.add (F.ring.add (F.ring.mul A A) (F.ring.mul C C))
        (F.ring.add (F.ring.mul A C) (F.ring.mul A C)))
      (F.ring.add (F.ring.add (F.ring.mul a (F.ring.mul y1 y1))
          (F.ring.mul a (F.ring.mul y2 y2)))
        (F.ring.add (F.ring.mul a (F.ring.mul y1 y2))
          (F.ring.mul a (F.ring.mul y1 y2)))) :=
    F.add_le_add (F.add_le_add hA2 hC2) hcross
  have hsq : F.le (F.ring.mul (F.ring.add x1 x2) (F.ring.add x1 x2))
      (F.ring.mul a (F.ring.mul (F.ring.add y1 y2) (F.ring.add y1 y2))) := by
    have hsumAC : F.ring.add A C = F.ring.neg (F.ring.add x1 x2) := by
      dsimp [A, C]
      grind [F.ring.add_assoc, F.ring.add_comm, F.ring.neg_add]
    have hsqAC : F.ring.mul (F.ring.add x1 x2) (F.ring.add x1 x2) =
        F.ring.mul (F.ring.add A C) (F.ring.add A C) := by
      rw [hsumAC]
      grind [F.ring.mul_comm, CRing.neg_mul, cring_neg_mul_neg F.ring,
        cring_neg_neg F.ring]
    rw [hsqAC]
    have hAexp : F.ring.mul (F.ring.add A C) (F.ring.add A C) =
        F.ring.add (F.ring.add (F.ring.mul A A) (F.ring.mul C C))
          (F.ring.add (F.ring.mul A C) (F.ring.mul C A)) := by
      grind [F.ring.add_assoc, F.ring.add_comm, F.ring.mul_assoc,
        F.ring.mul_comm, F.ring.mul_add, cring_add_mul F.ring]
    have hCAs : F.ring.mul C A = F.ring.mul A C := F.ring.mul_comm C A
    rw [hAexp, hCAs]
    have hYexp : F.ring.mul a (F.ring.mul (F.ring.add y1 y2) (F.ring.add y1 y2)) =
        F.ring.add (F.ring.add (F.ring.mul a (F.ring.mul y1 y1))
            (F.ring.mul a (F.ring.mul y2 y2)))
          (F.ring.add (F.ring.mul a (F.ring.mul y1 y2))
            (F.ring.mul a (F.ring.mul y2 y1))) := by
      have hsqY : F.ring.mul (F.ring.add y1 y2) (F.ring.add y1 y2) =
          F.ring.add (F.ring.mul y1 y1)
            (F.ring.add (F.ring.add (F.ring.mul y1 y2) (F.ring.mul y2 y1))
              (F.ring.mul y2 y2)) := by
        grind [F.ring.add_assoc, F.ring.add_comm, F.ring.mul_assoc,
          F.ring.mul_comm, F.ring.mul_add, cring_add_mul F.ring]
      rw [hsqY]
      grind [F.ring.add_assoc, F.ring.mul_add, F.ring.add_comm]
    have hY21 : F.ring.mul y2 y1 = F.ring.mul y1 y2 := F.ring.mul_comm y2 y1
    rw [hYexp, hY21]
    exact hsum_le
  have hneg : LinearOrderedField.lt F (F.ring.add x1 x2) F.ring.zero :=
    F.add_neg_lt_zero hx1 hx2
  have hbd : F.le F.ring.zero (F.ring.add y1 y2) := F.add_nonneg hy1 hy2
  apply nonneg_mk_first hbd
  exact Or.inr hsq

theorem nonneg_add_caseAC (ha_pos : LinearOrderedField.lt F F.ring.zero a)
    {x1 y1 x2 y2 : F.ring.R}
    (hx1 : F.le F.ring.zero x1) (hy1 : F.le F.ring.zero y1)
    (hx2 : F.le F.ring.zero x2)
    (hy2 : LinearOrderedField.lt F y2 F.ring.zero)
    (hs2 : F.le (F.ring.mul a (F.ring.mul y2 y2))
      (F.ring.mul x2 x2)) :
    nonneg (⟨F.ring.add x1 x2, F.ring.add y1 y2⟩ : Q F a) := by
  have hx : F.le F.ring.zero (F.ring.add x1 x2) := F.add_nonneg hx1 hx2
  by_cases hT : F.le F.ring.zero (F.ring.add y1 y2)
  · apply nonneg_mk_first hT
    exact Or.inl hx
  · have hTneg : LinearOrderedField.lt F (F.ring.add y1 y2) F.ring.zero :=
      LinearOrderedField.lt_of_not_ge F hT
    have hy2le : F.le y2 (F.ring.add y1 y2) :=
      F.le_add_of_nonneg_left hy1
    have hsqT : F.le (F.ring.mul (F.ring.add y1 y2)
        (F.ring.add y1 y2)) (F.ring.mul y2 y2) :=
      F.sq_le_sq_of_neg hTneg hy2 hy2le
    have h1 : F.le (F.ring.mul a (F.ring.mul (F.ring.add y1 y2)
        (F.ring.add y1 y2))) (F.ring.mul a (F.ring.mul y2 y2)) :=
      F.mul_le_mul_of_nonneg_left hsqT (LinearOrderedField.le_of_lt F ha_pos)
    have hx2le : F.le x2 (F.ring.add x1 x2) :=
      F.le_add_of_nonneg_left hx1
    have hxsq : F.le (F.ring.mul x2 x2)
        (F.ring.mul (F.ring.add x1 x2) (F.ring.add x1 x2)) :=
      F.sq_le_sq_of_le_of_nonneg hx2 hx2le
    have hchain : F.le (F.ring.mul a (F.ring.mul (F.ring.add y1 y2)
        (F.ring.add y1 y2)))
        (F.ring.mul (F.ring.add x1 x2) (F.ring.add x1 x2)) :=
      F.le_trans h1 (F.le_trans hs2 hxsq)
    exact nonneg_mk_second' ha_pos hTneg hx hchain

theorem nonneg_add_caseCC (ha_pos : LinearOrderedField.lt F F.ring.zero a)
    {x1 y1 x2 y2 : F.ring.R}
    (hx1 : F.le F.ring.zero x1) (hy1 : LinearOrderedField.lt F y1 F.ring.zero)
    (hs1 : F.le (F.ring.mul a (F.ring.mul y1 y1)) (F.ring.mul x1 x1))
    (hx2 : F.le F.ring.zero x2) (hy2 : LinearOrderedField.lt F y2 F.ring.zero)
    (hs2 : F.le (F.ring.mul a (F.ring.mul y2 y2)) (F.ring.mul x2 x2)) :
    nonneg (⟨F.ring.add x1 x2, F.ring.add y1 y2⟩ : Q F a) := by
  let B := F.ring.neg y1
  let D := F.ring.neg y2
  have hB0 : F.le F.ring.zero B := by
    dsimp [B]
    have h := F.neg_le_neg (LinearOrderedField.le_of_lt F hy1)
    simpa [CRing.neg_zero F.ring] using h
  have hD0 : F.le F.ring.zero D := by
    dsimp [D]
    have h := F.neg_le_neg (LinearOrderedField.le_of_lt F hy2)
    simpa [CRing.neg_zero F.ring] using h
  have hB2 : F.ring.mul B B = F.ring.mul y1 y1 := by
    dsimp [B]; grind [F.ring.mul_comm, CRing.neg_mul,
      cring_neg_mul_neg F.ring, cring_neg_neg F.ring]
  have hD2 : F.ring.mul D D = F.ring.mul y2 y2 := by
    dsimp [D]; grind [F.ring.mul_comm, CRing.neg_mul,
      cring_neg_mul_neg F.ring, cring_neg_neg F.ring]
  have hs1' : F.le (F.ring.mul a (F.ring.mul B B)) (F.ring.mul x1 x1) := by
    rw [hB2]; exact hs1
  have hs2' : F.le (F.ring.mul a (F.ring.mul D D)) (F.ring.mul x2 x2) := by
    rw [hD2]; exact hs2
  have hBD_nonneg : F.le F.ring.zero
      (F.ring.mul a (F.ring.mul B D)) :=
    F.mul_nonneg (LinearOrderedField.le_of_lt F ha_pos) (F.mul_nonneg hB0 hD0)
  have hx12_nonneg : F.le F.ring.zero (F.ring.mul x1 x2) :=
    F.mul_nonneg hx1 hx2
  have hBD_le : F.le (F.ring.mul a (F.ring.mul B D))
      (F.ring.mul x1 x2) := by
    apply F.le_of_sq_le_sq hBD_nonneg hx12_nonneg
    have hmul := LinearOrderedField.mul_le_mul_of_nonneg F
      (F.mul_nonneg (LinearOrderedField.le_of_lt F ha_pos) (F.sq_nonneg B))
      (F.mul_nonneg (LinearOrderedField.le_of_lt F ha_pos) (F.sq_nonneg D))
      hs1' hs2'
    have eL : F.ring.mul (F.ring.mul a (F.ring.mul B D))
          (F.ring.mul a (F.ring.mul B D)) =
        F.ring.mul (F.ring.mul a (F.ring.mul B B))
          (F.ring.mul a (F.ring.mul D D)) := by
      grind [F.ring.mul_assoc, F.ring.mul_comm,
        CRing.mul_left_comm F.ring]
    have eR : F.ring.mul (F.ring.mul x1 x2) (F.ring.mul x1 x2) =
        F.ring.mul (F.ring.mul x1 x1) (F.ring.mul x2 x2) := by
      grind [F.ring.mul_assoc, F.ring.mul_comm,
        CRing.mul_left_comm F.ring]
    rw [eL, eR]
    exact hmul
  have hsq : F.le (F.ring.mul a (F.ring.mul (F.ring.add y1 y2)
      (F.ring.add y1 y2)))
      (F.ring.mul (F.ring.add x1 x2) (F.ring.add x1 x2)) := by
    have hdouble := F.add_le_add hBD_le hBD_le
    have hparts : F.le
        (F.ring.add (F.ring.add (F.ring.mul a (F.ring.mul B B))
            (F.ring.mul a (F.ring.mul D D)))
          (F.ring.add (F.ring.mul a (F.ring.mul B D))
            (F.ring.mul a (F.ring.mul B D))))
        (F.ring.add (F.ring.add (F.ring.mul x1 x1) (F.ring.mul x2 x2))
          (F.ring.add (F.ring.mul x1 x2) (F.ring.mul x1 x2))) :=
      F.add_le_add (F.add_le_add hs1' hs2') hdouble
    have hsumN : F.ring.add y1 y2 = F.ring.neg (F.ring.add B D) := by
      dsimp [B, D]
      rw [F.ring.neg_add, cring_neg_neg F.ring y1, cring_neg_neg F.ring y2]
    have hleft : F.ring.mul a (F.ring.mul (F.ring.add y1 y2)
        (F.ring.add y1 y2)) =
        F.ring.add (F.ring.add (F.ring.mul a (F.ring.mul B B))
            (F.ring.mul a (F.ring.mul D D)))
          (F.ring.add (F.ring.mul a (F.ring.mul B D))
            (F.ring.mul a (F.ring.mul B D))) := by
      rw [hsumN]
      have hnegSq : F.ring.mul (F.ring.neg (F.ring.add B D))
          (F.ring.neg (F.ring.add B D)) =
          F.ring.mul (F.ring.add B D) (F.ring.add B D) := by
        grind [F.ring.mul_comm, CRing.neg_mul,
          cring_neg_mul_neg F.ring, cring_neg_neg F.ring]
      rw [hnegSq]
      have hsqBD : F.ring.mul (F.ring.add B D) (F.ring.add B D) =
          F.ring.add (F.ring.mul B B)
            (F.ring.add (F.ring.add (F.ring.mul B D) (F.ring.mul D B))
              (F.ring.mul D D)) := by
        grind [F.ring.add_assoc, F.ring.add_comm, F.ring.mul_assoc,
          F.ring.mul_comm, F.ring.mul_add, cring_add_mul F.ring]
      rw [hsqBD]
      have hDB : F.ring.mul D B = F.ring.mul B D := F.ring.mul_comm D B
      rw [hDB]
      grind [F.ring.add_assoc, F.ring.mul_add, F.ring.add_comm]
    have hright : F.ring.mul (F.ring.add x1 x2) (F.ring.add x1 x2) =
        F.ring.add (F.ring.add (F.ring.mul x1 x1) (F.ring.mul x2 x2))
          (F.ring.add (F.ring.mul x1 x2) (F.ring.mul x1 x2)) := by
      have hsqX : F.ring.mul (F.ring.add x1 x2) (F.ring.add x1 x2) =
          F.ring.add (F.ring.mul x1 x1)
            (F.ring.add (F.ring.add (F.ring.mul x1 x2) (F.ring.mul x2 x1))
              (F.ring.mul x2 x2)) := by
        grind [F.ring.add_assoc, F.ring.add_comm, F.ring.mul_assoc,
          F.ring.mul_comm, F.ring.mul_add, cring_add_mul F.ring]
      rw [hsqX]
      have h21 : F.ring.mul x2 x1 = F.ring.mul x1 x2 := F.ring.mul_comm x2 x1
      rw [h21]
      grind [F.ring.add_assoc, F.ring.add_comm]
    rw [hleft, hright]
    exact hparts
  have hxsum : F.le F.ring.zero (F.ring.add x1 x2) := F.add_nonneg hx1 hx2
  have hysum : LinearOrderedField.lt F (F.ring.add y1 y2) F.ring.zero :=
    F.add_neg_lt_zero hy1 hy2
  exact nonneg_mk_second' ha_pos hysum hxsum hsq

theorem nonneg_add_caseBC (ha_pos : LinearOrderedField.lt F F.ring.zero a)
    {x1 y1 x2 y2 : F.ring.R}
    (hx1 : LinearOrderedField.lt F x1 F.ring.zero)
    (hy1 : F.le F.ring.zero y1)
    (hs1 : F.le (F.ring.mul x1 x1) (F.ring.mul a (F.ring.mul y1 y1)))
    (hx2 : F.le F.ring.zero x2)
    (hy2 : LinearOrderedField.lt F y2 F.ring.zero)
    (hs2 : F.le (F.ring.mul a (F.ring.mul y2 y2)) (F.ring.mul x2 x2)) :
    nonneg (⟨F.ring.add x1 x2, F.ring.add y1 y2⟩ : Q F a) := by
  let A := F.ring.neg x1
  let B := y1
  let C := x2
  let D := F.ring.neg y2
  have hA0 : F.le F.ring.zero A := by
    dsimp [A]
    have h := F.neg_le_neg (LinearOrderedField.le_of_lt F hx1)
    simpa [CRing.neg_zero F.ring] using h
  have hB0 : F.le F.ring.zero B := hy1
  have hC0 : F.le F.ring.zero C := hx2
  have hD0 : F.le F.ring.zero D := by
    dsimp [D]
    have h := F.neg_le_neg (LinearOrderedField.le_of_lt F hy2)
    simpa [CRing.neg_zero F.ring] using h
  have hA2 : F.le (F.ring.mul A A) (F.ring.mul a (F.ring.mul B B)) := by
    have e : F.ring.mul A A = F.ring.mul x1 x1 := by
      dsimp [A]; grind [F.ring.mul_comm, CRing.neg_mul,
        cring_neg_mul_neg F.ring, cring_neg_neg F.ring]
    rw [e]; exact hs1
  have hC2 : F.le (F.ring.mul a (F.ring.mul D D)) (F.ring.mul C C) := by
    have e : F.ring.mul D D = F.ring.mul y2 y2 := by
      dsimp [D]; grind [F.ring.mul_comm, CRing.neg_mul,
        cring_neg_mul_neg F.ring, cring_neg_neg F.ring]
    rw [e]; exact hs2
  by_cases hT : F.le F.ring.zero (F.ring.add y1 y2)
  · have hDB : F.le D B := by
      dsimp [B, D]
      have h := hT
      rw [F.ring.add_comm y1 y2] at h
      have h' := F.add_le_add h (F.le_refl (F.ring.neg y2))
      have e1 : F.ring.add F.ring.zero (F.ring.neg y2) = F.ring.neg y2 :=
        CRing.zero_add F.ring _
      have e2 : F.ring.add (F.ring.add y2 y1) (F.ring.neg y2) = y1 := by
        grind [F.ring.add_assoc, F.ring.add_comm, F.ring.add_neg,
          F.ring.add_zero]
      rwa [e1, e2] at h'
    by_cases hS : F.le F.ring.zero (F.ring.add x1 x2)
    · exact nonneg_mk_first hT (Or.inl hS)
    · have hSneg : LinearOrderedField.lt F (F.ring.add x1 x2) F.ring.zero :=
        LinearOrderedField.lt_of_not_ge F hS
      have hCA : F.le C A := by
        dsimp [A, C]
        have h' := LinearOrderedField.add_lt_add_right F
          (c := F.ring.neg x1) hSneg
        have e1 : F.ring.add (F.ring.add x1 x2) (F.ring.neg x1) = x2 := by
          grind [F.ring.add_assoc, F.ring.add_comm, F.ring.add_neg,
            F.ring.add_zero]
        have e2 : F.ring.add F.ring.zero (F.ring.neg x1) = F.ring.neg x1 :=
          CRing.zero_add F.ring _
        rw [e1, e2] at h'
        exact LinearOrderedField.le_of_lt F h'
      have hdiff := diff_sq_le_a (F := F) (a := a) ha_pos
        hC0 hD0 hA2 hC2 hCA hDB
      have hsq : F.le (F.ring.mul (F.ring.add x1 x2)
          (F.ring.add x1 x2))
          (F.ring.mul a (F.ring.mul (F.ring.add y1 y2)
            (F.ring.add y1 y2))) := by
        have e1 : F.ring.mul (F.ring.add A (F.ring.neg C))
            (F.ring.add A (F.ring.neg C)) =
            F.ring.mul (F.ring.add x1 x2) (F.ring.add x1 x2) := by
          dsimp [A, C]
          have hsum : F.ring.add (F.ring.neg x1) (F.ring.neg x2) =
              F.ring.neg (F.ring.add x1 x2) := by
            rw [F.ring.neg_add]
          rw [hsum]
          grind [F.ring.mul_comm, CRing.neg_mul,
            cring_neg_mul_neg F.ring, cring_neg_neg F.ring]
        have e2 : F.ring.add B (F.ring.neg D) = F.ring.add y1 y2 := by
          dsimp [B, D]
          rw [cring_neg_neg F.ring y2]
        rw [show F.ring.add B (F.ring.neg D) = F.ring.add y1 y2 from e2] at hdiff
        rwa [e1] at hdiff
      exact nonneg_mk_first hT (Or.inr hsq)
  · have hTneg : LinearOrderedField.lt F (F.ring.add y1 y2) F.ring.zero :=
      LinearOrderedField.lt_of_not_ge F hT
    have hBDlt : LinearOrderedField.lt F B D := by
      dsimp [B, D]
      have h' := LinearOrderedField.add_lt_add_right F (c := F.ring.neg y2) hTneg
      have e1 : F.ring.add (F.ring.add y1 y2) (F.ring.neg y2) = y1 := by
        grind [F.ring.add_assoc, F.ring.add_comm, F.ring.add_neg,
          F.ring.add_zero]
      have e2 : F.ring.add F.ring.zero (F.ring.neg y2) = F.ring.neg y2 :=
        CRing.zero_add F.ring _
      rwa [e1, e2] at h'
    have hBltD : LinearOrderedField.lt F (F.ring.mul B B)
        (F.ring.mul D D) :=
      F.sq_lt_sq_of_lt hB0 hBDlt
    have haBltD : LinearOrderedField.lt F
        (F.ring.mul a (F.ring.mul B B))
        (F.ring.mul a (F.ring.mul D D)) :=
      F.mul_lt_mul_of_pos_left hBltD ha_pos
    have hltAC : LinearOrderedField.lt F (F.ring.mul A A)
        (F.ring.mul C C) :=
      F.lt_le_trans (F.le_lt_trans hA2 haBltD) hC2
    have hCgtA : LinearOrderedField.lt F A C := by
      have hnot : ¬ F.le C A := by
        intro hle
        have hsqle := F.sq_le_sq_of_le_of_nonneg hC0 hle
        exact (F.not_le_of_gt hltAC) hsqle
      exact LinearOrderedField.lt_of_not_ge F hnot
    have hdiff := diff_sq_ge_a (F := F) (a := a) ha_pos
      hA0 hB0 hA2 hC2 (LinearOrderedField.le_of_lt F hCgtA)
      (LinearOrderedField.le_of_lt F hBDlt)
    have hsq : F.le (F.ring.mul a (F.ring.mul (F.ring.add y1 y2)
        (F.ring.add y1 y2)))
        (F.ring.mul (F.ring.add x1 x2) (F.ring.add x1 x2)) := by
      have e1 : F.ring.add D (F.ring.neg B) =
          F.ring.neg (F.ring.add y1 y2) := by
        dsimp [B, D]
        rw [F.ring.neg_add, F.ring.add_comm]
      have e2 : F.ring.add C (F.ring.neg A) = F.ring.add x1 x2 := by
        dsimp [A, C]
        rw [cring_neg_neg F.ring x1, F.ring.add_comm]
      have hnegSq1 : F.ring.mul (F.ring.neg (F.ring.add y1 y2))
          (F.ring.neg (F.ring.add y1 y2)) =
          F.ring.mul (F.ring.add y1 y2) (F.ring.add y1 y2) := by
        grind [F.ring.mul_comm, CRing.neg_mul,
          cring_neg_mul_neg F.ring, cring_neg_neg F.ring]
      rw [e1, e2, hnegSq1] at hdiff
      exact hdiff
    have hSpos : LinearOrderedField.lt F F.ring.zero
        (F.ring.add x1 x2) := by
      have hdiffpos : LinearOrderedField.lt F F.ring.zero
          (F.ring.add C (F.ring.neg A)) := by
        have h' := LinearOrderedField.add_lt_add_right F (c := F.ring.neg A) hCgtA
        have e1 : F.ring.add A (F.ring.neg A) = F.ring.zero :=
          F.ring.add_neg A
        have e2 : F.ring.add C (F.ring.neg A) = F.ring.add C (F.ring.neg A) := rfl
        rwa [e1] at h'
      have e : F.ring.add C (F.ring.neg A) = F.ring.add x1 x2 := by
        dsimp [A, C]
        rw [cring_neg_neg F.ring x1, F.ring.add_comm]
      rwa [e] at hdiffpos
    exact nonneg_mk_second hTneg hSpos hsq


theorem nonneg_add (ha_pos : LinearOrderedField.lt F F.ring.zero a)
    {x y : Q F a} (hx : nonneg x) (hy : nonneg y) :
    nonneg (QuadExt.add x y) := by
  rcases x with ⟨x1, y1⟩
  rcases y with ⟨x2, y2⟩
  change nonneg (⟨F.ring.add x1 x2, F.ring.add y1 y2⟩ : Q F a)
  have swap : nonneg (⟨F.ring.add x2 x1, F.ring.add y2 y1⟩ : Q F a) →
      nonneg (⟨F.ring.add x1 x2, F.ring.add y1 y2⟩ : Q F a) := by
    intro h
    have e : (⟨F.ring.add x2 x1, F.ring.add y2 y1⟩ : Q F a) =
        (⟨F.ring.add x1 x2, F.ring.add y1 y2⟩ : Q F a) := by
      apply QuadExt.ext
      · exact F.ring.add_comm x2 x1
      · exact F.ring.add_comm y2 y1
    rwa [e] at h
  rcases nonneg_cases _ hx with hA | hB | hC
  · rcases nonneg_cases _ hy with hA2 | hB2 | hC2
    · exact nonneg_mk_first (F.add_nonneg hA.2 hA2.2)
        (Or.inl (F.add_nonneg hA.1 hA2.1))
    · exact nonneg_add_caseAB ha_pos hA.1 hA.2 hB2.1 hB2.2.1 hB2.2.2
    · exact nonneg_add_caseAC ha_pos hA.1 hA.2 hC2.1 hC2.2.1 hC2.2.2
  · rcases nonneg_cases _ hy with hA2 | hB2 | hC2
    · apply swap
      exact nonneg_add_caseAB ha_pos hA2.1 hA2.2 hB.1 hB.2.1 hB.2.2
    · exact nonneg_add_caseBB ha_pos hB.1 hB.2.1 hB.2.2
        hB2.1 hB2.2.1 hB2.2.2
    · exact nonneg_add_caseBC ha_pos hB.1 hB.2.1 hB.2.2
        hC2.1 hC2.2.1 hC2.2.2
  · rcases nonneg_cases _ hy with hA2 | hB2 | hC2
    · apply swap
      exact nonneg_add_caseAC ha_pos hA2.1 hA2.2 hC.1 hC.2.1 hC.2.2
    · apply swap
      exact nonneg_add_caseBC ha_pos hB2.1 hB2.2.1 hB2.2.2
        hC.1 hC.2.1 hC.2.2
    · exact nonneg_add_caseCC ha_pos hC.1 hC.2.1 hC.2.2
        hC2.1 hC2.2.1 hC2.2.2


theorem norm_ne_zero (hnonsq : ∀ t : F.ring.R, F.ring.mul t t ≠ a)
    {x : Q F a} (hx : x ≠ QuadExt.zero) : norm x ≠ F.ring.zero := by
  intro hN
  have hEq : F.ring.mul x.re x.re =
      F.ring.mul a (F.ring.mul x.im x.im) := by
    let A := F.ring.mul x.re x.re
    let B := F.ring.mul a (F.ring.mul x.im x.im)
    have h := hN
    dsimp [norm] at h
    have h' := congrArg (fun t => F.ring.add t B) h
    have e1 : F.ring.add (F.ring.add A (F.ring.neg B)) B = A := by
      rw [F.ring.add_assoc, F.ring.add_comm (F.ring.neg B) B,
        F.ring.add_neg, F.ring.add_zero]
    have e2 : F.ring.add F.ring.zero B = B := CRing.zero_add F.ring B
    rw [e1, e2] at h'
    exact h'
  by_cases hI : x.im = F.ring.zero
  · have hre2 : F.ring.mul x.re x.re = F.ring.zero := by
      have h := hEq
      rw [hI, F.ring.mul_zero, F.ring.mul_zero] at h
      exact h
    have hre0 : x.re = F.ring.zero := by
      rcases F.mul_eq_zero hre2 with h | h
      · exact h
      · exact h
    apply hx
    apply QuadExt.ext
    · exact hre0
    · exact hI
  · let t := F.ring.mul x.re (F.inv x.im)
    have hinv : F.ring.mul x.im (F.inv x.im) = F.ring.one := by
      rw [F.ring.mul_comm]
      exact F.inv_mul_cancel x.im hI
    have ht2 : F.ring.mul t t = a := by
      dsimp [t]
      have hcalc1 : F.ring.mul
          (F.ring.mul x.re (F.inv x.im))
          (F.ring.mul x.re (F.inv x.im)) =
          F.ring.mul (F.ring.mul x.re x.re)
            (F.ring.mul (F.inv x.im) (F.inv x.im)) := by
        grind [F.ring.mul_assoc, F.ring.mul_comm,
          CRing.mul_left_comm F.ring]
      rw [hcalc1, hEq]
      have hcalc2 : F.ring.mul
          (F.ring.mul a (F.ring.mul x.im x.im))
          (F.ring.mul (F.inv x.im) (F.inv x.im)) =
          F.ring.mul a
            (F.ring.mul (F.ring.mul x.im (F.inv x.im))
              (F.ring.mul x.im (F.inv x.im))) := by
        grind [F.ring.mul_assoc, F.ring.mul_comm,
          CRing.mul_left_comm F.ring]
      rw [hcalc2, hinv, F.ring.mul_one, F.ring.mul_one]
    exact hnonsq t ht2

theorem nonneg_iff_sign (ha_pos : LinearOrderedField.lt F F.ring.zero a)
    (hnonsq : ∀ t : F.ring.R, F.ring.mul t t ≠ a)
    (x : Q F a) :
    nonneg x ↔
      (LinearOrderedField.lt F F.ring.zero (norm x) ∧
        LinearOrderedField.lt F F.ring.zero x.re) ∨
      (LinearOrderedField.lt F (norm x) F.ring.zero ∧
        LinearOrderedField.lt F F.ring.zero x.im) ∨
      x = QuadExt.zero := by
  let A := F.ring.mul x.re x.re
  let B := F.ring.mul a (F.ring.mul x.im x.im)
  have hBnonneg : F.le F.ring.zero B :=
    F.mul_nonneg (LinearOrderedField.le_of_lt F ha_pos) (F.sq_nonneg x.im)
  have hnegB_le : F.le (F.ring.neg B) F.ring.zero := by
    have h := F.neg_le_neg hBnonneg
    simpa [CRing.neg_zero F.ring] using h
  have hnorm_le_zero_of : F.le A B → F.le (norm x) F.ring.zero := by
    intro hle
    dsimp [norm]
    change F.le (F.ring.add A (F.ring.neg B)) F.ring.zero
    have hsum := F.add_le_add hle (F.le_refl (F.ring.neg B))
    have e : F.ring.add B (F.ring.neg B) = F.ring.zero := F.ring.add_neg B
    rwa [e] at hsum
  have hnorm_ge_zero_of : F.le B A → F.le F.ring.zero (norm x) := by
    intro hle
    dsimp [norm]
    change F.le F.ring.zero (F.ring.add A (F.ring.neg B))
    have hsum := F.add_le_add hle (F.le_refl (F.ring.neg B))
    have e : F.ring.add B (F.ring.neg B) = F.ring.zero := F.ring.add_neg B
    rwa [e] at hsum
  have hlt_of_le_ne {u : F.ring.R} (h0 : F.le F.ring.zero u)
      (hne : u ≠ F.ring.zero) : LinearOrderedField.lt F F.ring.zero u := by
    refine ⟨h0, ?_⟩
    intro h0eq
    exact hne h0eq.symm
  have hlt_neg_of_le {u : F.ring.R} (h0 : F.le u F.ring.zero)
      (hne : u ≠ F.ring.zero) : LinearOrderedField.lt F u F.ring.zero := by
    refine ⟨h0, ?_⟩
    exact hne
  constructor
  · intro h
    rcases nonneg_cases x h with hA | hB | hC
    · by_cases hx0 : x = QuadExt.zero
      · exact Or.inr (Or.inr hx0)
      · have hNne := norm_ne_zero hnonsq hx0
        rcases F.le_total B A with hle | hle
        · have hNge := hnorm_ge_zero_of hle
          have hNpos := hlt_of_le_ne hNge hNne
          have hrepos : LinearOrderedField.lt F F.ring.zero x.re := by
            refine ⟨hA.1, ?_⟩
            intro h0
            have hre0 : x.re = F.ring.zero := h0.symm
            have hNle : F.le (norm x) F.ring.zero := by
              dsimp [norm]
              change F.le (F.ring.add A (F.ring.neg B)) F.ring.zero
              rw [show A = F.ring.zero from by
                dsimp [A]; rw [hre0, F.ring.mul_zero], CRing.zero_add F.ring]
              exact hnegB_le
            exact (F.not_le_of_gt hNpos) hNle
          exact Or.inl ⟨hNpos, hrepos⟩
        · have hNle := hnorm_le_zero_of hle
          have hNneg := hlt_neg_of_le hNle hNne
          have himpos : LinearOrderedField.lt F F.ring.zero x.im := by
            refine ⟨hA.2, ?_⟩
            intro h0
            have him0 : x.im = F.ring.zero := h0.symm
            have hre_le_zero : F.le A F.ring.zero := by
              have hh := hle
              dsimp [B] at hh
              rw [him0, F.ring.mul_zero, F.ring.mul_zero] at hh
              exact hh
            have hAz : A = F.ring.zero :=
              F.le_antisymm hre_le_zero (by dsimp [A]; exact F.sq_nonneg x.re)
            have hre0 : x.re = F.ring.zero := by
              dsimp [A] at hAz
              rcases F.mul_eq_zero hAz with h | h
              · exact h
              · exact h
            apply hx0
            apply QuadExt.ext
            · exact hre0
            · exact him0
          exact Or.inr (Or.inl ⟨hNneg, himpos⟩)
    · have hNle := hnorm_le_zero_of hB.2.2
      have hx0 : x ≠ QuadExt.zero := by
        intro hzero
        have hre := congrArg QuadExt.re hzero
        dsimp [QuadExt.zero] at hre
        rw [hre] at hB
        exact (LinearOrderedField.lt_irrefl F F.ring.zero) hB.1
      have hNne := norm_ne_zero hnonsq hx0
      have hNneg := hlt_neg_of_le hNle hNne
      have himpos : LinearOrderedField.lt F F.ring.zero x.im := by
        refine ⟨hB.2.1, ?_⟩
        intro h0
        have him0 : x.im = F.ring.zero := h0.symm
        have hre_le_zero : F.le A F.ring.zero := by
          have hh := hB.2.2
          rw [him0, F.ring.mul_zero, F.ring.mul_zero] at hh
          exact hh
        have hAz : A = F.ring.zero :=
          F.le_antisymm hre_le_zero (by dsimp [A]; exact F.sq_nonneg x.re)
        have hre0 : x.re = F.ring.zero := by
          dsimp [A] at hAz
          rcases F.mul_eq_zero hAz with h | h
          · exact h
          · exact h
        rw [hre0] at hB
        exact (LinearOrderedField.lt_irrefl F F.ring.zero) hB.1
      exact Or.inr (Or.inl ⟨hNneg, himpos⟩)
    · have hNge := hnorm_ge_zero_of hC.2.2
      have hx0 : x ≠ QuadExt.zero := by
        intro hzero
        have him := congrArg QuadExt.im hzero
        dsimp [QuadExt.zero] at him
        rw [him] at hC
        exact (LinearOrderedField.lt_irrefl F F.ring.zero) hC.2.1
      have hNne := norm_ne_zero hnonsq hx0
      have hNpos := hlt_of_le_ne hNge hNne
      have hrepos : LinearOrderedField.lt F F.ring.zero x.re := by
        refine ⟨hC.1, ?_⟩
        intro h0
        have hre0 : x.re = F.ring.zero := h0.symm
        have hB_le_zero : F.le B F.ring.zero := by
          have hh := hC.2.2
          rw [hre0, F.ring.mul_zero] at hh
          exact hh
        have hBz : B = F.ring.zero := F.le_antisymm hB_le_zero hBnonneg
        have him2 : F.ring.mul x.im x.im = F.ring.zero := by
          dsimp [B] at hBz
          rcases F.mul_eq_zero hBz with h | h
          · exact False.elim (ha_pos.2 h.symm)
          · exact h
        have him0 : x.im = F.ring.zero := by
          rcases F.mul_eq_zero him2 with h | h
          · exact h
          · exact h
        rw [him0] at hC
        exact (LinearOrderedField.lt_irrefl F F.ring.zero) hC.2.1
      exact Or.inl ⟨hNpos, hrepos⟩
  · intro h
    rcases h with hP | hQ | hZ
    · rcases hP with ⟨hNpos, hrepos⟩
      have hre0 : F.le F.ring.zero x.re := LinearOrderedField.le_of_lt F hrepos
      by_cases him : F.le F.ring.zero x.im
      · exact nonneg_mk_first him (Or.inl hre0)
      · have himneg : LinearOrderedField.lt F x.im F.ring.zero :=
          LinearOrderedField.lt_of_not_ge F him
        have hsq : F.le B A := by
          have hNnn : F.le F.ring.zero (norm x) := LinearOrderedField.le_of_lt F hNpos
          have h' := F.add_le_add hNnn (F.le_refl B)
          dsimp [norm] at h'
          change F.le (F.ring.add F.ring.zero B)
            (F.ring.add (F.ring.add A (F.ring.neg B)) B) at h'
          have e1 : F.ring.add F.ring.zero B = B := CRing.zero_add F.ring B
          have e2 : F.ring.add (F.ring.add A (F.ring.neg B)) B = A := by
            rw [F.ring.add_assoc, F.ring.add_comm (F.ring.neg B) B,
              F.ring.add_neg, F.ring.add_zero]
          rwa [e1, e2] at h'
        exact nonneg_mk_second himneg hrepos hsq
    · rcases hQ with ⟨hNneg, himpos⟩
      have him0 : F.le F.ring.zero x.im := LinearOrderedField.le_of_lt F himpos
      by_cases hre : F.le F.ring.zero x.re
      · exact nonneg_mk_first him0 (Or.inl hre)
      · have hrneg : LinearOrderedField.lt F x.re F.ring.zero :=
          LinearOrderedField.lt_of_not_ge F hre
        have hle : F.le A B := by
          have hNnp : F.le (norm x) F.ring.zero := LinearOrderedField.le_of_lt F hNneg
          have h' := F.add_le_add hNnp (F.le_refl B)
          dsimp [norm] at h'
          change F.le (F.ring.add (F.ring.add A (F.ring.neg B)) B)
            (F.ring.add F.ring.zero B) at h'
          have e1 : F.ring.add (F.ring.add A (F.ring.neg B)) B = A := by
            rw [F.ring.add_assoc, F.ring.add_comm (F.ring.neg B) B,
              F.ring.add_neg, F.ring.add_zero]
          have e2 : F.ring.add F.ring.zero B = B := CRing.zero_add F.ring B
          rwa [e1, e2] at h'
        exact nonneg_mk_first him0 (Or.inr hle)
    · rw [hZ]
      exact nonneg_zero


theorem sq_lt_of_norm_pos {x : Q F a}
    (h : LinearOrderedField.lt F F.ring.zero (norm x)) :
    LinearOrderedField.lt F (F.ring.mul a (F.ring.mul x.im x.im))
      (F.ring.mul x.re x.re) := by
  let A := F.ring.mul x.re x.re
  let B := F.ring.mul a (F.ring.mul x.im x.im)
  have h' := LinearOrderedField.add_lt_add_right F (c := B) h
  dsimp [norm] at h'
  have e1 : F.ring.add F.ring.zero B = B := CRing.zero_add F.ring B
  have e2 : F.ring.add (F.ring.add A (F.ring.neg B)) B = A := by
    rw [F.ring.add_assoc, F.ring.add_comm (F.ring.neg B) B,
      F.ring.add_neg, F.ring.add_zero]
  rwa [e1, e2] at h'

theorem sq_lt_of_norm_neg {x : Q F a}
    (h : LinearOrderedField.lt F (norm x) F.ring.zero) :
    LinearOrderedField.lt F (F.ring.mul x.re x.re)
      (F.ring.mul a (F.ring.mul x.im x.im)) := by
  let A := F.ring.mul x.re x.re
  let B := F.ring.mul a (F.ring.mul x.im x.im)
  have h' := LinearOrderedField.add_lt_add_right F (c := B) h
  dsimp [norm] at h'
  have e1 : F.ring.add (F.ring.add A (F.ring.neg B)) B = A := by
    rw [F.ring.add_assoc, F.ring.add_comm (F.ring.neg B) B,
      F.ring.add_neg, F.ring.add_zero]
  have e2 : F.ring.add F.ring.zero B = B := CRing.zero_add F.ring B
  rwa [e1, e2] at h'

theorem realPos_pp (ha_pos : LinearOrderedField.lt F F.ring.zero a)
    {x1 y1 x2 y2 : F.ring.R}
    (hx1 : LinearOrderedField.lt F F.ring.zero x1)
    (hx2 : LinearOrderedField.lt F F.ring.zero x2)
    (h1 : LinearOrderedField.lt F (F.ring.mul a (F.ring.mul y1 y1))
      (F.ring.mul x1 x1))
    (h2 : LinearOrderedField.lt F (F.ring.mul a (F.ring.mul y2 y2))
      (F.ring.mul x2 x2)) :
    LinearOrderedField.lt F F.ring.zero
      (F.ring.add (F.ring.mul x1 x2) (F.ring.mul a (F.ring.mul y1 y2))) := by
  have hx12 : LinearOrderedField.lt F F.ring.zero (F.ring.mul x1 x2) :=
    F.mul_pos hx1 hx2
  by_cases hprod : F.le F.ring.zero (F.ring.mul y1 y2)
  · have hap : F.le F.ring.zero (F.ring.mul a (F.ring.mul y1 y2)) :=
      F.mul_nonneg (LinearOrderedField.le_of_lt F ha_pos) hprod
    have hlt := LinearOrderedField.add_lt_add_right F
      (c := F.ring.mul a (F.ring.mul y1 y2)) hx12
    rw [CRing.zero_add F.ring] at hlt
    exact F.le_lt_trans hap hlt
  · have hnegprod : LinearOrderedField.lt F (F.ring.mul y1 y2) F.ring.zero :=
      LinearOrderedField.lt_of_not_ge F hprod
    let z := F.ring.neg (F.ring.mul a (F.ring.mul y1 y2))
    have hzpos : LinearOrderedField.lt F F.ring.zero z := by
      have hnp : LinearOrderedField.lt F F.ring.zero (F.ring.neg (F.ring.mul y1 y2)) := by
        have h := F.neg_lt_neg hnegprod
        simpa [CRing.neg_zero F.ring] using h
      have hp := F.mul_pos ha_pos hnp
      have e : F.ring.mul a (F.ring.neg (F.ring.mul y1 y2)) = z := by
        dsimp [z]; rw [CRing.neg_mul]
      rwa [e] at hp
    have hsq1 := LinearOrderedField.mul_lt_mul_of_nonneg F
      (F.mul_nonneg (LinearOrderedField.le_of_lt F ha_pos) (F.sq_nonneg y1))
      (F.mul_nonneg (LinearOrderedField.le_of_lt F ha_pos) (F.sq_nonneg y2))
      h1 h2
    have eL : F.ring.mul (F.ring.mul a (F.ring.mul y1 y2))
          (F.ring.mul a (F.ring.mul y1 y2)) =
        F.ring.mul (F.ring.mul a (F.ring.mul y1 y1))
          (F.ring.mul a (F.ring.mul y2 y2)) := by
      grind [F.ring.mul_assoc, F.ring.mul_comm,
        CRing.mul_left_comm F.ring]
    have eR : F.ring.mul (F.ring.mul x1 x2) (F.ring.mul x1 x2) =
        F.ring.mul (F.ring.mul x1 x1) (F.ring.mul x2 x2) := by
      grind [F.ring.mul_assoc, F.ring.mul_comm,
        CRing.mul_left_comm F.ring]
    have hsq : LinearOrderedField.lt F
        (F.ring.mul (F.ring.mul a (F.ring.mul y1 y2))
          (F.ring.mul a (F.ring.mul y1 y2)))
        (F.ring.mul (F.ring.mul x1 x2) (F.ring.mul x1 x2)) := by
      rw [eL, eR]; exact hsq1
    have hzsq : LinearOrderedField.lt F (F.ring.mul z z)
        (F.ring.mul (F.ring.mul x1 x2) (F.ring.mul x1 x2)) := by
      have e : F.ring.mul z z =
          F.ring.mul (F.ring.mul a (F.ring.mul y1 y2))
            (F.ring.mul a (F.ring.mul y1 y2)) := by
        dsimp [z]; grind [F.ring.mul_comm, CRing.neg_mul,
          cring_neg_mul_neg F.ring, cring_neg_neg F.ring]
      rwa [e]
    have hzlt := F.lt_of_sq_lt_sq (LinearOrderedField.le_of_lt F hzpos)
      (LinearOrderedField.le_of_lt F hx12) hzsq
    have h' := LinearOrderedField.add_lt_add_right F
      (c := F.ring.mul a (F.ring.mul y1 y2)) hzlt
    dsimp [z] at h'
    have e : F.ring.add (F.ring.neg (F.ring.mul a (F.ring.mul y1 y2)))
        (F.ring.mul a (F.ring.mul y1 y2)) = F.ring.zero := by
      rw [F.ring.add_comm]; exact F.ring.add_neg _
    rwa [e] at h'

theorem realPos_pn (ha_pos : LinearOrderedField.lt F F.ring.zero a)
    {x1 y1 x2 y2 : F.ring.R}
    (hx1 : LinearOrderedField.lt F F.ring.zero x1)
    (hy2 : LinearOrderedField.lt F F.ring.zero y2)
    (h1 : LinearOrderedField.lt F (F.ring.mul a (F.ring.mul y1 y1))
      (F.ring.mul x1 x1))
    (h2 : LinearOrderedField.lt F (F.ring.mul x2 x2)
      (F.ring.mul a (F.ring.mul y2 y2))) :
    LinearOrderedField.lt F F.ring.zero
      (F.ring.add (F.ring.mul x1 y2) (F.ring.mul y1 x2)) := by
  have hx12 : LinearOrderedField.lt F F.ring.zero (F.ring.mul x1 y2) :=
    F.mul_pos hx1 hy2
  by_cases hprod : F.le F.ring.zero (F.ring.mul y1 x2)
  · have hlt := LinearOrderedField.add_lt_add_right F
      (c := F.ring.mul y1 x2) hx12
    rw [CRing.zero_add F.ring] at hlt
    exact F.le_lt_trans hprod hlt
  · have hnegprod : LinearOrderedField.lt F (F.ring.mul y1 x2) F.ring.zero :=
      LinearOrderedField.lt_of_not_ge F hprod
    have hbne : y1 ≠ F.ring.zero := by
      intro h0
      rw [h0, F.ring.zero_mul] at hnegprod
      exact (LinearOrderedField.lt_irrefl F F.ring.zero) hnegprod
    have hcne : x2 ≠ F.ring.zero := by
      intro h0
      rw [h0, F.ring.mul_zero] at hnegprod
      exact (LinearOrderedField.lt_irrefl F F.ring.zero) hnegprod
    let z := F.ring.neg (F.ring.mul y1 x2)
    have hzpos : LinearOrderedField.lt F F.ring.zero z := by
      have h := F.neg_lt_neg hnegprod
      dsimp [z]
      simpa [CRing.neg_zero F.ring] using h
    have hA : LinearOrderedField.lt F
        (F.ring.mul (F.ring.mul y1 y1) (F.ring.mul x2 x2))
        (F.ring.mul (F.ring.mul y1 y1)
          (F.ring.mul a (F.ring.mul y2 y2))) :=
      F.mul_lt_mul_of_pos_left h2 (F.sq_pos_of_ne hbne)
    have hB0 := F.mul_lt_mul_of_pos_right h1 (F.sq_pos_of_ne hy2.2.symm)
    -- h1: a*y1^2 < x1^2, multiply by y2^2 gives (a*y1^2)*y2^2 < x1^2*y2^2
    have hB : LinearOrderedField.lt F
        (F.ring.mul (F.ring.mul y1 y1)
          (F.ring.mul a (F.ring.mul y2 y2)))
        (F.ring.mul (F.ring.mul x1 x1) (F.ring.mul y2 y2)) := by
      have e : F.ring.mul (F.ring.mul y1 y1)
          (F.ring.mul a (F.ring.mul y2 y2)) =
          F.ring.mul (F.ring.mul a (F.ring.mul y1 y1))
            (F.ring.mul y2 y2) := by
        grind [F.ring.mul_assoc, F.ring.mul_comm,
          CRing.mul_left_comm F.ring]
      rwa [e]
    have hchain := F.lt_trans hA hB
    have eL : F.ring.mul (F.ring.mul y1 x2) (F.ring.mul y1 x2) =
        F.ring.mul (F.ring.mul y1 y1) (F.ring.mul x2 x2) := by
      grind [F.ring.mul_assoc, F.ring.mul_comm,
        CRing.mul_left_comm F.ring]
    have eR : F.ring.mul (F.ring.mul x1 y2) (F.ring.mul x1 y2) =
        F.ring.mul (F.ring.mul x1 x1) (F.ring.mul y2 y2) := by
      grind [F.ring.mul_assoc, F.ring.mul_comm,
        CRing.mul_left_comm F.ring]
    have hsq : LinearOrderedField.lt F
        (F.ring.mul (F.ring.mul y1 x2) (F.ring.mul y1 x2))
        (F.ring.mul (F.ring.mul x1 y2) (F.ring.mul x1 y2)) := by
      rw [eL, eR]; exact hchain
    have hzsq : LinearOrderedField.lt F (F.ring.mul z z)
        (F.ring.mul (F.ring.mul x1 y2) (F.ring.mul x1 y2)) := by
      have e : F.ring.mul z z =
          F.ring.mul (F.ring.mul y1 x2) (F.ring.mul y1 x2) := by
        dsimp [z]; grind [F.ring.mul_comm, CRing.neg_mul,
          cring_neg_mul_neg F.ring, cring_neg_neg F.ring]
      rwa [e]
    have hzlt := F.lt_of_sq_lt_sq (LinearOrderedField.le_of_lt F hzpos)
      (LinearOrderedField.le_of_lt F hx12) hzsq
    have h' := LinearOrderedField.add_lt_add_right F
      (c := F.ring.mul y1 x2) hzlt
    dsimp [z] at h'
    have e : F.ring.add (F.ring.neg (F.ring.mul y1 x2))
        (F.ring.mul y1 x2) = F.ring.zero := by
      rw [F.ring.add_comm]; exact F.ring.add_neg _
    rwa [e] at h'

theorem realPos_nn (ha_pos : LinearOrderedField.lt F F.ring.zero a)
    {x1 y1 x2 y2 : F.ring.R}
    (hy1 : LinearOrderedField.lt F F.ring.zero y1)
    (hy2 : LinearOrderedField.lt F F.ring.zero y2)
    (h1 : LinearOrderedField.lt F (F.ring.mul x1 x1)
      (F.ring.mul a (F.ring.mul y1 y1)))
    (h2 : LinearOrderedField.lt F (F.ring.mul x2 x2)
      (F.ring.mul a (F.ring.mul y2 y2))) :
    LinearOrderedField.lt F F.ring.zero
      (F.ring.add (F.ring.mul x1 x2) (F.ring.mul a (F.ring.mul y1 y2))) := by
  have h2bd : LinearOrderedField.lt F F.ring.zero
      (F.ring.mul a (F.ring.mul y1 y2)) :=
    F.mul_pos ha_pos (F.mul_pos hy1 hy2)
  by_cases hprod : F.le F.ring.zero (F.ring.mul x1 x2)
  · have hlt := F.add_le_lt_add hprod h2bd
    simpa [CRing.zero_add F.ring, F.ring.add_zero] using hlt
  · have hnegprod : LinearOrderedField.lt F (F.ring.mul x1 x2) F.ring.zero :=
      LinearOrderedField.lt_of_not_ge F hprod
    let z := F.ring.neg (F.ring.mul x1 x2)
    have hzpos : LinearOrderedField.lt F F.ring.zero z := by
      have h := F.neg_lt_neg hnegprod
      dsimp [z]
      simpa [CRing.neg_zero F.ring] using h
    have hchain := LinearOrderedField.mul_lt_mul_of_nonneg F
      (F.sq_nonneg x1) (F.sq_nonneg x2) h1 h2
    have eL : F.ring.mul (F.ring.mul x1 x2) (F.ring.mul x1 x2) =
        F.ring.mul (F.ring.mul x1 x1) (F.ring.mul x2 x2) := by
      grind [F.ring.mul_assoc, F.ring.mul_comm,
        CRing.mul_left_comm F.ring]
    have eR : F.ring.mul (F.ring.mul a (F.ring.mul y1 y2))
        (F.ring.mul a (F.ring.mul y1 y2)) =
        F.ring.mul (F.ring.mul a (F.ring.mul y1 y1))
          (F.ring.mul a (F.ring.mul y2 y2)) := by
      grind [F.ring.mul_assoc, F.ring.mul_comm,
        CRing.mul_left_comm F.ring]
    have hsq : LinearOrderedField.lt F
        (F.ring.mul (F.ring.mul x1 x2) (F.ring.mul x1 x2))
        (F.ring.mul (F.ring.mul a (F.ring.mul y1 y2))
          (F.ring.mul a (F.ring.mul y1 y2))) := by
      rw [eL, eR]; exact hchain
    have hzsq : LinearOrderedField.lt F (F.ring.mul z z)
        (F.ring.mul (F.ring.mul a (F.ring.mul y1 y2))
          (F.ring.mul a (F.ring.mul y1 y2))) := by
      have e : F.ring.mul z z =
          F.ring.mul (F.ring.mul x1 x2) (F.ring.mul x1 x2) := by
        dsimp [z]; grind [F.ring.mul_comm, CRing.neg_mul,
          cring_neg_mul_neg F.ring, cring_neg_neg F.ring]
      rwa [e]
    have hzlt := F.lt_of_sq_lt_sq (LinearOrderedField.le_of_lt F hzpos)
      (LinearOrderedField.le_of_lt F h2bd) hzsq
    have h' := LinearOrderedField.add_lt_add_right F
      (c := F.ring.mul x1 x2) hzlt
    dsimp [z] at h'
    have e : F.ring.add (F.ring.neg (F.ring.mul x1 x2))
        (F.ring.mul x1 x2) = F.ring.zero := by
      rw [F.ring.add_comm]; exact F.ring.add_neg _
    rw [F.ring.add_comm (F.ring.mul a (F.ring.mul y1 y2))
      (F.ring.mul x1 x2)] at h'
    rwa [e] at h'


theorem nonneg_mul (ha_pos : LinearOrderedField.lt F F.ring.zero a)
    (hnonsq : ∀ t : F.ring.R, F.ring.mul t t ≠ a)
    (hnorm_mul : ∀ x y : Q F a,
      norm (QuadExt.mul x y) = F.ring.mul (norm x) (norm y))
    {x y : Q F a} (hx : nonneg x) (hy : nonneg y) :
    nonneg (QuadExt.mul x y) := by
  rcases x with ⟨x1, y1⟩
  rcases y with ⟨x2, y2⟩
  have hxS := (nonneg_iff_sign ha_pos hnonsq (⟨x1, y1⟩ : Q F a)).mp hx
  have hyS := (nonneg_iff_sign ha_pos hnonsq (⟨x2, y2⟩ : Q F a)).mp hy
  have swap : nonneg (QuadExt.mul (⟨x2, y2⟩ : Q F a) (⟨x1, y1⟩ : Q F a)) →
      nonneg (QuadExt.mul (⟨x1, y1⟩ : Q F a) (⟨x2, y2⟩ : Q F a)) := by
    intro h
    rwa [QuadExt.mul_comm] at h
  rcases hxS with hxP | hxN | hxZ
  · rcases hyS with hyP | hyN | hyZ
    · have h1 := sq_lt_of_norm_pos (F := F) (a := a) hxP.1
      have h2 := sq_lt_of_norm_pos (F := F) (a := a) hyP.1
      have hreal := realPos_pp (F := F) (a := a) ha_pos hxP.2 hyP.2 h1 h2
      have hnorm : LinearOrderedField.lt F F.ring.zero
          (norm (QuadExt.mul (⟨x1, y1⟩ : Q F a) (⟨x2, y2⟩ : Q F a))) := by
        rw [hnorm_mul]
        exact F.mul_pos hxP.1 hyP.1
      apply (nonneg_iff_sign ha_pos hnonsq _).mpr
      left
      refine ⟨hnorm, ?_⟩
      dsimp [QuadExt.mul]
      exact hreal
    · have h1 := sq_lt_of_norm_pos (F := F) (a := a) hxP.1
      have h2 := sq_lt_of_norm_neg (F := F) (a := a) hyN.1
      have himag := realPos_pn (F := F) (a := a) ha_pos hxP.2 hyN.2 h1 h2
      have hnorm : LinearOrderedField.lt F
          (norm (QuadExt.mul (⟨x1, y1⟩ : Q F a) (⟨x2, y2⟩ : Q F a)))
          F.ring.zero := by
        rw [hnorm_mul]
        exact F.mul_pos_of_pos_of_neg hxP.1 hyN.1
      apply (nonneg_iff_sign ha_pos hnonsq _).mpr
      right; left
      refine ⟨hnorm, ?_⟩
      dsimp [QuadExt.mul]
      exact himag
    · rw [hyZ]
      change nonneg (QuadExt.mul (⟨x1, y1⟩ : Q F a) QuadExt.zero)
      rw [QuadExt.mul_zero]
      exact nonneg_zero
  · rcases hyS with hyP | hyN | hyZ
    · apply swap
      have h1 := sq_lt_of_norm_pos (F := F) (a := a) hyP.1
      have h2 := sq_lt_of_norm_neg (F := F) (a := a) hxN.1
      have himag := realPos_pn (F := F) (a := a) ha_pos hyP.2 hxN.2 h1 h2
      have hnorm : LinearOrderedField.lt F (norm (QuadExt.mul
          (⟨x2, y2⟩ : Q F a) (⟨x1, y1⟩ : Q F a))) F.ring.zero := by
        rw [hnorm_mul]
        exact F.mul_pos_of_pos_of_neg hyP.1 hxN.1
      apply (nonneg_iff_sign ha_pos hnonsq _).mpr
      right; left
      refine ⟨hnorm, ?_⟩
      dsimp [QuadExt.mul]
      exact himag
    · have h1 := sq_lt_of_norm_neg (F := F) (a := a) hxN.1
      have h2 := sq_lt_of_norm_neg (F := F) (a := a) hyN.1
      have hreal := realPos_nn (F := F) (a := a) ha_pos hxN.2 hyN.2 h1 h2
      have hnorm : LinearOrderedField.lt F F.ring.zero
          (norm (QuadExt.mul (⟨x1, y1⟩ : Q F a) (⟨x2, y2⟩ : Q F a))) := by
        rw [hnorm_mul]
        exact F.mul_pos_of_neg_of_neg hxN.1 hyN.1
      apply (nonneg_iff_sign ha_pos hnonsq _).mpr
      left
      refine ⟨hnorm, ?_⟩
      dsimp [QuadExt.mul]
      exact hreal
    · rw [hyZ]
      change nonneg (QuadExt.mul (⟨x1, y1⟩ : Q F a) QuadExt.zero)
      rw [QuadExt.mul_zero]
      exact nonneg_zero
  · rw [hxZ]
    change nonneg (QuadExt.mul QuadExt.zero (⟨x2, y2⟩ : Q F a))
    rw [QuadExt.mul_comm, QuadExt.mul_zero]
    exact nonneg_zero


theorem norm_neg (x : Q F a) : norm (QuadExt.neg x) = norm x := by
  rcases x with ⟨u, v⟩
  dsimp [norm, QuadExt.neg]
  rw [cring_neg_mul_neg F.ring u u, cring_neg_mul_neg F.ring v v]

theorem norm_one : norm (QuadExt.one : Q F a) = F.ring.one := by
  dsimp [norm, QuadExt.one]
  rw [F.ring.mul_one, CRing.zero_mul F.ring, F.ring.mul_zero a,
    CRing.neg_zero F.ring, F.ring.add_zero]

def inv (x : Q F a) : Q F a :=
  (⟨F.ring.mul x.re (F.inv (norm x)),
    F.ring.neg (F.ring.mul x.im (F.inv (norm x)))⟩ : Q F a)

theorem inv_mul_cancel (hnonsq : ∀ t : F.ring.R, F.ring.mul t t ≠ a)
    {x : Q F a} (hx : x ≠ QuadExt.zero) :
    QuadExt.mul (inv x) x = QuadExt.one := by
  have hNne := norm_ne_zero hnonsq hx
  have hNinv : F.ring.mul (norm x) (F.inv (norm x)) = F.ring.one := by
    rw [F.ring.mul_comm]
    exact F.inv_mul_cancel (norm x) hNne
  rcases x with ⟨u, v⟩
  apply QuadExt.ext
  · dsimp [inv, norm, QuadExt.mul, QuadExt.one, QuadExt.zero] at hx hNne hNinv ⊢
    grind [F.ring.add_assoc, F.ring.add_comm, F.ring.mul_assoc, F.ring.mul_comm,
      F.ring.mul_add, cring_add_mul F.ring, CRing.neg_mul F.ring,
      CRing.neg_add F.ring, cring_mul_neg_left F.ring, cring_neg_mul_neg F.ring,
      cring_neg_neg F.ring, F.ring.add_neg, F.ring.add_zero,
      CRing.zero_add F.ring, F.ring.mul_zero, CRing.zero_mul F.ring]
  · dsimp [inv, norm, QuadExt.mul, QuadExt.one, QuadExt.zero] at hx hNne hNinv ⊢
    grind [F.ring.add_assoc, F.ring.add_comm, F.ring.mul_assoc, F.ring.mul_comm,
      F.ring.mul_add, cring_add_mul F.ring, CRing.neg_mul F.ring,
      CRing.neg_add F.ring, cring_mul_neg_left F.ring, cring_neg_mul_neg F.ring,
      cring_neg_neg F.ring, F.ring.add_neg, F.ring.add_zero,
      CRing.zero_add F.ring, F.ring.mul_zero, CRing.zero_mul F.ring]

theorem norm_inv (hnonsq : ∀ t : F.ring.R, F.ring.mul t t ≠ a)
    (hnorm_mul : ∀ x y : Q F a,
      norm (QuadExt.mul x y) = F.ring.mul (norm x) (norm y))
    {x : Q F a} (hx : x ≠ QuadExt.zero) :
    norm (inv x) = F.inv (norm x) := by
  have hNne := norm_ne_zero hnonsq hx
  have h := hnorm_mul (inv x) x
  rw [inv_mul_cancel hnonsq hx, norm_one] at h
  have hprod : F.ring.mul (norm (inv x)) (norm x) = F.ring.one := h.symm
  have hcomm : F.ring.mul (norm x) (norm (inv x)) = F.ring.one := by
    rw [F.ring.mul_comm]; exact hprod
  exact (F.inv_eq_of_mul_eq_one hNne hcomm).symm

theorem inv_nonneg (ha_pos : LinearOrderedField.lt F F.ring.zero a)
    (hnonsq : ∀ t : F.ring.R, F.ring.mul t t ≠ a)
    (hnorm_mul : ∀ x y : Q F a,
      norm (QuadExt.mul x y) = F.ring.mul (norm x) (norm y))
    {x : Q F a} (hx : nonneg x) (hxne : x ≠ QuadExt.zero) :
    nonneg (inv x) := by
  have hS := (nonneg_iff_sign ha_pos hnonsq x).mp hx
  rcases hS with hP | hQ | hZ
  · rcases hP with ⟨hNpos, hrepos⟩
    have hNinvpos : LinearOrderedField.lt F F.ring.zero
        (F.inv (norm x)) := F.inv_pos hNpos
    have hNnorm : LinearOrderedField.lt F F.ring.zero (norm (inv x)) := by
      rw [norm_inv hnonsq hnorm_mul hxne]
      exact hNinvpos
    have hreinv : LinearOrderedField.lt F F.ring.zero (inv x).re := by
      dsimp [inv]
      exact F.mul_pos hrepos hNinvpos
    exact (nonneg_iff_sign ha_pos hnonsq _).mpr
      (Or.inl ⟨hNnorm, hreinv⟩)
  · rcases hQ with ⟨hNneg, himpos⟩
    have hNinvneg : LinearOrderedField.lt F (F.inv (norm x)) F.ring.zero :=
      F.inv_neg hNneg
    have hNnorm : LinearOrderedField.lt F (norm (inv x)) F.ring.zero := by
      rw [norm_inv hnonsq hnorm_mul hxne]
      exact hNinvneg
    have himinv : LinearOrderedField.lt F F.ring.zero (inv x).im := by
      dsimp [inv]
      exact F.zero_lt_neg (F.mul_pos_of_pos_of_neg himpos hNinvneg)
    exact (nonneg_iff_sign ha_pos hnonsq _).mpr
      (Or.inr (Or.inl ⟨hNnorm, himinv⟩))
  · exact False.elim (hxne hZ)


theorem nonneg_neg_or (ha_pos : LinearOrderedField.lt F F.ring.zero a)
    (hnonsq : ∀ t : F.ring.R, F.ring.mul t t ≠ a)
    (x : Q F a) : nonneg x ∨ nonneg (QuadExt.neg x) := by
  by_cases hx0 : x = QuadExt.zero
  · left; rw [hx0]; exact nonneg_zero
  · have hNne := norm_ne_zero hnonsq hx0
    rcases F.le_total F.ring.zero (norm x) with hNge | hNle
    · have hNpos : LinearOrderedField.lt F F.ring.zero (norm x) := by
        refine ⟨hNge, ?_⟩
        intro h0
        exact hNne h0.symm
      by_cases hrege : F.le F.ring.zero x.re
      · have hrepos : LinearOrderedField.lt F F.ring.zero x.re := by
          refine ⟨hrege, ?_⟩
          intro h0
          have hre0 : x.re = F.ring.zero := h0.symm
          have hBnonneg : F.le F.ring.zero
              (F.ring.mul a (F.ring.mul x.im x.im)) :=
            F.mul_nonneg (LinearOrderedField.le_of_lt F ha_pos) (F.sq_nonneg x.im)
          have hnegBle : F.le (F.ring.neg (F.ring.mul a (F.ring.mul x.im x.im)))
              F.ring.zero := by
            have h := F.neg_le_neg hBnonneg
            simpa [CRing.neg_zero F.ring] using h
          have hNle : F.le (norm x) F.ring.zero := by
            dsimp [norm]
            change F.le (F.ring.add (F.ring.mul x.re x.re)
              (F.ring.neg (F.ring.mul a (F.ring.mul x.im x.im)))) F.ring.zero
            rw [hre0, F.ring.mul_zero, CRing.zero_add F.ring]
            exact hnegBle
          exact (F.not_le_of_gt hNpos) hNle
        left
        exact (nonneg_iff_sign ha_pos hnonsq x).mpr
          (Or.inl ⟨hNpos, hrepos⟩)
      · have hrneg : LinearOrderedField.lt F x.re F.ring.zero :=
          LinearOrderedField.lt_of_not_ge F hrege
        have hnegpos : LinearOrderedField.lt F F.ring.zero
            (F.ring.neg x.re) := by
          have h := F.neg_lt_neg hrneg
          simpa [CRing.neg_zero F.ring] using h
        have hNnegpos : LinearOrderedField.lt F F.ring.zero
            (norm (QuadExt.neg x)) := by
          rw [norm_neg]; exact hNpos
        right
        exact (nonneg_iff_sign ha_pos hnonsq (QuadExt.neg x)).mpr
          (Or.inl ⟨hNnegpos, hnegpos⟩)
    · have hNneg : LinearOrderedField.lt F (norm x) F.ring.zero := by
        refine ⟨hNle, ?_⟩
        intro h0
        exact hNne h0
      by_cases himge : F.le F.ring.zero x.im
      · have himpos : LinearOrderedField.lt F F.ring.zero x.im := by
          refine ⟨himge, ?_⟩
          intro h0
          have him0 : x.im = F.ring.zero := h0.symm
          have hre_le0 : F.le (F.ring.mul x.re x.re) F.ring.zero := by
            have h := hNle
            dsimp [norm] at h
            change F.le (F.ring.add (F.ring.mul x.re x.re)
              (F.ring.neg (F.ring.mul a (F.ring.mul x.im x.im)))) F.ring.zero at h
            rw [him0, CRing.zero_mul F.ring, F.ring.mul_zero,
              CRing.neg_zero F.ring, F.ring.add_zero] at h
            exact h
          have hAz : F.ring.mul x.re x.re = F.ring.zero :=
            F.le_antisymm hre_le0 (F.sq_nonneg x.re)
          have hre0 : x.re = F.ring.zero := by
            rcases F.mul_eq_zero hAz with h | h
            · exact h
            · exact h
          have hN0 : F.ring.mul x.re x.re =
              F.ring.mul a (F.ring.mul x.im x.im) := by
            rw [hre0, F.ring.mul_zero, him0, CRing.zero_mul F.ring,
              F.ring.mul_zero]
          have hz : norm x = F.ring.zero := by
            dsimp [norm]
            change F.ring.add (F.ring.mul x.re x.re)
              (F.ring.neg (F.ring.mul a (F.ring.mul x.im x.im))) = F.ring.zero
            rw [hN0, F.ring.add_neg]
          exact hNne hz
        left
        exact (nonneg_iff_sign ha_pos hnonsq x).mpr
          (Or.inr (Or.inl ⟨hNneg, himpos⟩))
      · have himneg : LinearOrderedField.lt F x.im F.ring.zero :=
          LinearOrderedField.lt_of_not_ge F himge
        have hnegpos : LinearOrderedField.lt F F.ring.zero
            (F.ring.neg x.im) := by
          have h := F.neg_lt_neg himneg
          simpa [CRing.neg_zero F.ring] using h
        have hNnegneg : LinearOrderedField.lt F (norm (QuadExt.neg x))
            F.ring.zero := by
          rw [norm_neg]; exact hNneg
        right
        exact (nonneg_iff_sign ha_pos hnonsq (QuadExt.neg x)).mpr
          (Or.inr (Or.inl ⟨hNnegneg, hnegpos⟩))


theorem le_refl_q (x : Q F a) : le x x := by
  change nonneg (QuadExt.add x (QuadExt.neg x))
  have e : QuadExt.add x (QuadExt.neg x) = QuadExt.zero := QuadExt.add_neg x
  rw [e]; exact nonneg_zero

theorem le_trans_q (ha_pos : LinearOrderedField.lt F F.ring.zero a)
    {x y z : Q F a} (hxy : le x y) (hyz : le y z) : le x z := by
  have hsum := nonneg_add ha_pos hxy hyz
  have e : QuadExt.add (QuadExt.add y (QuadExt.neg x))
      (QuadExt.add z (QuadExt.neg y)) =
      QuadExt.add z (QuadExt.neg x) := by
    apply QuadExt.ext <;> dsimp [QuadExt.add, QuadExt.neg] <;>
      grind [F.ring.add_assoc, F.ring.add_comm, CRing.add_left_comm F.ring,
        F.ring.add_neg, F.ring.add_zero]
  change nonneg (QuadExt.add z (QuadExt.neg x))
  rwa [← e]

theorem le_total_q (ha_pos : LinearOrderedField.lt F F.ring.zero a)
    (hnonsq : ∀ t : F.ring.R, F.ring.mul t t ≠ a)
    (x y : Q F a) : le x y ∨ le y x := by
  rcases nonneg_neg_or ha_pos hnonsq (QuadExt.add y (QuadExt.neg x)) with h | h
  · left; exact h
  · right
    have e : QuadExt.neg (QuadExt.add y (QuadExt.neg x)) =
        QuadExt.add x (QuadExt.neg y) := by
      apply QuadExt.ext <;> dsimp [QuadExt.add, QuadExt.neg] <;>
        grind [F.ring.add_comm, F.ring.neg_add, cring_neg_neg F.ring]
    rwa [e] at h

theorem le_add_q (ha_pos : LinearOrderedField.lt F F.ring.zero a)
    {a1 a2 b1 b2 : Q F a} (h1 : le a1 a2) (h2 : le b1 b2) :
    le (QuadExt.add a1 b1) (QuadExt.add a2 b2) := by
  have hsum := nonneg_add ha_pos h1 h2
  have e : QuadExt.add (QuadExt.add a2 (QuadExt.neg a1))
      (QuadExt.add b2 (QuadExt.neg b1)) =
      QuadExt.add (QuadExt.add a2 b2)
        (QuadExt.neg (QuadExt.add a1 b1)) := by
    apply QuadExt.ext <;> dsimp [QuadExt.add, QuadExt.neg] <;>
      grind [F.ring.add_assoc, F.ring.add_comm, F.ring.neg_add]
  change nonneg (QuadExt.add (QuadExt.add a2 b2)
    (QuadExt.neg (QuadExt.add a1 b1)))
  rwa [← e]

theorem le_mul_left_q (ha_pos : LinearOrderedField.lt F F.ring.zero a)
    (hnonsq : ∀ t : F.ring.R, F.ring.mul t t ≠ a)
    (hnorm_mul : ∀ x y : Q F a,
      norm (QuadExt.mul x y) = F.ring.mul (norm x) (norm y))
    {a1 b1 c1 : Q F a} (h : le a1 b1) (hc : le QuadExt.zero c1) :
    le (QuadExt.mul c1 a1) (QuadExt.mul c1 b1) := by
  have hc' : nonneg c1 := by
    have hc'' := hc
    change nonneg (QuadExt.add c1 (QuadExt.neg QuadExt.zero)) at hc''
    have e : QuadExt.add c1 (QuadExt.neg QuadExt.zero) = c1 := by
      apply QuadExt.ext <;> dsimp [QuadExt.add, QuadExt.neg, QuadExt.zero] <;>
        grind [F.ring.add_zero, CRing.neg_zero F.ring, CRing.zero_add F.ring]
    rwa [e] at hc''
  let diff := QuadExt.add b1 (QuadExt.neg a1)
  have hd : nonneg diff := h
  have hprod := nonneg_mul ha_pos hnonsq hnorm_mul hc' hd
  have e : QuadExt.add (QuadExt.mul c1 b1)
      (QuadExt.neg (QuadExt.mul c1 a1)) = QuadExt.mul c1 diff := by
    apply QuadExt.ext <;> dsimp [QuadExt.mul, QuadExt.add, QuadExt.neg, diff] <;>
      grind [F.ring.add_assoc, F.ring.add_comm, F.ring.mul_assoc,
        F.ring.mul_comm, F.ring.mul_add, cring_add_mul F.ring,
        CRing.neg_mul F.ring, CRing.neg_add F.ring, cring_mul_neg_left F.ring,
        cring_neg_mul_neg F.ring, cring_neg_neg F.ring, F.ring.add_neg,
        F.ring.add_zero, CRing.zero_add F.ring, F.ring.mul_zero,
        CRing.zero_mul F.ring]
  change nonneg (QuadExt.add (QuadExt.mul c1 b1)
    (QuadExt.neg (QuadExt.mul c1 a1)))
  rwa [e]

theorem zero_le_one_q : le (QuadExt.zero : Q F a) (QuadExt.one : Q F a) := by
  change nonneg (QuadExt.add (QuadExt.one : Q F a)
    (QuadExt.neg (QuadExt.zero : Q F a)))
  have e : QuadExt.add (QuadExt.one : Q F a)
      (QuadExt.neg (QuadExt.zero : Q F a)) = (QuadExt.one : Q F a) := by
    apply QuadExt.ext <;> dsimp [QuadExt.add, QuadExt.neg, QuadExt.one,
      QuadExt.zero] <;> grind [F.ring.mul_one, F.ring.add_zero,
      CRing.neg_zero F.ring, CRing.zero_add F.ring]
  rw [e]
  apply nonneg_mk_first (x := QuadExt.one) (F.le_refl F.ring.zero)
  left
  exact F.zero_le_one

theorem ofInt_le_ofInt_q {c d : Int} (h : c ≤ d) :
    le (QuadExt.ofInt (r := F.ring) (a := a) c)
      (QuadExt.ofInt (r := F.ring) (a := a) d) := by
  change nonneg (QuadExt.add
    (QuadExt.ofInt (r := F.ring) (a := a) d)
    (QuadExt.neg (QuadExt.ofInt (r := F.ring) (a := a) c)))
  have e : QuadExt.add
      (QuadExt.ofInt (r := F.ring) (a := a) d)
      (QuadExt.neg (QuadExt.ofInt (r := F.ring) (a := a) c)) =
      (⟨F.ring.ofInt (d - c), F.ring.zero⟩ : Q F a) := by
    apply QuadExt.ext
    · dsimp [QuadExt.add, QuadExt.neg, QuadExt.ofInt]
      rw [← F.ring.ofInt_neg c, ← F.ring.ofInt_add d (-c)]
      have hsub : d + -c = d - c := by omega
      rw [hsub]
    · dsimp [QuadExt.add, QuadExt.neg, QuadExt.ofInt]
      rw [CRing.zero_add F.ring, CRing.neg_zero F.ring]
  rw [e]
  apply nonneg_mk_first (x := (⟨F.ring.ofInt (d - c), F.ring.zero⟩ : Q F a))
    (F.le_refl F.ring.zero)
  left
  exact F.ofInt_nonneg (by omega)

theorem ofInt_inj_q {c d : Int}
    (h : (QuadExt.ofInt (r := F.ring) (a := a) c) =
      (QuadExt.ofInt (r := F.ring) (a := a) d)) : c = d := by
  have hre := congrArg QuadExt.re h
  dsimp [QuadExt.ofInt] at hre
  exact F.ofInt_inj c d hre

def orderedField (ha_pos : LinearOrderedField.lt F F.ring.zero a)
    (hnonsq : ∀ t : F.ring.R, F.ring.mul t t ≠ a)
    (hnorm_mul : ∀ x y : Q F a,
      norm (QuadExt.mul x y) = F.ring.mul (norm x) (norm y)) :
    OrderedField where
  ring := quadCRing F.ring a
  le := le
  le_refl := le_refl_q
  le_trans := fun h1 h2 => le_trans_q ha_pos h1 h2
  le_total := le_total_q ha_pos hnonsq
  add_le_add := fun h1 h2 => le_add_q ha_pos h1 h2
  mul_le_mul_of_nonneg_left := fun h1 h2 =>
    le_mul_left_q ha_pos hnonsq hnorm_mul h1 h2
  zero_le_one := zero_le_one_q
  inv := inv
  inv_mul_cancel := fun x hx => inv_mul_cancel hnonsq hx
  inv_nonneg := by
    intro x hx hne
    have hx' : nonneg x := by
      have h := hx
      change nonneg (QuadExt.add x (QuadExt.neg (QuadExt.zero : Q F a))) at h
      have e : QuadExt.add x (QuadExt.neg (QuadExt.zero : Q F a)) = x := by
        apply QuadExt.ext <;> dsimp [QuadExt.add, QuadExt.neg, QuadExt.zero] <;>
          grind [F.ring.add_zero, CRing.neg_zero F.ring, CRing.zero_add F.ring]
      rwa [e] at h
    have hres := inv_nonneg ha_pos hnonsq hnorm_mul hx' hne
    have e2 : QuadExt.add (inv x) (QuadExt.neg (QuadExt.zero : Q F a)) = inv x := by
      apply QuadExt.ext <;> dsimp [QuadExt.add, QuadExt.neg, QuadExt.zero] <;>
        grind [F.ring.add_zero, CRing.neg_zero F.ring, CRing.zero_add F.ring]
    change nonneg (QuadExt.add (inv x) (QuadExt.neg (QuadExt.zero : Q F a)))
    rwa [e2]
  ofInt_le_ofInt := fun a b h => ofInt_le_ofInt_q (c := a) (d := b) h
  ofInt_inj := fun a b h => ofInt_inj_q (c := a) (d := b) h


theorem nonneg_neg_eq_zero (ha_pos : LinearOrderedField.lt F F.ring.zero a)
    (hnonsq : ∀ t : F.ring.R, F.ring.mul t t ≠ a)
    {x : Q F a} (h1 : nonneg x) (h2 : nonneg (QuadExt.neg x)) :
    x = QuadExt.zero := by
  have h1S := (nonneg_iff_sign ha_pos hnonsq x).mp h1
  have h2S := (nonneg_iff_sign ha_pos hnonsq (QuadExt.neg x)).mp h2
  have hNneg : norm (QuadExt.neg x) = norm x := norm_neg x
  rcases h1S with h1P | h1N | h1Z
  · rcases h2S with h2P | h2N | h2Z
    · have hre : LinearOrderedField.lt F F.ring.zero (F.ring.neg x.re) := by
        dsimp [QuadExt.neg] at h2P
        exact h2P.2
      have hneg : LinearOrderedField.lt F (F.ring.neg x.re) F.ring.zero :=
        F.neg_lt_zero h1P.2
      exact False.elim ((LinearOrderedField.lt_irrefl F F.ring.zero)
        (F.lt_trans hre hneg))
    · rw [hNneg] at h2N
      exact False.elim ((F.not_le_of_gt h2N.1) (LinearOrderedField.le_of_lt F h1P.1))
    · have h0 : x.re = F.ring.zero := by
        have hx := h2Z
        change QuadExt.neg x = QuadExt.zero at hx
        have hre := congrArg QuadExt.re hx
        dsimp [QuadExt.neg, QuadExt.zero] at hre
        have h := congrArg F.ring.neg hre
        rwa [cring_neg_neg F.ring x.re, CRing.neg_zero F.ring] at h
      rw [h0] at h1P
      exact False.elim ((LinearOrderedField.lt_irrefl F F.ring.zero) h1P.2)
  · rcases h2S with h2P | h2N | h2Z
    · rw [hNneg] at h2P
      exact False.elim ((F.not_le_of_gt h1N.1) (LinearOrderedField.le_of_lt F h2P.1))
    · have him : LinearOrderedField.lt F F.ring.zero (F.ring.neg x.im) := by
        dsimp [QuadExt.neg] at h2N
        exact h2N.2
      have hneg : LinearOrderedField.lt F (F.ring.neg x.im) F.ring.zero :=
        F.neg_lt_zero h1N.2
      exact False.elim ((LinearOrderedField.lt_irrefl F F.ring.zero)
        (F.lt_trans him hneg))
    · have h0 : x.im = F.ring.zero := by
        have hx := h2Z
        change QuadExt.neg x = QuadExt.zero at hx
        have him := congrArg QuadExt.im hx
        dsimp [QuadExt.neg, QuadExt.zero] at him
        have h := congrArg F.ring.neg him
        rwa [cring_neg_neg F.ring x.im, CRing.neg_zero F.ring] at h
      rw [h0] at h1N
      exact False.elim ((LinearOrderedField.lt_irrefl F F.ring.zero) h1N.2)
  · exact h1Z

theorem orderedField_le_antisymm (ha_pos : LinearOrderedField.lt F F.ring.zero a)
    (hnonsq : ∀ t : F.ring.R, F.ring.mul t t ≠ a) :
    ∀ {x y : Q F a}, le x y → le y x → x = y := by
  intro x y hxy hyx
  let d := QuadExt.add y (QuadExt.neg x)
  have hd : nonneg d := hxy
  have hnd : nonneg (QuadExt.neg d) := by
    have e : QuadExt.neg d = QuadExt.add x (QuadExt.neg y) := by
      apply QuadExt.ext <;> dsimp [d, QuadExt.add, QuadExt.neg] <;>
        grind [F.ring.add_comm, F.ring.neg_add, cring_neg_neg F.ring]
    rwa [e]
  have hzero : d = QuadExt.zero := nonneg_neg_eq_zero ha_pos hnonsq hd hnd
  have hy : y = QuadExt.add x d := by
    apply QuadExt.ext <;> dsimp [d, QuadExt.add, QuadExt.neg, QuadExt.zero] <;>
      grind [F.ring.add_assoc, F.ring.add_comm, F.ring.add_neg,
        F.ring.add_zero, CRing.add_left_comm F.ring]
  rw [hzero] at hy
  rw [hy]
  apply QuadExt.ext <;> dsimp [QuadExt.add, QuadExt.zero, QuadExt.neg] <;>
    grind [F.ring.add_zero, CRing.neg_zero F.ring, CRing.zero_add F.ring]

def linearOrderedField (ha_pos : LinearOrderedField.lt F F.ring.zero a)
    (hnonsq : ∀ t : F.ring.R, F.ring.mul t t ≠ a)
    (hnorm_mul : ∀ x y : Q F a,
      norm (QuadExt.mul x y) = F.ring.mul (norm x) (norm y)) :
    LinearOrderedField where
  toOrderedField := orderedField ha_pos hnonsq hnorm_mul
  le_antisymm := fun h1 h2 => orderedField_le_antisymm ha_pos hnonsq h1 h2


def qConj (x : Q F a) : Q F a :=
  (⟨x.re, F.ring.neg x.im⟩ : Q F a)

theorem qConj_mul (x y : Q F a) :
    qConj (QuadExt.mul x y) = QuadExt.mul (qConj x) (qConj y) := by
  rcases x with ⟨u, v⟩
  rcases y with ⟨w, z⟩
  apply QuadExt.ext <;>
    dsimp [qConj, QuadExt.mul, QuadExt.add, quadCRing] <;>
    grind [F.ring.add_assoc, F.ring.add_comm, F.ring.mul_assoc,
      F.ring.mul_comm, CRing.mul_left_comm F.ring, F.ring.mul_add,
      cring_add_mul F.ring, CRing.neg_mul F.ring, CRing.neg_add F.ring,
      cring_mul_neg_left F.ring, cring_neg_mul_neg F.ring,
      cring_neg_neg F.ring, F.ring.add_neg, F.ring.add_zero,
      CRing.zero_add F.ring, F.ring.mul_zero, CRing.zero_mul F.ring]

theorem qEmbed_mul (x y : F.ring.R) :
    QuadExt.mul (qEmbed F.ring a x) (qEmbed F.ring a y) =
      qEmbed F.ring a (F.ring.mul x y) := by
  apply QuadExt.ext <;> dsimp [qEmbed, QuadExt.mul, quadCRing] <;>
    grind [F.ring.add_zero, F.ring.mul_zero, CRing.zero_mul F.ring,
      CRing.zero_add F.ring, F.ring.add_comm]

theorem quadMul_conj (x : Q F a) :
    QuadExt.mul x (qConj x) = qEmbed F.ring a (norm x) := by
  rcases x with ⟨u, v⟩
  apply QuadExt.ext <;> dsimp [qConj, norm, qEmbed, QuadExt.mul, quadCRing] <;>
    grind [F.ring.add_assoc, F.ring.add_comm, F.ring.mul_assoc,
      F.ring.mul_comm, CRing.mul_left_comm F.ring, F.ring.mul_add,
      cring_add_mul F.ring, CRing.neg_mul F.ring, CRing.neg_add F.ring,
      cring_mul_neg_left F.ring, cring_neg_mul_neg F.ring,
      cring_neg_neg F.ring, F.ring.add_neg, F.ring.add_zero,
      CRing.zero_add F.ring, F.ring.mul_zero, CRing.zero_mul F.ring]

theorem qEmbed_inj {x y : F.ring.R}
    (h : qEmbed F.ring a x = qEmbed F.ring a y) : x = y := by
  have hre := congrArg QuadExt.re h
  simpa [qEmbed] using hre

theorem norm_mul_generic (x y : Q F a) :
    norm (QuadExt.mul x y) = F.ring.mul (norm x) (norm y) := by
  apply qEmbed_inj (F := F) (a := a)
  have hleft : qEmbed F.ring a (norm (QuadExt.mul x y)) =
      QuadExt.mul (QuadExt.mul x y) (qConj (QuadExt.mul x y)) :=
    (quadMul_conj (QuadExt.mul x y)).symm
  rw [hleft, qConj_mul]
  have hreorder : QuadExt.mul (QuadExt.mul x y)
      (QuadExt.mul (qConj x) (qConj y)) =
      QuadExt.mul (QuadExt.mul x (qConj x))
        (QuadExt.mul y (qConj y)) := by
    grind [QuadExt.mul_assoc, QuadExt.mul_comm]
  rw [hreorder, quadMul_conj, quadMul_conj, qEmbed_mul]

def linearOrderedFieldAuto (ha_pos : LinearOrderedField.lt F F.ring.zero a)
    (hnonsq : ∀ t : F.ring.R, F.ring.mul t t ≠ a) :
    LinearOrderedField :=
  linearOrderedField ha_pos hnonsq (norm_mul_generic (F := F) (a := a))

end QuadOFG

end FixedPoint
